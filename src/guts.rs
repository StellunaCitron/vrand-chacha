// Copyright 2019 The CryptoCorrosion Contributors
// Copyright 2020 Developers of the Rand project.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

//! The ChaCha random number generator.

#[cfg(verus_keep_ghost)]
#[path = "external/ppv_ops.rs"]
mod ops;
#[cfg(target_arch = "x86_64")]
#[path = "external/ppv_storage.rs"]
mod ppv_storage;
#[cfg(verus_keep_ghost)]
#[path = "refill_proof.rs"]
mod refill;

use vstd::prelude::*;

pub use ppv_lite86::Machine;
use ppv_lite86::{
    dispatch, dispatch_light128, vec128_storage, LaneWords4, MultiLane, Store, StoreBytes, Vec4,
    Vec4Ext, Vector,
};

#[cfg(verus_keep_ghost)]
use crate::external::{
    lemma_shuffle16, lemma_shuffle_inverse, mapping16, spec_lanes4, spec_shuffle_lane_1230,
    spec_shuffle_lane_2301, spec_shuffle_lane_3012, spec_u32_byte, spec_vec4,
};

pub(crate) const BLOCK: usize = 16;
pub(crate) const BLOCK64: u64 = BLOCK as u64;
const LOG2_BUFBLOCKS: u64 = 2;
const BUFBLOCKS: u64 = 1 << LOG2_BUFBLOCKS;
pub(crate) const BUFSZ64: u64 = BLOCK64 * BUFBLOCKS;
// Original exec: pub(crate) const BUFSZ: usize = BUFSZ64 as usize;
// Verus needs a visible length for [u32; BUFSZ], but BUFSZ64 depends on private
// BUFBLOCKS. The array assignment rejects unequal lengths at compile time.
#[verus_verify]
pub(crate) const BUFSZ: usize = 64;
const _: [(); BUFSZ] = [(); BUFSZ64 as usize];
#[verus_verify]
const STREAM_PARAM_NONCE: u32 = 1;
#[verus_verify]
const STREAM_PARAM_BLOCK: u32 = 0;

verus! {
pub open spec fn spec_read_u32le(bytes: Seq<u8>) -> u32 {
    (bytes[0] as u32) | ((bytes[1] as u32) << 8) | ((bytes[2] as u32) << 16) | ((bytes[3] as u32) << 24)
}
spec fn spec_u32_to_le_bytes(word: u32) -> Seq<u8> {
    seq![word as u8, (word >> 8) as u8, (word >> 16) as u8, (word >> 24) as u8]
}
spec fn spec_key_words(seed: [u8; 32]) -> Seq<u32> {
    Seq::new(8, |index: int| spec_read_u32le(seed@.subrange(4 * index, 4 * index + 4)))
}
spec fn rotl(word: u32, shift: u32) -> u32 {
    (word << shift) | (word >> (32 - shift) as u32)
}
spec fn spec_quarter_round(a: u32, b: u32, c: u32, d: u32) -> (u32, u32, u32, u32) {
    let a = ((a + b) % 0x1_0000_0000) as u32; let d = rotl(d ^ a, 16);
    let c = ((c + d) % 0x1_0000_0000) as u32; let b = rotl(b ^ c, 12);
    let a = ((a + b) % 0x1_0000_0000) as u32; let d = rotl(d ^ a, 8);
    let c = ((c + d) % 0x1_0000_0000) as u32; let b = rotl(b ^ c, 7);
    (a, b, c, d)
}
spec fn mix(state: Seq<u32>, a: int, b: int, c: int, d: int) -> Seq<u32> {
    let q = spec_quarter_round(state[a], state[b], state[c], state[d]);
    state.update(a, q.0).update(b, q.1).update(c, q.2).update(d, q.3)
}
spec fn spec_column_round(state: Seq<u32>) -> Seq<u32> {
    mix(mix(mix(mix(state, 0,4,8,12), 1,5,9,13), 2,6,10,14), 3,7,11,15)
}
spec fn spec_diagonal_round(state: Seq<u32>) -> Seq<u32> {
    mix(mix(mix(mix(state, 0,5,10,15), 1,6,11,12), 2,7,8,13), 3,4,9,14)
}
spec fn spec_double_round(state: Seq<u32>) -> Seq<u32> {
    spec_diagonal_round(spec_column_round(state))
}
spec fn spec_double_rounds(state: Seq<u32>, count: nat) -> Seq<u32>
    decreases count,
{
    if count == 0 { state } else { spec_double_rounds(spec_double_round(state), (count - 1) as nat) }
}
pub closed spec fn spec_chacha_block(seed: [u8; 32], pos: u64, nonce: u64, drounds: nat) -> Seq<u32> {
    let init = seq![0x61707865u32, 0x3320646eu32, 0x79622d32u32, 0x6b206574u32]
        + spec_key_words(seed) + seq![pos as u32, (pos >> 32) as u32, nonce as u32, (nonce >> 32) as u32];
    let result = spec_double_rounds(init, drounds);
    Seq::new(16, |index: int| ((init[index] + result[index]) % 0x1_0000_0000) as u32)
}
pub open spec fn spec_refill4(seed: [u8; 32], pos: u64, nonce: u64, drounds: nat) -> Seq<u32> {
    Seq::new(64, |index: int| spec_chacha_block(seed, (pos + index / 16) as u64, nonce, drounds)[index % 16])
}
}
#[derive(Clone, PartialEq, Eq)]
#[verus_verify]
pub struct ChaCha {
    pub(crate) b: vec128_storage,
    pub(crate) c: vec128_storage,
    pub(crate) d: vec128_storage,
}
#[derive(Clone)]
#[verus_verify]
pub struct State<V> {
    pub(crate) a: V,
    pub(crate) b: V,
    pub(crate) c: V,
    pub(crate) d: V,
}
verus! {
#[verifier::opaque]
pub(crate) closed spec fn round_word<V>(s: State<V>, i: int) -> (u32,u32,u32,u32) {
    spec_quarter_round(spec_lanes4(s.a)[i], spec_lanes4(s.b)[i], spec_lanes4(s.c)[i], spec_lanes4(s.d)[i])
}
}
/* Origin Rust: pub(crate) fn round<V: ArithOps + BitOps32>(mut x: State<V>) -> State<V>
Verus uses the operator traits directly and needs an immutable input for the postcondition.
The explicit bounds spell out the operations from ppv-lite86 types.rs:12-40.
No concrete dispatch type is yet proved to discharge the operator obligations.
*/
#[verus_verify]
#[verus_spec(r =>
    requires ops::width(input,spec_lanes4(input.a).len()),
        ops::ops::<V>(spec_lanes4(input.a).len()),
    ensures ops::width(r,spec_lanes4(input.a).len()),
        forall|i:int| 0 <= i < spec_lanes4(input.a).len() ==> #[trigger] ops::at(r,i) == round_word(input,i))]
#[inline(always)]
pub(crate) fn round<
    V: Copy + core::ops::AddAssign + core::ops::BitXor<Output = V> + ppv_lite86::RotateEachWord32,
>(
    input: State<V>,
) -> State<V> {
    proof! { reveal(round_word); reveal(ops::ops); }
    let mut x = input;
    x.a += x.b;
    x.d = (x.d ^ x.a).rotate_each_word_right16();
    x.c += x.d;
    x.b = (x.b ^ x.c).rotate_each_word_right20();
    x.a += x.b;
    x.d = (x.d ^ x.a).rotate_each_word_right24();
    x.c += x.d;
    x.b = (x.b ^ x.c).rotate_each_word_right25();
    x
}
/* Origin Rust: pub(crate) fn diagonalize<V: LaneWords4>(mut x: State<V>) -> State<V>
Keep x immutable for the postcondition and apply the same shuffles to a local copy.
*/
#[verus_verify]
#[verus_spec(result => ensures
    spec_lanes4(result.a) == spec_lanes4(x.a),
    spec_lanes4(result.b) == spec_shuffle_lane_3012(spec_lanes4(x.b)),
    spec_lanes4(result.c) == spec_shuffle_lane_2301(spec_lanes4(x.c)),
    spec_lanes4(result.d) == spec_shuffle_lane_1230(spec_lanes4(x.d)),
    spec_shuffle_lane_1230(spec_lanes4(result.b)) == spec_lanes4(x.b),
    spec_shuffle_lane_2301(spec_lanes4(result.c)) == spec_lanes4(x.c),
    spec_shuffle_lane_3012(spec_lanes4(result.d)) == spec_lanes4(x.d),
    spec_lanes4(x.b).len() == 16 ==> mapping16(spec_lanes4(x.b),spec_lanes4(result.b),1),
    spec_lanes4(x.c).len() == 16 ==> mapping16(spec_lanes4(x.c),spec_lanes4(result.c),2),
    spec_lanes4(x.d).len() == 16 ==> mapping16(spec_lanes4(x.d),spec_lanes4(result.d),3))]
#[inline(always)]
pub(crate) fn diagonalize<V: LaneWords4>(x: State<V>) -> State<V> {
    proof! {
        lemma_shuffle_inverse(spec_lanes4(x.b));
        lemma_shuffle_inverse(spec_lanes4(x.c));
        lemma_shuffle_inverse(spec_lanes4(x.d));
        if spec_lanes4(x.b).len() == 16 { lemma_shuffle16(spec_lanes4(x.b)); }
        if spec_lanes4(x.c).len() == 16 { lemma_shuffle16(spec_lanes4(x.c)); }
        if spec_lanes4(x.d).len() == 16 { lemma_shuffle16(spec_lanes4(x.d)); }
    }
    let mut st = x;
    st.b = st.b.shuffle_lane_words3012();
    st.c = st.c.shuffle_lane_words2301();
    st.d = st.d.shuffle_lane_words1230();
    st
}
/* Origin Rust: pub(crate) fn undiagonalize<V: LaneWords4>(mut x: State<V>) -> State<V>
Keep x immutable for the postcondition and apply the same inverse shuffles to a local copy.
*/
#[verus_verify]
#[verus_spec(result => ensures
    spec_lanes4(result.a) == spec_lanes4(x.a),
    spec_lanes4(result.b) == spec_shuffle_lane_1230(spec_lanes4(x.b)),
    spec_lanes4(result.c) == spec_shuffle_lane_2301(spec_lanes4(x.c)),
    spec_lanes4(result.d) == spec_shuffle_lane_3012(spec_lanes4(x.d)),
    spec_shuffle_lane_3012(spec_lanes4(result.b)) == spec_lanes4(x.b),
    spec_shuffle_lane_2301(spec_lanes4(result.c)) == spec_lanes4(x.c),
    spec_shuffle_lane_1230(spec_lanes4(result.d)) == spec_lanes4(x.d),
    spec_lanes4(x.b).len() == 16 ==> mapping16(spec_lanes4(x.b),spec_lanes4(result.b),3),
    spec_lanes4(x.c).len() == 16 ==> mapping16(spec_lanes4(x.c),spec_lanes4(result.c),2),
    spec_lanes4(x.d).len() == 16 ==> mapping16(spec_lanes4(x.d),spec_lanes4(result.d),1))]
#[inline(always)]
pub(crate) fn undiagonalize<V: LaneWords4>(x: State<V>) -> State<V> {
    proof! {
        lemma_shuffle_inverse(spec_lanes4(x.b));
        lemma_shuffle_inverse(spec_lanes4(x.c));
        lemma_shuffle_inverse(spec_lanes4(x.d));
        if spec_lanes4(x.b).len() == 16 { lemma_shuffle16(spec_lanes4(x.b)); }
        if spec_lanes4(x.c).len() == 16 { lemma_shuffle16(spec_lanes4(x.c)); }
        if spec_lanes4(x.d).len() == 16 { lemma_shuffle16(spec_lanes4(x.d)); }
    }
    let mut st = x;
    st.b = st.b.shuffle_lane_words1230();
    st.c = st.c.shuffle_lane_words2301();
    st.d = st.d.shuffle_lane_words3012();
    st
}
verus! {
pub(crate) open spec fn pair(words: Seq<u32>, i: int) -> u64 {
    ((words[i+1] as u64) << 32) | (words[i] as u64)
}
impl ChaCha {
    pub closed spec fn spec_seed(&self) -> [u8; 32] {
        let wb = spec_vec4(self.b);
        let wc = spec_vec4(self.c);
        [
            spec_u32_byte(wb[0], 0), spec_u32_byte(wb[0], 1), spec_u32_byte(wb[0], 2), spec_u32_byte(wb[0], 3),
            spec_u32_byte(wb[1], 0), spec_u32_byte(wb[1], 1), spec_u32_byte(wb[1], 2), spec_u32_byte(wb[1], 3),
            spec_u32_byte(wb[2], 0), spec_u32_byte(wb[2], 1), spec_u32_byte(wb[2], 2), spec_u32_byte(wb[2], 3),
            spec_u32_byte(wb[3], 0), spec_u32_byte(wb[3], 1), spec_u32_byte(wb[3], 2), spec_u32_byte(wb[3], 3),
            spec_u32_byte(wc[0], 0), spec_u32_byte(wc[0], 1), spec_u32_byte(wc[0], 2), spec_u32_byte(wc[0], 3),
            spec_u32_byte(wc[1], 0), spec_u32_byte(wc[1], 1), spec_u32_byte(wc[1], 2), spec_u32_byte(wc[1], 3),
            spec_u32_byte(wc[2], 0), spec_u32_byte(wc[2], 1), spec_u32_byte(wc[2], 2), spec_u32_byte(wc[2], 3),
            spec_u32_byte(wc[3], 0), spec_u32_byte(wc[3], 1), spec_u32_byte(wc[3], 2), spec_u32_byte(wc[3], 3),
        ]
    }
    pub closed spec fn spec_block_pos(&self) -> u64 { pair(spec_vec4(self.d), 0) }
    pub closed spec fn spec_nonce(&self) -> u64 { pair(spec_vec4(self.d), 2) }
}
pub open spec fn spec_nonce_from_slice(bytes: Seq<u8>) -> u64 {
    let low = spec_read_u32le(bytes.subrange(bytes.len() - 8, bytes.len() - 4));
    let high = spec_read_u32le(bytes.subrange(bytes.len() - 4, bytes.len() as int));
    ((high as u64) << 32) | (low as u64)
}
}
#[verus_verify]
impl ChaCha {
    #[inline(always)]
    #[verus_spec(result => requires nonce@.len() >= 8, ensures result.spec_seed() == *key,
        result.spec_nonce() == spec_nonce_from_slice(nonce@), result.spec_block_pos() ==
        (if nonce@.len() == 12 { (spec_read_u32le(nonce@) as u64) << 32 } else { 0 }))]
    pub fn new(key: &[u8; 32], nonce: &[u8]) -> Self {
        init_chacha(key, nonce)
    }
    /// Produce 4 blocks of output, advancing the state
    #[inline(always)]
    #[verus_spec(ensures final(self).spec_seed() == old(self).spec_seed(),
        final(self).spec_nonce() == old(self).spec_nonce(),
        final(self).spec_block_pos() == (old(self).spec_block_pos() + 4) as u64,
        final(out)@ == spec_refill4(old(self).spec_seed(), old(self).spec_block_pos(), old(self).spec_nonce(), drounds as nat))]
    pub fn refill4(&mut self, drounds: u32, out: &mut [u32; BUFSZ]) {
        /* Origin Rust: refill_wide(self, drounds, out)
        The dispatcher borrows the state read-only, so refill4 replaces only self.d
        with the returned counter and nonce.
        */
        self.d = refill_wide(self, drounds, out);
        proof! {
            reveal(ChaCha::spec_seed);
            reveal(ChaCha::spec_nonce);
            reveal(ChaCha::spec_block_pos);
        }
    }
    #[inline(always)]
    #[verus_spec(ensures final(self).spec_block_pos() == value,
        final(self).spec_seed() == old(self).spec_seed(), final(self).spec_nonce() == old(self).spec_nonce())]
    pub fn set_block_pos(&mut self, value: u64) {
        set_stream_param(self, STREAM_PARAM_BLOCK, value)
    }
    #[inline(always)]
    #[verus_spec(returns self.spec_block_pos())]
    pub fn get_block_pos(&self) -> u64 {
        get_stream_param(self, STREAM_PARAM_BLOCK)
    }
    #[inline(always)]
    #[verus_spec(ensures final(self).spec_nonce() == value,
        final(self).spec_seed() == old(self).spec_seed(), final(self).spec_block_pos() == old(self).spec_block_pos())]
    pub fn set_nonce(&mut self, value: u64) {
        set_stream_param(self, STREAM_PARAM_NONCE, value)
    }
    #[inline(always)]
    #[verus_spec(returns self.spec_nonce())]
    pub fn get_nonce(&self) -> u64 {
        get_stream_param(self, STREAM_PARAM_NONCE)
    }
    #[inline(always)]
    #[verus_spec(returns self.spec_seed())]
    pub fn get_seed(&self) -> [u8; 32] {
        get_seed(self)
    }
}
verus! {
proof fn join_halves(value: u64)
    ensures ((((value >> 32) as u32 as u64) << 32) | (value as u32 as u64)) == value,
{
    assert(((((value >> 32) as u32 as u64) << 32) | (value as u32 as u64)) == value) by (bit_vector);
}
}
/* Origin Rust:
fn add_pos<Mach: Machine>(_m: Mach, d0: Mach::u32x4, i: u64) -> Mach::u32x4
fn add_pos<Mach: Machine>(m: Mach, d: Mach::u32x4, i: u64) -> Mach::u32x4 {
    let d0: Mach::u64x2 = m.unpack(d.into());
    let incr = m.vec([i, 0]);
    m.unpack((d0 + incr).into())
}
Use the platform-independent extract/insert implementation on both endiannesses
so the proof can track the wrapping low pair and unchanged nonce by word index.
*/
#[verus_verify]
#[verus_spec(r => ensures pair(spec_vec4(r),0) == (pair(spec_vec4(d),0) + i) as u64,
    spec_vec4(r)[2] == spec_vec4(d)[2], spec_vec4(r)[3] == spec_vec4(d)[3])]
#[inline(always)]
fn add_pos<V: Vec4<u32> + Copy>(d: V, i: u64) -> V {
    let pos0 = ((d.extract(1) as u64) << 32) | d.extract(0) as u64;
    let pos = pos0.wrapping_add(i);
    proof! {
        join_halves(pos);
        assert(pos == (pos0 + i) as u64) by (bit_vector)
            requires pos == pos0.wrapping_add(i);
    }
    d.insert((pos >> 32) as u32, 1).insert(pos as u32, 0)
}
// Only 128-bit storage has the original unconditional four-word view.
// The wide path must explicitly discharge StoreSpec::preserves_words.
verus! {
pub trait SimdStorage: Copy {
    open spec fn narrow() -> bool { false }
}
impl SimdStorage for vec128_storage {
    open spec fn narrow() -> bool { true }
}
}
impl SimdStorage for ppv_lite86::vec512_storage {}

#[inline(always)]
#[cfg(target_endian = "big")]
/* Origin Rust:
fn d0123<Mach: Machine>(m: Mach, d: vec128_storage) -> Mach::u32x4x4 {
    let d0: Mach::u32x4 = m.unpack(d);
    ...
    Mach::u32x4x4::from_lanes([d0, d1, d2, d3])
}
The shared refill body supplies Mach::u32x4 and Mach::u32x4x4 as U and Q.
Use add_pos for each offset to reuse its counter and nonce postcondition.
*/
#[verus_verify]
#[verus_spec(r =>
    requires <Q as crate::external::LanesSpec<[U;4]>>::obeys_lanes(),
        forall|a:[U;4]| #[trigger] <Q as crate::external::LanesSpec<[U;4]>>::lanes(a)
            == Seq::new(16, |i:int| spec_vec4(a[i/4])[i%4]),
    ensures spec_lanes4(r).len()==16,
        ops::words(spec_lanes4(r)) == ops::counters(spec_vec4(d)))]
fn d0123_be<Mach: Machine, U, Q>(m: Mach, d: vec128_storage) -> Q
where
    U: Copy + Store<vec128_storage> + Vec4<u32>,
    Q: MultiLane<[U; 4]>,
{
    let d0: U = m.unpack(d);
    let result = Q::from_lanes([d0, add_pos(d0, 1), add_pos(d0, 2), add_pos(d0, 3)]);
    proof! {
        assert(ops::words(spec_lanes4(result)) =~= ops::counters(spec_vec4(d)));
    }
    result
}
// Pos is packed into the state vectors as a little-endian u64,
// so on LE platforms we can use native vector ops to increment it.
/* Origin Rust:
fn d0123<Mach: Machine>(m: Mach, d: vec128_storage) -> Mach::u32x4x4 {
    let d0: Mach::u64x2 = m.unpack(d);
    let incr = Mach::u64x2x4::from_lanes([m.vec([0, 0]), m.vec([1, 0]), m.vec([2, 0]), m.vec([3, 0])]);
    m.unpack((Mach::u64x2x4::from_lanes([d0, d0, d0, d0]) + incr).into())
}
Verus cannot represent the vec512_storage union in these associated type bounds.
Keep the original types at the call site and check the body parametrically.
*/
#[inline(always)]
#[cfg(target_endian = "little")]
#[verus_verify]
#[verus_spec(r =>
    requires ops::counter_ops::<V,W,S,O>(),
    ensures spec_lanes4(r).len()==16,
        ops::words(spec_lanes4(r)) == ops::counters(spec_vec4(d)))]
fn d0123<Mach: Machine, V, W, S: SimdStorage, O>(m: Mach, d: vec128_storage) -> O
where
    V: Copy + Store<vec128_storage> + MultiLane<[u64; 2]>,
    W: Copy + MultiLane<[V; 4]> + core::ops::Add<Output = W> + Into<S>,
    O: Store<S>,
{
    let d0: V = m.unpack(d);
    let incr = W::from_lanes([m.vec([0, 0]), m.vec([1, 0]), m.vec([2, 0]), m.vec([3, 0])]);
    proof! {
        assert(ops::words(spec_lanes4(incr)) =~= seq![0u64,0,1,0,2,0,3,0]);
    }
    let result: O = m.unpack::<S, _>((W::from_lanes([d0, d0, d0, d0]) + incr).into());
    proof! {
        assert(ops::words(spec_lanes4(result)) =~= ops::counters(spec_vec4(d)));
    }
    result
}

/* Origin Rust: state: &mut ChaCha, drounds: u32, out: &mut [u32; BUFSZ],
WideBatch carries the four output blocks and next state.d by value so no mutable
caller storage crosses the CPU-feature dispatch boundary.
*/
#[verus_verify]
struct WideBatch {
    blocks: [[u32; 16]; 4],
    next: vec128_storage,
}

#[allow(clippy::many_single_char_names)]
#[inline(always)]
#[verus_verify]
#[verus_spec(batch =>
    requires ops::refill_ops::<U,Q>(), ops::counter_ops::<V,W,S,Q>(), ops::ops::<Q>(16),
    ensures refill::batch_ok(batch, *state, drounds as nat))]
/* Origin Rust:
fn refill_wide_impl<Mach: Machine>(m: Mach, state: &mut ChaCha, drounds: u32, out: &mut [u32; BUFSZ])
Explicit type parameters avoid expanding the opaque 512-bit storage in Verus.
Dispatch supplies Mach::u32x4 and Mach::u32x4x4 as U and Q. Both counter
constructions use the endian-specific helper. A read-only state and WideBatch
return keep writes to caller storage outside dispatch.
*/
fn refill_wide_impl<Mach: Machine, V, W, S: SimdStorage, U, Q>(
    m: Mach,
    state: &ChaCha,
    drounds: u32,
) -> WideBatch
where
    V: Copy + Store<vec128_storage> + MultiLane<[u64; 2]>,
    W: Copy + MultiLane<[V; 4]> + core::ops::Add<Output = W> + Into<S>,
    U: Copy + Store<vec128_storage> + Vec4<u32> + MultiLane<[u32; 4]> + Into<vec128_storage>,
    Q: Copy
        + MultiLane<[U; 4]>
        + Store<S>
        + LaneWords4
        + Vec4Ext<U>
        + Vector<[u32; 16]>
        + core::ops::Add<Output = Q>
        + core::ops::AddAssign
        + core::ops::BitXor<Output = Q>
        + ppv_lite86::RotateEachWord32,
{
    let k: U = m.vec([0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574]);
    let b: U = m.unpack(state.b);
    let c: U = m.unpack(state.c);
    let mut x = State {
        a: Q::from_lanes([k, k, k, k]),
        b: Q::from_lanes([b, b, b, b]),
        c: Q::from_lanes([c, c, c, c]),
        #[cfg(target_endian = "big")]
        d: d0123_be::<Mach, U, Q>(m, state.d),
        #[cfg(target_endian = "little")]
        d: d0123::<Mach, V, W, S, Q>(m, state.d),
    };
    proof! {
        assert(spec_vec4(k) =~= seq![0x61707865u32,0x3320646eu32,0x79622d32u32,0x6b206574u32]);
        refill::repeated(k,x.a);
        refill::repeated(b,x.b);
        refill::repeated(c,x.c);
        refill::begin(x,*state,drounds as nat);
        assert(ops::width(x,16));
    }
    #[verus_spec(invariant
        ops::ops::<Q>(16),
        ops::width(x,16),
        refill::progress(x,*state,drounds as nat,(drounds-_i) as nat),
    )]
    /* Origin Rust: for _ in 0..drounds { x = round(x); x = undiagonalize(round(diagonalize(x))); }
    Name the loop index for the invariant and intermediate values for the
    correspondence lemma, retaining evaluation order.
    */
    for _i in 0..drounds {
        let col = round(x);
        let diagonal = diagonalize(col);
        let rotated = round(diagonal);
        let next = undiagonalize(rotated);
        proof! {
            refill::step(x,col,diagonal,rotated,next,*state,drounds as nat,(drounds-_i) as nat);
        }
        x = next;
    }
    let kk = Q::from_lanes([k, k, k, k]);
    let sb0: U = m.unpack(state.b);
    let sb = Q::from_lanes([sb0, sb0, sb0, sb0]);
    let sc0: U = m.unpack(state.c);
    let sc = Q::from_lanes([sc0, sc0, sc0, sc0]);
    #[cfg(target_endian = "big")]
    let sd = d0123_be::<Mach, U, Q>(m, state.d);
    #[cfg(target_endian = "little")]
    let sd = d0123::<Mach, V, W, S, Q>(m, state.d);
    let sums = (x.a + kk, x.b + sb, x.c + sc, x.d + sd);
    let results = Q::transpose4(sums.0, sums.1, sums.2, sums.3);
    proof! {
        ops::transpose_rows(
            spec_lanes4(sums.0), spec_lanes4(sums.1), spec_lanes4(sums.2), spec_lanes4(sums.3),
            (spec_lanes4(results.0), spec_lanes4(results.1), spec_lanes4(results.2), spec_lanes4(results.3)),
        );
        assert(spec_lanes4(results.0) == refill::result_row(x,kk,sb,sc,sd,0));
        assert(spec_lanes4(results.1) == refill::result_row(x,kk,sb,sc,sd,1));
        assert(spec_lanes4(results.2) == refill::result_row(x,kk,sb,sc,sd,2));
        assert(spec_lanes4(results.3) == refill::result_row(x,kk,sb,sc,sd,3));
    }
    /* Origin Rust:
    let results = Mach::u32x4x4::transpose4(x.a + kk, x.b + sb, x.c + sc, x.d + sd);
    out[0..16].copy_from_slice(&results.0.to_scalars());
    out[16..32].copy_from_slice(&results.1.to_scalars());
    out[32..48].copy_from_slice(&results.2.to_scalars());
    out[48..64].copy_from_slice(&results.3.to_scalars());
    state.d = add_pos(m, sd.to_lanes()[0], 4).into();
    Name the sums for the transpose proof and lane zero for the counter proof.
    Return the scalar blocks and next counter/nonce together; refill_wide copies
    the blocks and refill4 assigns the returned state.d.
    */
    let blocks = [
        results.0.to_scalars(),
        results.1.to_scalars(),
        results.2.to_scalars(),
        results.3.to_scalars(),
    ];
    let first = sd.to_lanes()[0];
    proof! {
        refill::repeated(k,kk);
        refill::repeated(sb0,sb);
        refill::repeated(sc0,sc);
        assert forall|j:int| 0 <= j < 4 implies #[trigger] blocks[j]@
            == spec_chacha_block(state.spec_seed(), (state.spec_block_pos()+j) as u64,
                                 state.spec_nonce(), drounds as nat) by {
            refill::finish_lane(x,kk,sb,sc,sd,*state,drounds as nat,j);
            assert(j == 0 || j == 1 || j == 2 || j == 3);
        }
        assert(spec_vec4(first) =~= spec_lanes4(sd).subrange(0,4));
        refill::first_lane(spec_lanes4(sd),*state,spec_vec4(first));
        reveal(ChaCha::spec_seed);
        reveal(ChaCha::spec_block_pos);
        reveal(ChaCha::spec_nonce);
    }
    let next = add_pos(first, 4);
    #[cfg(target_arch = "x86_64")]
    let next = ppv_storage::pack_words(next);
    #[cfg(not(target_arch = "x86_64"))]
    let next = next.into();
    WideBatch { blocks, next }
}

/* Origin Rust:
fn refill_wide(state: &mut ChaCha, drounds: u32, out: &mut [u32; BUFSZ]) {
    ...
    dispatch_inner(state, drounds, out)
}
Copy the returned blocks into out here and return batch.next to refill4 so
Verus can check the output assembly separately from CPU-feature dispatch.
*/
#[verus_verify]
#[verus_spec(next => ensures pair(spec_vec4(next), 0) == (state.spec_block_pos() + 4) as u64,
        pair(spec_vec4(next), 2) == state.spec_nonce(),
        final(out)@ == spec_refill4(state.spec_seed(), state.spec_block_pos(), state.spec_nonce(), drounds as nat))]
#[inline(always)]
fn refill_wide(state: &ChaCha, drounds: u32, out: &mut [u32; BUFSZ]) -> vec128_storage {
    let batch = dispatch_wide(state, drounds);
    out[0..16].copy_from_slice(&batch.blocks[0]);
    out[16..32].copy_from_slice(&batch.blocks[1]);
    out[32..48].copy_from_slice(&batch.blocks[2]);
    out[48..64].copy_from_slice(&batch.blocks[3]);
    proof! {
        assert(out@.subrange(0,16) =~= batch.blocks[0]@);
        assert(out@.subrange(16,32) =~= batch.blocks[1]@);
        assert(out@.subrange(32,48) =~= batch.blocks[2]@);
        assert(out@.subrange(48,64) =~= batch.blocks[3]@);
        refill::finish(batch, *state, drounds as nat, out@);
    }
    batch.next
}

/* Origin Rust:
dispatch!(m, Mach, {
    fn dispatch_inner(state: &mut ChaCha, drounds: u32, out: &mut [u32; BUFSZ]) {
        refill_wide_impl(m, state, drounds, out);
    }
});
Isolate dispatch behind a read-only state and a by-value WideBatch return.
The entire dispatch_wide body is trusted, including feature checks, unsafe
target_feature/instance glue, and the concrete call to refill_wide_impl.
The generic body is verified under explicit operator, counter, and refill laws.
The selected Machine is not proved to satisfy them. The four output blocks
and next counter/nonce therefore rely on the trusted dispatch contract.
*/
#[verus_verify]
#[verus_spec(batch => ensures refill::batch_ok(batch, *state, drounds as nat))]
#[verifier::external_body]
fn dispatch_wide(state: &ChaCha, drounds: u32) -> WideBatch {
    dispatch!(m, Mach, {
        fn dispatch_inner(state: &ChaCha, drounds: u32) -> WideBatch {
            refill_wide_impl::<
                Mach,
                Mach::u64x2,
                Mach::u64x2x4,
                ppv_lite86::vec512_storage,
                Mach::u32x4,
                Mach::u32x4x4,
            >(m, state, drounds)
        }
    });
    dispatch_inner(state, drounds)
}

// Single-block, rounds-only; shared by try_apply_keystream for tails shorter than BUFSZ
// and XChaCha's setup step.
/* Origin Rust:
dispatch!(m, Mach, {
    fn refill_narrow_rounds(state: &mut ChaCha, drounds: u32) -> State<vec128_storage> { ... }
});
Keep a named item for file-level verification. The dispatch body is unverified.
*/
#[inline]
fn refill_narrow_rounds(state: &mut ChaCha, drounds: u32) -> State<vec128_storage> {
    dispatch!(m, Mach, {
        fn dispatch_inner(state: &mut ChaCha, drounds: u32) -> State<vec128_storage> {
            let k: Mach::u32x4 = m.vec([0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574]);
            let mut x = State {
                a: k,
                b: m.unpack(state.b),
                c: m.unpack(state.c),
                d: m.unpack(state.d),
            };
            for _ in 0..drounds {
                x = round(x);
                x = undiagonalize(round(diagonalize(x)));
            }
            State {
                a: x.a.into(),
                b: x.b.into(),
                c: x.c.into(),
                d: x.d.into(),
            }
        }
    });
    dispatch_inner(state, drounds)
}

/* Origin Rust: Verus cannot attach #[verus_spec] or verify dispatch_light128!
because its expansion uses unsupported target_feature attributes.
dispatch_light128!(m, Mach, {
    fn set_stream_param(state: &mut ChaCha, param: u32, value: u64) {
        let d: Mach::u32x4 = m.unpack(state.d);
        state.d = d
            .insert((value >> 32) as u32, (param << 1) | 1)
            .insert(value as u32, param << 1)
            .into();
    }
});
Equivalent pure-Rust lane packing using get_stream_param and vec128_storage::from.
*/
#[verus_verify]
#[verus_spec(requires param <= 1,
    ensures final(state).spec_seed() == old(state).spec_seed(),
        final(state).spec_nonce() == (if param == 1 { value } else { old(state).spec_nonce() }),
        final(state).spec_block_pos() == (if param == 0 { value } else { old(state).spec_block_pos() }))]
fn set_stream_param(state: &mut ChaCha, param: u32, value: u64) {
    let other = get_stream_param(state, if param == 0 { 1 } else { 0 });
    let pos = if param == 0 { value } else { other };
    let nonce = if param == 1 { value } else { other };
    let words = [
        pos as u32,
        (pos >> 32) as u32,
        nonce as u32,
        (nonce >> 32) as u32,
    ];
    state.d = vec128_storage::from(words);
    proof! {
        reveal(ChaCha::spec_seed);
        reveal(ChaCha::spec_nonce);
        reveal(ChaCha::spec_block_pos);
        assert(spec_vec4(state.d) == words@);
        join_halves(pos);
        join_halves(nonce);
        assert(state.spec_block_pos() == pos);
        assert(state.spec_nonce() == nonce);
    }
}

/* Origin Rust: Verus cannot attach #[verus_spec] or verify dispatch_light128!
because its expansion uses unsupported target_feature attributes.
dispatch_light128!(m, Mach, {
    fn get_stream_param(state: &ChaCha, param: u32) -> u64 {
        let d: Mach::u32x4 = m.unpack(state.d);
        ((d.extract((param << 1) | 1) as u64) << 32) | d.extract(param << 1) as u64
    }
});
Reuse get_seed to expose the little-endian bytes of state.d and decode the selected u64 lane pair.
*/
#[verus_verify]
#[verus_spec(requires param <= 1, returns if param == 0 { state.spec_block_pos() } else { state.spec_nonce() })]
fn get_stream_param(state: &ChaCha, param: u32) -> u64 {
    let bytes = get_seed(&ChaCha {
        b: state.d,
        c: state.d,
        d: state.d,
    });
    proof! {
        reveal(ChaCha::spec_seed);
        reveal(ChaCha::spec_block_pos);
        reveal(ChaCha::spec_nonce);
    }
    if param == 0 {
        let low = read_u32le(&bytes[0..4]);
        let high = read_u32le(&bytes[4..8]);
        proof! {
            let words = spec_vec4(state.d);
            let w0 = words[0];
            let w1 = words[1];
            assert((w0 >> 0) as u8 == w0 as u8) by (bit_vector);
            assert((w1 >> 0) as u8 == w1 as u8) by (bit_vector);
            assert(bytes@.subrange(0, 4) =~= spec_u32_to_le_bytes(w0));
            assert(bytes@.subrange(4, 8) =~= spec_u32_to_le_bytes(w1));
            lemma_little_endian_round_trip(w0);
            lemma_little_endian_round_trip(w1);
            assert(low == w0);
            assert(high == w1);
            assert(((high as u64) << 32) | (low as u64) == state.spec_block_pos());
        }
        ((high as u64) << 32) | (low as u64)
    } else {
        let low = read_u32le(&bytes[8..12]);
        let high = read_u32le(&bytes[12..16]);
        proof! {
            let words = spec_vec4(state.d);
            let w2 = words[2];
            let w3 = words[3];
            assert((w2 >> 0) as u8 == w2 as u8) by (bit_vector);
            assert((w3 >> 0) as u8 == w3 as u8) by (bit_vector);
            assert(bytes@.subrange(8, 12) =~= spec_u32_to_le_bytes(w2));
            assert(bytes@.subrange(12, 16) =~= spec_u32_to_le_bytes(w3));
            lemma_little_endian_round_trip(w2);
            lemma_little_endian_round_trip(w3);
            assert(low == w2);
            assert(high == w3);
            assert(((high as u64) << 32) | (low as u64) == state.spec_nonce());
        }
        ((high as u64) << 32) | (low as u64)
    }
}

/* Origin Rust: Verus cannot attach #[verus_spec] or #[verifier::external_body]
directly to a macro invocation, so the function wraps the dispatch.
dispatch_light128!(m, Mach, {
    fn get_seed(state: &ChaCha) -> [u8; 32] { ... }
});
*/
#[verus_verify]
#[verus_spec(returns state.spec_seed())]
#[verifier::external_body]
fn get_seed(state: &ChaCha) -> [u8; 32] {
    dispatch_light128!(m, Mach, {
        fn dispatch_inner(state: &ChaCha) -> [u8; 32] {
            let b: Mach::u32x4 = m.unpack(state.b);
            let c: Mach::u32x4 = m.unpack(state.c);
            let mut key = [0u8; 32];
            b.write_le(&mut key[..16]);
            c.write_le(&mut key[16..]);
            key
        }
    });
    dispatch_inner(state)
}

verus! {
// The inverse direction is needed when reconstructing a seed from packed lanes.
proof fn lemma_decode_bytes(bytes: Seq<u8>)
    requires bytes.len() == 4,
    ensures spec_u32_to_le_bytes(spec_read_u32le(bytes)) == bytes,
{
    let a = bytes[0];
    let b = bytes[1];
    let c = bytes[2];
    let d = bytes[3];
    let w = spec_read_u32le(bytes);
    assert(w as u8 == a && (w >> 8) as u8 == b &&
        (w >> 16) as u8 == c && (w >> 24) as u8 == d) by (bit_vector)
        requires w == ((a as u32) | ((b as u32) << 8) | ((c as u32) << 16) | ((d as u32) << 24));
    assert(spec_u32_to_le_bytes(w) =~= bytes);
}

proof fn lemma_key_half(key: Seq<u8>, start: int, words: Seq<u32>)
    requires
        0 <= start,
        start + 16 <= key.len(),
        words.len() == 4,
        forall|i: int|
            0 <= i < 4 ==> #[trigger] words[i] == spec_read_u32le(
                key.subrange(start + 4 * i, start + 4 * i + 4),
            ),
    ensures
        crate::external::spec_words_to_le_bytes(words) == key.subrange(start, start + 16),
{
    let bytes = crate::external::spec_words_to_le_bytes(words);
    assert forall|j: int| 0 <= j < 16 implies #[trigger] bytes[j] == key[start + j] by {
        let i = j / 4;
        let chunk = key.subrange(start + 4 * i, start + 4 * i + 4);
        lemma_decode_bytes(chunk);
        assert(spec_u32_to_le_bytes(words[i]) == chunk);
        assert(chunk[j % 4] == key[start + j]);
        if j % 4 == 0 {
        } else if j % 4 == 1 {
        } else if j % 4 == 2 {
        } else {
        }
    }
    assert(bytes =~= key.subrange(start, start + 16));
}
}
#[verus_verify]
#[verus_spec(result => requires xs@.len() == 4,
    ensures result == spec_read_u32le(xs@), spec_u32_to_le_bytes(result) == xs@)]
fn read_u32le(xs: &[u8]) -> u32 {
    proof! { lemma_decode_bytes(xs@); }
    assert_eq!(xs.len(), 4);
    u32::from(xs[0]) | (u32::from(xs[1]) << 8) | (u32::from(xs[2]) << 16) | (u32::from(xs[3]) << 24)
}

/* Origin Rust: Verus cannot attach #[verus_spec] or verify dispatch_light128!
because its expansion uses unsupported target_feature attributes.
dispatch_light128!(m, Mach, {
    fn init_chacha(key: &[u8; 32], nonce: &[u8]) -> ChaCha {
        let ctr_nonce = [
            0,
            if nonce.len() == 12 { read_u32le(&nonce[0..4]) } else { 0 },
            read_u32le(&nonce[nonce.len() - 8..nonce.len() - 4]),
            read_u32le(&nonce[nonce.len() - 4..]),
        ];
        let key0: Mach::u32x4 = m.read_le(&key[..16]);
        let key1: Mach::u32x4 = m.read_le(&key[16..]);
        ChaCha { b: key0.into(), c: key1.into(), d: ctr_nonce.into() }
    }
});
Decode the same little-endian words and pack them via the existing vec128_storage::from contract.
*/
#[verus_verify(spinoff_prover)]
#[verus_spec(result => requires nonce@.len() >= 8,
    ensures result.spec_seed() == *key, result.spec_nonce() == spec_nonce_from_slice(nonce@),
        result.spec_block_pos() == (if nonce@.len() == 12 { (spec_read_u32le(nonce@) as u64) << 32 } else { 0 }))]
fn init_chacha(key: &[u8; 32], nonce: &[u8]) -> ChaCha {
    let ctr_nonce = [
        0,
        if nonce.len() == 12 {
            read_u32le(&nonce[0..4])
        } else {
            0
        },
        read_u32le(&nonce[nonce.len() - 8..nonce.len() - 4]),
        read_u32le(&nonce[nonce.len() - 4..]),
    ];
    let key0: [u32; 4] = [
        read_u32le(&key[0..4]),
        read_u32le(&key[4..8]),
        read_u32le(&key[8..12]),
        read_u32le(&key[12..16]),
    ];
    let key1: [u32; 4] = [
        read_u32le(&key[16..20]),
        read_u32le(&key[20..24]),
        read_u32le(&key[24..28]),
        read_u32le(&key[28..32]),
    ];
    proof! {
        assert forall |i: int| 0 <= i < 4 implies
            #[trigger] key0@[i] == spec_read_u32le(key@.subrange(4 * i, 4 * i + 4)) by {
            if i == 0 {
                assert(key0@[0] == spec_read_u32le(key@.subrange(0, 4)));
            } else if i == 1 {
                assert(key0@[1] == spec_read_u32le(key@.subrange(4, 8)));
            } else if i == 2 {
                assert(key0@[2] == spec_read_u32le(key@.subrange(8, 12)));
            } else {
                assert(i == 3);
                assert(key0@[3] == spec_read_u32le(key@.subrange(12, 16)));
            }
        };
        assert forall |i: int| 0 <= i < 4 implies
            #[trigger] key1@[i] == spec_read_u32le(key@.subrange(16 + 4 * i, 16 + 4 * i + 4)) by {
            if i == 0 {
                assert(key1@[0] == spec_read_u32le(key@.subrange(16, 20)));
            } else if i == 1 {
                assert(key1@[1] == spec_read_u32le(key@.subrange(20, 24)));
            } else if i == 2 {
                assert(key1@[2] == spec_read_u32le(key@.subrange(24, 28)));
            } else {
                assert(i == 3);
                assert(key1@[3] == spec_read_u32le(key@.subrange(28, 32)));
            }
        };
        lemma_key_half(key@, 0, key0@);
        lemma_key_half(key@, 16, key1@);
    }
    let state = ChaCha {
        b: vec128_storage::from(key0),
        c: vec128_storage::from(key1),
        d: vec128_storage::from(ctr_nonce),
    };
    proof! {
        reveal(ChaCha::spec_seed);
        reveal(ChaCha::spec_nonce);
        reveal(ChaCha::spec_block_pos);
        assert(spec_vec4(state.b) == key0@);
        assert(spec_vec4(state.c) == key1@);
        assert(spec_vec4(state.d) == ctr_nonce@);
        let lo = crate::external::spec_words_to_le_bytes(spec_vec4(state.b));
        let hi = crate::external::spec_words_to_le_bytes(spec_vec4(state.c));
        assert(lo == key@.subrange(0, 16));
        assert(hi == key@.subrange(16, 32));
        assert(state.spec_seed()@ =~= lo + hi);
        assert(lo + hi =~= key@);
        assert(state.spec_seed() =~= *key);
        let high = ctr_nonce[1];
        assert((((high as u64) << 32) | 0u64) == ((high as u64) << 32)) by (bit_vector);
        assert(state.spec_block_pos() == (high as u64) << 32);
        assert((0u64 << 32) == 0u64) by (bit_vector);
        if nonce@.len() == 12 {
            assert(spec_read_u32le(nonce@.subrange(0, 4)) == spec_read_u32le(nonce@));
        }
    }
    state
}

/* Origin Rust:
dispatch_light128!(m, Mach, {
    fn init_chacha_x(key: &[u8; 32], nonce: &[u8; 24], rounds: u32) -> ChaCha { ... }
});
Keep XChaCha setup as a named item for file-level verification. The dispatch
body is unverified.
*/
#[inline]
fn init_chacha_x(key: &[u8; 32], nonce: &[u8; 24], rounds: u32) -> ChaCha {
    dispatch_light128!(m, Mach, {
        fn dispatch_inner(key: &[u8; 32], nonce: &[u8; 24], rounds: u32) -> ChaCha {
            let key0: Mach::u32x4 = m.read_le(&key[..16]);
            let key1: Mach::u32x4 = m.read_le(&key[16..]);
            let nonce0: Mach::u32x4 = m.read_le(&nonce[..16]);
            let mut state = ChaCha {
                b: key0.into(),
                c: key1.into(),
                d: nonce0.into(),
            };
            let x = refill_narrow_rounds(&mut state, rounds);
            let ctr_nonce1 = [0, 0, read_u32le(&nonce[16..20]), read_u32le(&nonce[20..24])];
            state.b = x.a;
            state.c = x.d;
            state.d = ctr_nonce1.into();
            state
        }
    });
    dispatch_inner(key, nonce, rounds)
}
verus! {
spec fn zero_seed() -> [u8; 32] {
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
}
spec fn vector_0() -> Seq<u32> {
    seq![0xade0b876u32, 0x903df1a0, 0xe56a5d40, 0x28bd8653, 0xb819d2bd, 0x1aed8da0, 0xccef36a8,
        0xc70d778b, 0x7c5941da, 0x8d485751, 0x3fe02477, 0x374ad8b8, 0xf4b8436a, 0x1ca11815, 0x69b687c3, 0x8665eeb2,]
}
proof fn lemma_little_endian_round_trip(word: u32)
    ensures spec_read_u32le(spec_u32_to_le_bytes(word)) == word,
{
    assert((word as u8 as u32) | (((word >> 8) as u8 as u32) << 8) |
        (((word >> 16) as u8 as u32) << 16) | (((word >> 24) as u8 as u32) << 24) == word) by (bit_vector);
}
proof fn lemma_rfc_vector_0()
    ensures spec_chacha_block(zero_seed(), 0, 0, 10) == vector_0(),
{
    assert(spec_chacha_block(zero_seed(), 0, 0, 10) =~= vector_0()) by (compute_only);
}
}
