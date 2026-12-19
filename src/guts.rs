// Copyright 2019 The CryptoCorrosion Contributors
// Copyright 2020 Developers of the Rand project.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

//! The ChaCha random number generator.
use vstd::prelude::*;
use ppv_lite86::{dispatch, dispatch_light128};
pub use ppv_lite86::Machine;
use ppv_lite86::{vec128_storage, ArithOps, BitOps32, LaneWords4, MultiLane, Store, StoreBytes, Vec4, Vec4Ext, Vector};
#[cfg(target_arch="x86_64")]
#[path="external/ppv_storage.rs"]
mod ppv_storage;
#[cfg(verus_keep_ghost)]
use crate::external::{spec_vec4,spec_lanes4,spec_u32_byte,spec_shuffle_lane_1230,spec_shuffle_lane_2301,spec_shuffle_lane_3012,lemma_shuffle_inverse,lemma_shuffle16,mapping16};

pub(crate) const BLOCK: usize = 16;
pub(crate) const BLOCK64: u64 = BLOCK as u64;
const LOG2_BUFBLOCKS: u64 = 2;
const BUFBLOCKS: u64 = 1 << LOG2_BUFBLOCKS;
pub(crate) const BUFSZ64: u64 = BLOCK64 * BUFBLOCKS;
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
#[inline(always)]
pub(crate) fn round<V: ArithOps + BitOps32>(mut x: State<V>) -> State<V> {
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
spec fn pair(words: Seq<u32>, i: int) -> u64 {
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
    pub fn new(key: &[u8; 32], nonce: &[u8]) -> Self { init_chacha(key, nonce) }
    #[inline(always)]
    #[verus_spec(ensures final(self).spec_seed() == old(self).spec_seed(),
        final(self).spec_nonce() == old(self).spec_nonce(),
        final(self).spec_block_pos() == (old(self).spec_block_pos() + 4) as u64,
        final(out)@ == spec_refill4(old(self).spec_seed(), old(self).spec_block_pos(), old(self).spec_nonce(), drounds as nat))]
    pub fn refill4(&mut self, drounds: u32, out: &mut [u32; BUFSZ]) { refill_wide(self, drounds, out) }
    #[inline(always)]
    #[verus_spec(ensures final(self).spec_block_pos() == value,
        final(self).spec_seed() == old(self).spec_seed(), final(self).spec_nonce() == old(self).spec_nonce())]
    pub fn set_block_pos(&mut self, value: u64) { set_stream_param(self, STREAM_PARAM_BLOCK, value) }
    #[inline(always)]
    #[verus_spec(returns self.spec_block_pos())]
    pub fn get_block_pos(&self) -> u64 { get_stream_param(self, STREAM_PARAM_BLOCK) }
    #[inline(always)]
    #[verus_spec(ensures final(self).spec_nonce() == value,
        final(self).spec_seed() == old(self).spec_seed(), final(self).spec_block_pos() == old(self).spec_block_pos())]
    pub fn set_nonce(&mut self, value: u64) { set_stream_param(self, STREAM_PARAM_NONCE, value) }
    #[inline(always)]
    #[verus_spec(returns self.spec_nonce())]
    pub fn get_nonce(&self) -> u64 { get_stream_param(self, STREAM_PARAM_NONCE) }
    #[inline(always)]
    #[verus_spec(returns self.spec_seed())]
    pub fn get_seed(&self) -> [u8; 32] { get_seed(self) }
}
verus! {
proof fn join_halves(value: u64)
    ensures ((((value >> 32) as u32 as u64) << 32) | (value as u32 as u64)) == value,
{
    assert(((((value >> 32) as u32 as u64) << 32) | (value as u32 as u64)) == value) by (bit_vector);
}
}
// Use logical word indices on both endiannesses. Only the low pair wraps.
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
#[inline(always)]
#[cfg(target_endian = "big")]
fn d0123<Mach: Machine>(m: Mach, d: vec128_storage) -> Mach::u32x4x4 {
    let d0: Mach::u32x4 = m.unpack(d);
    Mach::u32x4x4::from_lanes([d0, add_pos(d0, 1), add_pos(d0, 2), add_pos(d0, 3)])
}
#[inline(always)]
#[cfg(target_endian = "little")]
fn d0123<Mach: Machine>(m: Mach, d: vec128_storage) -> Mach::u32x4x4 {
    let d0: Mach::u64x2 = m.unpack(d);
    let incr = Mach::u64x2x4::from_lanes([m.vec([0, 0]), m.vec([1, 0]), m.vec([2, 0]), m.vec([3, 0])]);
    m.unpack((Mach::u64x2x4::from_lanes([d0, d0, d0, d0]) + incr).into())
}
#[allow(clippy::many_single_char_names)]
#[inline(always)]
fn refill_wide_impl<Mach: Machine>(m: Mach, state: &mut ChaCha, drounds: u32, out: &mut [u32; BUFSZ]) {
    let k = m.vec([0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574]);
    let b = m.unpack(state.b);
    let c = m.unpack(state.c);
    let mut x = State {
        a: Mach::u32x4x4::from_lanes([k, k, k, k]),
        b: Mach::u32x4x4::from_lanes([b, b, b, b]),
        c: Mach::u32x4x4::from_lanes([c, c, c, c]),
        d: d0123(m, state.d),
    };
    for _ in 0..drounds {
        x = round(x);
        x = undiagonalize(round(diagonalize(x)));
    }
    let kk = Mach::u32x4x4::from_lanes([k, k, k, k]);
    let sb = m.unpack(state.b);
    let sb = Mach::u32x4x4::from_lanes([sb, sb, sb, sb]);
    let sc = m.unpack(state.c);
    let sc = Mach::u32x4x4::from_lanes([sc, sc, sc, sc]);
    let sd = d0123(m, state.d);
    let results = Mach::u32x4x4::transpose4(x.a + kk, x.b + sb, x.c + sc, x.d + sd);
    out[0..16].copy_from_slice(&results.0.to_scalars());
    out[16..32].copy_from_slice(&results.1.to_scalars());
    out[32..48].copy_from_slice(&results.2.to_scalars());
    out[48..64].copy_from_slice(&results.3.to_scalars());
    state.d = add_pos(sd.to_lanes()[0], 4).into();
}
#[verus_verify]
#[verus_spec(ensures final(state).spec_seed() == old(state).spec_seed(), final(state).spec_nonce() == old(state).spec_nonce(),
        final(state).spec_block_pos() == (old(state).spec_block_pos() + 4) as u64,
        final(out)@ == spec_refill4(old(state).spec_seed(), old(state).spec_block_pos(), old(state).spec_nonce(), drounds as nat))]
#[verifier::external_body]
fn refill_wide(state: &mut ChaCha, drounds: u32, out: &mut [u32; BUFSZ]) {
    dispatch!(m, Mach, {
        fn dispatch_inner(state: &mut ChaCha, drounds: u32, out: &mut [u32; BUFSZ]) {
            refill_wide_impl(m, state, drounds, out);
        }
    });
    dispatch_inner(state, drounds, out)
}
dispatch!(m, Mach, {
    fn refill_narrow_rounds(state: &mut ChaCha, drounds: u32) -> State<vec128_storage> {
        let k: Mach::u32x4 = m.vec([0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574]);
        let mut x = State { a: k, b: m.unpack(state.b), c: m.unpack(state.c), d: m.unpack(state.d) };
        for _ in 0..drounds {
            x = round(x);
            x = undiagonalize(round(diagonalize(x)));
        }
        State { a: x.a.into(), b: x.b.into(), c: x.c.into(), d: x.d.into() }
    }
});
#[verus_verify]
#[verus_spec(result => requires param <= 1, ensures
    spec_vec4(result) == spec_vec4(d).update(((param << 1) | 1) as int, (value >> 32) as u32)
        .update((param << 1) as int, value as u32),
    pair(spec_vec4(result),0) == (if param == 0 { value } else { pair(spec_vec4(d),0) }),
    pair(spec_vec4(result),2) == (if param == 1 { value } else { pair(spec_vec4(d),2) }))]
#[inline(always)]
fn set_stream_param_vec<V: Vec4<u32>>(d: V, param: u32, value: u64) -> V {
    proof! {
        join_halves(value);
        assert(param <= 1 ==> (((param << 1) | 1) < 4)) by (bit_vector);
        assert(param <= 1 ==> ((param << 1) < 4)) by (bit_vector);
        assert(param == 0 ==> ((param << 1) | 1) == 1 && (param << 1) == 0) by (bit_vector);
        assert(param == 1 ==> ((param << 1) | 1) == 3 && (param << 1) == 2) by (bit_vector);
    }
    d.insert((value >> 32) as u32, (param << 1) | 1).insert(value as u32, param << 1)
}
#[cfg(target_arch="x86_64")]
#[verus_verify]
#[verus_spec(requires param <= 1,
    ensures final(state).spec_seed() == old(state).spec_seed(),
        final(state).spec_nonce() == (if param == 1 { value } else { old(state).spec_nonce() }),
        final(state).spec_block_pos() == (if param == 0 { value } else { old(state).spec_block_pos() }))]
#[inline(always)]
fn set_stream_param_impl<M: Machine, V: Store<vec128_storage> + Vec4<u32> + Copy>(m: M, state: &mut ChaCha, param: u32, value: u64) {
    let d: V = m.unpack(state.d);
    state.d = ppv_storage::pack_words(set_stream_param_vec(d, param, value));
    proof! { reveal(ChaCha::spec_seed); reveal(ChaCha::spec_nonce); reveal(ChaCha::spec_block_pos); }
}
#[verus_verify]
#[verus_spec(requires param <= 1,
    ensures final(state).spec_seed() == old(state).spec_seed(),
        final(state).spec_nonce() == (if param == 1 { value } else { old(state).spec_nonce() }),
        final(state).spec_block_pos() == (if param == 0 { value } else { old(state).spec_block_pos() }))]
#[verifier::external_body]
fn set_stream_param(state: &mut ChaCha, param: u32, value: u64) {
    dispatch_light128!(m, Mach, {
        fn dispatch_inner(state: &mut ChaCha, param: u32, value: u64) {
            #[cfg(target_arch="x86_64")]
            set_stream_param_impl::<Mach, Mach::u32x4>(m, state, param, value);
            #[cfg(not(target_arch="x86_64"))]
            {
                let d: Mach::u32x4 = m.unpack(state.d);
                state.d = set_stream_param_vec(d, param, value).into();
            }
        }
    });
    dispatch_inner(state, param, value)
}
#[verus_verify]
#[verus_spec(requires param <= 1, returns if param == 0 { state.spec_block_pos() } else { state.spec_nonce() })]
#[inline(always)]
fn get_stream_param_impl<M: Machine, V>(m: M, state: &ChaCha, param: u32) -> u64
    where V: Store<vec128_storage> + Vec4<u32> + Copy
{
    let d: V = m.unpack(state.d);
    proof! {
        reveal(ChaCha::spec_block_pos);
        reveal(ChaCha::spec_nonce);
        assert(param <= 1 ==> (((param << 1) | 1) < 4)) by (bit_vector);
        assert(param <= 1 ==> ((param << 1) < 4)) by (bit_vector);
        assert(param == 0 ==> ((param << 1) | 1) == 1) by (bit_vector);
        assert(param == 0 ==> (param << 1) == 0) by (bit_vector);
        assert(param == 1 ==> ((param << 1) | 1) == 3) by (bit_vector);
        assert(param == 1 ==> (param << 1) == 2) by (bit_vector);
    }
    ((d.extract((param << 1) | 1) as u64) << 32) | d.extract(param << 1) as u64
}
#[verus_verify]
#[verus_spec(requires param <= 1, returns if param == 0 { state.spec_block_pos() } else { state.spec_nonce() })]
#[verifier::external_body]
fn get_stream_param(state: &ChaCha, param: u32) -> u64 {
    dispatch_light128!(m, Mach, {
        fn dispatch_inner(state: &ChaCha, param: u32) -> u64 { get_stream_param_impl::<Mach, Mach::u32x4>(m, state, param) }
    });
    dispatch_inner(state, param)
}
#[verus_verify]
#[verus_spec(returns state.spec_seed())]
#[inline(always)]
fn get_seed_impl<M: Machine, V>(m: M, state: &ChaCha) -> [u8; 32]
    where V: Store<vec128_storage> + StoreBytes + Vec4<u32>
{
    let b: V = m.unpack(state.b);
    let c: V = m.unpack(state.c);
    let mut key = [0u8; 32];
    b.write_le(&mut key[..16]);
    c.write_le(&mut key[16..]);
    proof! {
        reveal(ChaCha::spec_seed);
        assert(key@.subrange(0, 16) == crate::external::spec_words_to_le_bytes(spec_vec4(b)));
        assert(key@.subrange(16, 32) == crate::external::spec_words_to_le_bytes(spec_vec4(c)));
        assert(key =~= state.spec_seed());
    }
    key
}
#[verus_verify]
#[verus_spec(returns state.spec_seed())]
#[verifier::external_body]
fn get_seed(state: &ChaCha) -> [u8; 32] {
    dispatch_light128!(m, Mach, {
        fn dispatch_inner(state: &ChaCha) -> [u8; 32] { get_seed_impl::<Mach, Mach::u32x4>(m, state) }
    });
    dispatch_inner(state)
}
#[verus_verify]
#[verus_spec(requires xs@.len() == 4, returns spec_read_u32le(xs@))]
fn read_u32le(xs: &[u8]) -> u32 {
    assert_eq!(xs.len(), 4);
    u32::from(xs[0]) | (u32::from(xs[1]) << 8) | (u32::from(xs[2]) << 16) | (u32::from(xs[3]) << 24)
}
#[verus_verify]
#[verus_spec(result => requires nonce@.len() >= 8,
    ensures spec_vec4(result.0) == Seq::new(4, |i: int| spec_read_u32le(key@.subrange(4 * i, 4 * i + 4))),
        spec_vec4(result.1) == Seq::new(4, |i: int| spec_read_u32le(key@.subrange(16 + 4 * i, 16 + 4 * i + 4))),
        (result.2)[0] == 0,
        (result.2)[1] == (if nonce@.len() == 12 { spec_read_u32le(nonce@.subrange(0, 4)) } else { 0 }),
        (result.2)[2] == spec_read_u32le(nonce@.subrange((nonce@.len() - 8) as int, (nonce@.len() - 4) as int)),
        (result.2)[3] == spec_read_u32le(nonce@.subrange((nonce@.len() - 4) as int, nonce@.len() as int)))]
fn init_chacha_vec<M: Machine, V>(m: M, key: &[u8; 32], nonce: &[u8]) -> (V, V, [u32; 4]) where V: StoreBytes + Store<vec128_storage> + Vec4<u32> {
    let ctr_nonce = [0, if nonce.len() == 12 { read_u32le(&nonce[0..4]) } else { 0 },
        read_u32le(&nonce[nonce.len() - 8..nonce.len() - 4]), read_u32le(&nonce[nonce.len() - 4..])];
    let k0: &[u8] = &key[..16];
    let k1: &[u8] = &key[16..];
    let key0: V = m.read_le(k0);
    let key1: V = m.read_le(k1);
    proof! {
        assert(k0@ == key@.subrange(0, 16));
        assert(k1@ == key@.subrange(16, 32));
        assert forall |i: int| 0 <= i < 4 implies
            #[trigger] spec_read_u32le(k0@.subrange(4 * i, 4 * i + 4)) == spec_read_u32le(key@.subrange(4 * i, 4 * i + 4)) by {
            assert(k0@.subrange(4 * i, 4 * i + 4) =~= key@.subrange(0, 16).subrange(4 * i, 4 * i + 4));
            assert(key@.subrange(0, 16).subrange(4 * i, 4 * i + 4) =~= key@.subrange(4 * i, 4 * i + 4));
        };
        assert forall |i: int| 0 <= i < 4 implies
            #[trigger] spec_read_u32le(k1@.subrange(4 * i, 4 * i + 4)) == spec_read_u32le(key@.subrange(16 + 4 * i, 16 + 4 * i + 4)) by {
            assert(k1@.subrange(4 * i, 4 * i + 4) =~= key@.subrange(16, 32).subrange(4 * i, 4 * i + 4));
            assert(key@.subrange(16, 32).subrange(4 * i, 4 * i + 4) =~= key@.subrange(16 + 4 * i, 16 + 4 * i + 4));
        };
        assert(spec_vec4(key0) =~= Seq::new(4, |i: int| spec_read_u32le(key@.subrange(4 * i, 4 * i + 4))));
        assert(spec_vec4(key1) =~= Seq::new(4, |i: int| spec_read_u32le(key@.subrange(16 + 4 * i, 16 + 4 * i + 4))));
    }
    (key0, key1, ctr_nonce)
}
#[verus_verify]
#[verus_spec(result => requires nonce@.len() >= 8,
    ensures result.spec_seed() == *key, result.spec_nonce() == spec_nonce_from_slice(nonce@),
        result.spec_block_pos() == (if nonce@.len() == 12 { (spec_read_u32le(nonce@) as u64) << 32 } else { 0 }))]
#[verifier::external_body]
fn init_chacha(key: &[u8; 32], nonce: &[u8]) -> ChaCha {
    dispatch_light128!(m, Mach, {
        fn dispatch_inner(key: &[u8; 32], nonce: &[u8]) -> ChaCha {
            let (key0, key1, ctr_nonce): (Mach::u32x4, Mach::u32x4, [u32; 4]) = init_chacha_vec::<Mach, Mach::u32x4>(m, key, nonce);
            ChaCha { b: key0.into(), c: key1.into(), d: ctr_nonce.into() }
        }
    });
    dispatch_inner(key, nonce)
}
dispatch_light128!(m, Mach, {
    fn init_chacha_x(key: &[u8; 32], nonce: &[u8; 24], rounds: u32) -> ChaCha {
        let key0: Mach::u32x4 = m.read_le(&key[..16]);
        let key1: Mach::u32x4 = m.read_le(&key[16..]);
        let nonce0: Mach::u32x4 = m.read_le(&nonce[..16]);
        let mut state = ChaCha { b: key0.into(), c: key1.into(), d: nonce0.into() };
        let x = refill_narrow_rounds(&mut state, rounds);
        let ctr_nonce1 = [0, 0, read_u32le(&nonce[16..20]), read_u32le(&nonce[20..24])];
        state.b = x.a;
        state.c = x.d;
        state.d = ctr_nonce1.into();
        state
    }
});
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
