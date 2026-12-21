//! Concrete SIMD backend contract lifts (x4 SSE2/SSSE3/SSE41/AVX & x2 AVX2)
//! and x86_64 `dispatch!` macro feature-guard soundness proofs.
//!
//! Reference: ppv-lite86 0.2.21
//! - `src/soft.rs`: x2 (L12-225), x4 (L231-402)
//! - `src/x86_64/mod.rs`: SseMachine / Avx2Machine (L35-103), dispatch! (L251-319)
//! - `src/x86_64/sse2.rs`: rotr_32_s3 (L171-226), u32x4x4_sse2 (L881-1000),
//!   u32x4x2_avx2 / u32x4x4_avx2 (L1436-1710).
use vstd::prelude::*;
use core::ops::{Add, AddAssign, BitXor};
use ppv_lite86::{MultiLane, RotateEachWord32, Store, Vec4Ext, Vector, vec128_storage};
use vstd::std_specs::convert::IntoSpec;
use vstd::std_specs::ops::{AddAssignSpec, AddSpec, BitXorSpec};
use crate::external::{LanesSpec, StoreSpec, spec_lanes4 as w, spec_vec4};
use crate::guts::pair;
use super::ops::{
    self, RotSpec, ScalarSpec, TransposeSpec, avx2_row, backend_transpose, counter_ops,
    lemma_avx2_rows_to_backend_transpose, ops, packing_ops, permute128, plus, refill_ops, rotate,
    row, transpose_rows, words, x4_lane_transpose, x4_lanes_concat_law, xor,
};

verus! {

// =========================================================================
// 1. SSSE3 / SSE41 / AVX / AVX2 pshufb byte-shuffle rotation constant proofs
//    ppv-lite86 0.2.21 sse2.rs:201-211 and sse2.rs:1507-1517
// =========================================================================

pub open spec fn byte_of_u64(x: u64, idx: int) -> u8 {
    ((x >> ((idx * 8) as u64)) & 0xffu64) as u8
}

pub open spec fn pshufb_table_byte(k0: u64, k1: u64, idx: int) -> u8 {
    if idx < 8 { byte_of_u64(k1, idx) } else { byte_of_u64(k0, idx - 8) }
}

pub open spec fn byte_of_u32(x: u32, idx: int) -> u8 {
    ((x >> ((idx * 8) as u32)) & 0xffu32) as u8
}

pub open spec fn pack_u32_le(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24)
}

pub open spec fn pshufb_128_lane(words4: Seq<u32>, k0: u64, k1: u64) -> Seq<u32> {
    Seq::new(4, |lane: int| {
        let i0 = pshufb_table_byte(k0, k1, 4 * lane) as int;
        let i1 = pshufb_table_byte(k0, k1, 4 * lane + 1) as int;
        let i2 = pshufb_table_byte(k0, k1, 4 * lane + 2) as int;
        let i3 = pshufb_table_byte(k0, k1, 4 * lane + 3) as int;
        pack_u32_le(
            byte_of_u32(words4[i0 / 4], i0 % 4),
            byte_of_u32(words4[i1 / 4], i1 % 4),
            byte_of_u32(words4[i2 / 4], i2 % 4),
            byte_of_u32(words4[i3 / 4], i3 % 4),
        )
    })
}

proof fn lemma_rot16_bytes(x: u32)
    ensures
        pack_u32_le(byte_of_u32(x, 2), byte_of_u32(x, 3), byte_of_u32(x, 0), byte_of_u32(x, 1))
            == ((x << 16u32) | (x >> 16u32)),
{
    let b0: u8 = ((x >> 0u32) & 0xffu32) as u8;
    let b1: u8 = ((x >> 8u32) & 0xffu32) as u8;
    let b2: u8 = ((x >> 16u32) & 0xffu32) as u8;
    let b3: u8 = ((x >> 24u32) & 0xffu32) as u8;
    assert(b0 == byte_of_u32(x, 0) && b1 == byte_of_u32(x, 1) && b2 == byte_of_u32(x, 2) && b3 == byte_of_u32(x, 3));
    assert(
        ((b2 as u32) | ((b3 as u32) << 8) | ((b0 as u32) << 16) | ((b1 as u32) << 24))
            == ((x << 16u32) | (x >> 16u32))
    ) by (bit_vector)
        requires
            b0 == ((x >> 0u32) & 0xffu32) as u8,
            b1 == ((x >> 8u32) & 0xffu32) as u8,
            b2 == ((x >> 16u32) & 0xffu32) as u8,
            b3 == ((x >> 24u32) & 0xffu32) as u8;
}

proof fn lemma_rot24_bytes(x: u32)
    ensures
        pack_u32_le(byte_of_u32(x, 3), byte_of_u32(x, 0), byte_of_u32(x, 1), byte_of_u32(x, 2))
            == ((x << 8u32) | (x >> 24u32)),
{
    let b0: u8 = ((x >> 0u32) & 0xffu32) as u8;
    let b1: u8 = ((x >> 8u32) & 0xffu32) as u8;
    let b2: u8 = ((x >> 16u32) & 0xffu32) as u8;
    let b3: u8 = ((x >> 24u32) & 0xffu32) as u8;
    assert(b0 == byte_of_u32(x, 0) && b1 == byte_of_u32(x, 1) && b2 == byte_of_u32(x, 2) && b3 == byte_of_u32(x, 3));
    assert(
        ((b3 as u32) | ((b0 as u32) << 8) | ((b1 as u32) << 16) | ((b2 as u32) << 24))
            == ((x << 8u32) | (x >> 24u32))
    ) by (bit_vector)
        requires
            b0 == ((x >> 0u32) & 0xffu32) as u8,
            b1 == ((x >> 8u32) & 0xffu32) as u8,
            b2 == ((x >> 16u32) & 0xffu32) as u8,
            b3 == ((x >> 24u32) & 0xffu32) as u8;
}

pub(crate) proof fn lemma_pshufb_rot16_constants(words4: Seq<u32>)
    requires words4.len() == 4,
    ensures
        pshufb_128_lane(words4, 0x0d0c_0f0e_0908_0b0au64, 0x0504_0706_0100_0302u64)
            == rotate(words4, 16),
{
    let k0: u64 = 0x0d0c_0f0e_0908_0b0au64;
    let k1: u64 = 0x0504_0706_0100_0302u64;
    assert(
        byte_of_u64(0x0504_0706_0100_0302u64, 0) == 2 && byte_of_u64(0x0504_0706_0100_0302u64, 1) == 3 &&
        byte_of_u64(0x0504_0706_0100_0302u64, 2) == 0 && byte_of_u64(0x0504_0706_0100_0302u64, 3) == 1 &&
        byte_of_u64(0x0504_0706_0100_0302u64, 4) == 6 && byte_of_u64(0x0504_0706_0100_0302u64, 5) == 7 &&
        byte_of_u64(0x0504_0706_0100_0302u64, 6) == 4 && byte_of_u64(0x0504_0706_0100_0302u64, 7) == 5 &&
        byte_of_u64(0x0d0c_0f0e_0908_0b0au64, 0) == 10 && byte_of_u64(0x0d0c_0f0e_0908_0b0au64, 1) == 11 &&
        byte_of_u64(0x0d0c_0f0e_0908_0b0au64, 2) == 8 && byte_of_u64(0x0d0c_0f0e_0908_0b0au64, 3) == 9 &&
        byte_of_u64(0x0d0c_0f0e_0908_0b0au64, 4) == 14 && byte_of_u64(0x0d0c_0f0e_0908_0b0au64, 5) == 15 &&
        byte_of_u64(0x0d0c_0f0e_0908_0b0au64, 6) == 12 && byte_of_u64(0x0d0c_0f0e_0908_0b0au64, 7) == 13
    ) by (compute);
    assert(pshufb_128_lane(words4, k0, k1) =~= rotate(words4, 16)) by {
        assert forall|lane: int| 0 <= lane < 4 implies
            #[trigger] pshufb_128_lane(words4, k0, k1)[lane] == rotate(words4, 16)[lane] by
        {
            lemma_rot16_bytes(words4[lane]);
            assert(lane == 0 || lane == 1 || lane == 2 || lane == 3);
        };
    };
}

pub(crate) proof fn lemma_pshufb_rot24_constants(words4: Seq<u32>)
    requires words4.len() == 4,
    ensures
        pshufb_128_lane(words4, 0x0e0d_0c0f_0a09_080bu64, 0x0605_0407_0201_0003u64)
            == rotate(words4, 24),
{
    let k0: u64 = 0x0e0d_0c0f_0a09_080bu64;
    let k1: u64 = 0x0605_0407_0201_0003u64;
    assert(
        byte_of_u64(0x0605_0407_0201_0003u64, 0) == 3 && byte_of_u64(0x0605_0407_0201_0003u64, 1) == 0 &&
        byte_of_u64(0x0605_0407_0201_0003u64, 2) == 1 && byte_of_u64(0x0605_0407_0201_0003u64, 3) == 2 &&
        byte_of_u64(0x0605_0407_0201_0003u64, 4) == 7 && byte_of_u64(0x0605_0407_0201_0003u64, 5) == 4 &&
        byte_of_u64(0x0605_0407_0201_0003u64, 6) == 5 && byte_of_u64(0x0605_0407_0201_0003u64, 7) == 6 &&
        byte_of_u64(0x0e0d_0c0f_0a09_080bu64, 0) == 11 && byte_of_u64(0x0e0d_0c0f_0a09_080bu64, 1) == 8 &&
        byte_of_u64(0x0e0d_0c0f_0a09_080bu64, 2) == 9 && byte_of_u64(0x0e0d_0c0f_0a09_080bu64, 3) == 10 &&
        byte_of_u64(0x0e0d_0c0f_0a09_080bu64, 4) == 15 && byte_of_u64(0x0e0d_0c0f_0a09_080bu64, 5) == 12 &&
        byte_of_u64(0x0e0d_0c0f_0a09_080bu64, 6) == 13 && byte_of_u64(0x0e0d_0c0f_0a09_080bu64, 7) == 14
    ) by (compute);
    assert(pshufb_128_lane(words4, k0, k1) =~= rotate(words4, 24)) by {
        assert forall|lane: int| 0 <= lane < 4 implies
            #[trigger] pshufb_128_lane(words4, k0, k1)[lane] == rotate(words4, 24)[lane] by
        {
            lemma_rot24_bytes(words4[lane]);
            assert(lane == 0 || lane == 1 || lane == 2 || lane == 3);
        };
    };
}

// =========================================================================
// 2. x4 backend family (SSE2 / SSSE3 / SSE41 / AVX / Generic)
//    Lifts 128-bit primitive U/V laws through soft.rs x4 forwarding into
//    the full 512-bit refill_wide_impl preconditions.
// =========================================================================

pub(crate) open spec fn x4_u64_lanes_law<V: Copy, W: MultiLane<[V; 4]>>() -> bool {
    forall|a: [V; 4]| #[trigger] W::lanes(a).len() == 16 && words(W::lanes(a)) ==
        Seq::new(8, |i: int| pair(spec_vec4(a[i / 2]), 2 * (i % 2)))
}

// Minimal 128-bit + x4-forwarding obligations for SSE2 / SSSE3 / SSE41 / AVX / Generic.
// Replaces monolithic 512-bit assumptions on Q/W with 4-word U, 2x64-bit V,
// and per-slot soft.rs:240-402 forwarding.
pub(crate) closed spec fn x4_primitive_ops<V, W, S, U, Q>() -> bool
where
    V: Copy + MultiLane<[u64; 2]> + Add<Output = V>,
    W: Copy + MultiLane<[V; 4]> + Add<Output = W> + Into<S>,
    U: Copy + MultiLane<[u32; 4]> + Into<vec128_storage>
        + Add<Output = U> + AddAssign + BitXor<Output = U> + RotateEachWord32,
    Q: Copy + MultiLane<[U; 4]> + Store<S> + Vec4Ext<U> + Vector<[u32; 16]>
        + Add<Output = Q> + AddAssign + BitXor<Output = Q> + RotateEachWord32,
{
    // (a) 128-bit u32x4 primitive laws (sse2.rs:14-38,128,171-226)
    &&& ops::<U>(4)
    &&& U::obeys_add_spec()
    &&& U::obeys_lanes()
    &&& packing_ops::<U>()
    &&& forall|a: [u32; 4]| #[trigger] U::lanes(a) == a@
    &&& forall|a: U, b: U| #![trigger a.add_req(b)] #![trigger a.add_spec(b)]
        w(a).len() == 4 && w(b).len() == 4 ==> a.add_req(b) && w(a.add_spec(b)) == plus(w(a), w(b))
    // (b) 128-bit u64x2 primitive laws (sse2.rs:457-460)
    &&& V::obeys_lanes()
    &&& V::obeys_add_spec()
    &&& forall|a: [u64; 2]| #![trigger V::lanes(a)]
        V::lanes(a).len() == 4 && pair(V::lanes(a), 0) == a[0] && pair(V::lanes(a), 2) == a[1]
    &&& forall|a: V, b: V| #![trigger a.add_req(b)] #![trigger a.add_spec(b)]
        w(a).len() == 4 && w(b).len() == 4 ==>
            a.add_req(b) && w(a.add_spec(b)).len() == 4 &&
            pair(w(a.add_spec(b)), 0) == (pair(w(a), 0) + pair(w(b), 0)) as u64 &&
            pair(w(a.add_spec(b)), 2) == (pair(w(a), 2) + pair(w(b), 2)) as u64
    // (c) x4<U> structural representation & per-lane forwarding (soft.rs:240-358, 393-402)
    &&& Q::obeys_lanes()
    &&& Q::obeys_add_spec()
    &&& Q::obeys_add_assign_spec()
    &&& Q::obeys_bitxor_spec()
    &&& Q::obeys_rot_spec()
    &&& Q::obeys_transpose()
    &&& Q::obeys_scalar()
    &&& x4_lanes_concat_law::<U, Q>()
    // Every 16-word Q has a 4-lane [U; 4] decomposition with 4-word lanes
    &&& forall|x: Q| #![auto] w(x).len() == 16 ==> exists|lx: [U; 4]| #![auto]
        w(x) == Q::lanes(lx) &&
        w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4
    // Per-lane forwarding for Add, AddAssign, BitXor, RotateEachWord32
    &&& forall|a: Q, b: Q, la: [U; 4], lb: [U; 4]|
        #![trigger a.add_req(b), Q::lanes(la), Q::lanes(lb)]
        #![trigger a.add_spec(b), Q::lanes(la), Q::lanes(lb)]
        w(a) == Q::lanes(la) && w(b) == Q::lanes(lb) &&
        (forall|j: int| 0 <= j < 4 ==> w(#[trigger] la[j]).len() == 4 && w(#[trigger] lb[j]).len() == 4) &&
        (forall|j: int| #![auto] 0 <= j < 4 ==> la[j].add_req(lb[j])) ==>
            a.add_req(b) &&
            w(a.add_spec(b)) == Q::lanes([
                la[0].add_spec(lb[0]), la[1].add_spec(lb[1]),
                la[2].add_spec(lb[2]), la[3].add_spec(lb[3]),
            ])
    &&& forall|a: Q, b: Q, la: [U; 4], lb: [U; 4]|
        #![trigger a.add_assign_req(b), Q::lanes(la), Q::lanes(lb)]
        #![trigger a.add_assign_spec(b), Q::lanes(la), Q::lanes(lb)]
        w(a) == Q::lanes(la) && w(b) == Q::lanes(lb) &&
        (forall|j: int| 0 <= j < 4 ==> w(#[trigger] la[j]).len() == 4 && w(#[trigger] lb[j]).len() == 4) &&
        (forall|j: int| #![auto] 0 <= j < 4 ==> la[j].add_assign_req(lb[j])) ==>
            a.add_assign_req(b) &&
            w(*a.add_assign_spec(b)) == Q::lanes([
                *la[0].add_assign_spec(lb[0]), *la[1].add_assign_spec(lb[1]),
                *la[2].add_assign_spec(lb[2]), *la[3].add_assign_spec(lb[3]),
            ])
    &&& forall|a: Q, b: Q, la: [U; 4], lb: [U; 4]|
        #![trigger a.bitxor_req(b), Q::lanes(la), Q::lanes(lb)]
        #![trigger a.bitxor_spec(b), Q::lanes(la), Q::lanes(lb)]
        w(a) == Q::lanes(la) && w(b) == Q::lanes(lb) &&
        (forall|j: int| 0 <= j < 4 ==> w(#[trigger] la[j]).len() == 4 && w(#[trigger] lb[j]).len() == 4) &&
        (forall|j: int| #![auto] 0 <= j < 4 ==> la[j].bitxor_req(lb[j])) ==>
            a.bitxor_req(b) &&
            w(a.bitxor_spec(b)) == Q::lanes([
                la[0].bitxor_spec(lb[0]), la[1].bitxor_spec(lb[1]),
                la[2].bitxor_spec(lb[2]), la[3].bitxor_spec(lb[3]),
            ])
    &&& forall|a: Q, la: [U; 4]|
        #![trigger a.rot_req(), Q::lanes(la)]
        w(a) == Q::lanes(la) &&
        (forall|j: int| 0 <= j < 4 ==> w(#[trigger] la[j]).len() == 4 && la[j].rot_req()) ==>
            a.rot_req()
    &&& forall|a: Q, k: u32, la: [U; 4]|
        #![trigger a.rot_spec(k), Q::lanes(la)]
        w(a) == Q::lanes(la) && (k == 16 || k == 20 || k == 24 || k == 25) &&
        (forall|j: int| 0 <= j < 4 ==> w(#[trigger] la[j]).len() == 4 && la[j].rot_req()) ==>
            w(a.rot_spec(k)) == Q::lanes([
                la[0].rot_spec(k), la[1].rot_spec(k),
                la[2].rot_spec(k), la[3].rot_spec(k),
            ])
    // Minimal transpose_trace (no x4_row or row in external contract)
    &&& forall|a: Q, b: Q, c: Q, d: Q, r: (Q, Q, Q, Q)|
        #[trigger] Q::transpose_trace(a, b, c, d, r)
        ==> x4_lane_transpose::<U, Q>(a, b, c, d, r)
    &&& forall|a: Q| w(a).len() == 16 ==> (#[trigger] a.scalars())@ == w(a)
    // (d) x4<V> counter representation & per-lane Add forwarding (soft.rs:314,359-380)
    &&& W::obeys_lanes()
    &&& W::obeys_add_spec()
    &&& <W as IntoSpec<S>>::obeys_into_spec()
    &&& Q::preserves_words()
    &&& x4_u64_lanes_law::<V, W>()
    &&& forall|x: W| #![auto] w(x).len() == 16 ==> exists|lx: [V; 4]| #![auto]
        w(x) == W::lanes(lx) &&
        w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4
    &&& forall|a: W, b: W, la: [V; 4], lb: [V; 4]|
        #![trigger a.add_req(b), W::lanes(la), W::lanes(lb)]
        #![trigger a.add_spec(b), W::lanes(la), W::lanes(lb)]
        w(a) == W::lanes(la) && w(b) == W::lanes(lb) &&
        (forall|j: int| 0 <= j < 4 ==> w(#[trigger] la[j]).len() == 4 && w(#[trigger] lb[j]).len() == 4) &&
        (forall|j: int| #![auto] 0 <= j < 4 ==> la[j].add_req(lb[j])) ==>
            a.add_req(b) &&
            w(a.add_spec(b)) == W::lanes([
                la[0].add_spec(lb[0]), la[1].add_spec(lb[1]),
                la[2].add_spec(lb[2]), la[3].add_spec(lb[3]),
            ])
    &&& forall|a: W| w(a).len() == 16 ==> w(#[trigger] <W as IntoSpec<S>>::into_spec(a)) == w(a)
}

proof fn lemma_vec4_matches_w<U>(u: U)
    requires w(u).len() == 4,
    ensures spec_vec4(u) == w(u),
{
    assert(spec_vec4(u) =~= w(u));
}

proof fn lemma_x4_lift_ops<V, W, S, U, Q>()
where
    V: Copy + MultiLane<[u64; 2]> + Add<Output = V>,
    W: Copy + MultiLane<[V; 4]> + Add<Output = W> + Into<S>,
    U: Copy + MultiLane<[u32; 4]> + Into<vec128_storage>
        + Add<Output = U> + AddAssign + BitXor<Output = U> + RotateEachWord32,
    Q: Copy + MultiLane<[U; 4]> + Store<S> + Vec4Ext<U> + Vector<[u32; 16]>
        + Add<Output = Q> + AddAssign + BitXor<Output = Q> + RotateEachWord32,
    requires
        x4_primitive_ops::<V, W, S, U, Q>(),
    ensures
        ops::<Q>(16),
{
    reveal(ops::ops);
    assert forall|a: Q| w(a).len() == 16 implies #[trigger] a.rot_req() by {
        let la: [U; 4] = choose|lx: [U; 4]|
            w(a) == Q::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        assert(Q::lanes(la) == w(a));
        assert(a.rot_spec(16) == a.rot_spec(16));
    };
    assert forall|a: Q, k: u32|
        w(a).len() == 16 && (k == 16 || k == 20 || k == 24 || k == 25)
        implies w(#[trigger] a.rot_spec(k)) == rotate(w(a), k) by
    {
        let la: [U; 4] = choose|lx: [U; 4]|
            w(a) == Q::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        assert(Q::lanes(la) == w(a));
        let lr = [la[0].rot_spec(k), la[1].rot_spec(k), la[2].rot_spec(k), la[3].rot_spec(k)];
        assert(w(a.rot_spec(k)) == Q::lanes(lr));
        assert(w(a.rot_spec(k)) =~= rotate(w(a), k)) by {
            assert forall|i: int| 0 <= i < 16 implies #[trigger] w(a.rot_spec(k))[i] == rotate(w(a), k)[i] by {
                let j = i / 4;
                assert(j == 0 || j == 1 || j == 2 || j == 3);
                lemma_vec4_matches_w(la[j]);
                lemma_vec4_matches_w(lr[j]);
            };
        };
    };
    assert forall|a: Q, b: Q|
        w(a).len() == 16 && w(b).len() == 16
        implies #[trigger] a.add_assign_req(b) && w(*#[trigger] a.add_assign_spec(b)) == plus(w(a), w(b)) by
    {
        let la: [U; 4] = choose|lx: [U; 4]|
            w(a) == Q::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        let lb: [U; 4] = choose|lx: [U; 4]|
            w(b) == Q::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        assert(Q::lanes(la) == w(a) && Q::lanes(lb) == w(b));
        let lr = [
            *la[0].add_assign_spec(lb[0]), *la[1].add_assign_spec(lb[1]),
            *la[2].add_assign_spec(lb[2]), *la[3].add_assign_spec(lb[3]),
        ];
        assert(a.add_assign_req(b) && w(*a.add_assign_spec(b)) == Q::lanes(lr));
        assert(w(*a.add_assign_spec(b)) =~= plus(w(a), w(b))) by {
            assert forall|i: int| 0 <= i < 16 implies #[trigger] w(*a.add_assign_spec(b))[i] == plus(w(a), w(b))[i] by {
                let j = i / 4;
                assert(j == 0 || j == 1 || j == 2 || j == 3);
                lemma_vec4_matches_w(la[j]);
                lemma_vec4_matches_w(lb[j]);
                lemma_vec4_matches_w(lr[j]);
            };
        };
    };
    assert forall|a: Q, b: Q|
        w(a).len() == 16 && w(b).len() == 16
        implies #[trigger] a.bitxor_req(b) && w(#[trigger] a.bitxor_spec(b)) == xor(w(a), w(b)) by
    {
        let la: [U; 4] = choose|lx: [U; 4]|
            w(a) == Q::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        let lb: [U; 4] = choose|lx: [U; 4]|
            w(b) == Q::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        assert(Q::lanes(la) == w(a) && Q::lanes(lb) == w(b));
        let lr = [
            la[0].bitxor_spec(lb[0]), la[1].bitxor_spec(lb[1]),
            la[2].bitxor_spec(lb[2]), la[3].bitxor_spec(lb[3]),
        ];
        assert(a.bitxor_req(b) && w(a.bitxor_spec(b)) == Q::lanes(lr));
        assert(w(a.bitxor_spec(b)) =~= xor(w(a), w(b))) by {
            assert forall|i: int| 0 <= i < 16 implies #[trigger] w(a.bitxor_spec(b))[i] == xor(w(a), w(b))[i] by {
                let j = i / 4;
                assert(j == 0 || j == 1 || j == 2 || j == 3);
                lemma_vec4_matches_w(la[j]);
                lemma_vec4_matches_w(lb[j]);
                lemma_vec4_matches_w(lr[j]);
            };
        };
    };
}

proof fn lemma_x4_lift_refill_ops<V, W, S, U, Q>()
where
    V: Copy + MultiLane<[u64; 2]> + Add<Output = V>,
    W: Copy + MultiLane<[V; 4]> + Add<Output = W> + Into<S>,
    U: Copy + MultiLane<[u32; 4]> + Into<vec128_storage>
        + Add<Output = U> + AddAssign + BitXor<Output = U> + RotateEachWord32,
    Q: Copy + MultiLane<[U; 4]> + Store<S> + Vec4Ext<U> + Vector<[u32; 16]>
        + Add<Output = Q> + AddAssign + BitXor<Output = Q> + RotateEachWord32,
    requires
        x4_primitive_ops::<V, W, S, U, Q>(),
    ensures
        refill_ops::<U, Q>(),
{
    ops::lemma_x4_trace_discharges_refill::<U, Q>();
    assert forall|a: Q, b: Q|
        w(a).len() == 16 && w(b).len() == 16
        implies #[trigger] a.add_req(b) && w(#[trigger] a.add_spec(b)) == plus(w(a), w(b)) by
    {
        let la: [U; 4] = choose|lx: [U; 4]|
            w(a) == Q::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        let lb: [U; 4] = choose|lx: [U; 4]|
            w(b) == Q::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        assert(Q::lanes(la) == w(a) && Q::lanes(lb) == w(b));
        let lr = [
            la[0].add_spec(lb[0]), la[1].add_spec(lb[1]),
            la[2].add_spec(lb[2]), la[3].add_spec(lb[3]),
        ];
        assert(a.add_req(b) && w(a.add_spec(b)) == Q::lanes(lr));
        assert(w(a.add_spec(b)) =~= plus(w(a), w(b))) by {
            assert forall|i: int| 0 <= i < 16 implies #[trigger] w(a.add_spec(b))[i] == plus(w(a), w(b))[i] by {
                let j = i / 4;
                assert(j == 0 || j == 1 || j == 2 || j == 3);
                lemma_vec4_matches_w(la[j]);
                lemma_vec4_matches_w(lb[j]);
                lemma_vec4_matches_w(lr[j]);
            };
        };
    };
}

proof fn lemma_x4_lift_counter_ops<V, W, S, U, Q>()
where
    V: Copy + MultiLane<[u64; 2]> + Add<Output = V>,
    W: Copy + MultiLane<[V; 4]> + Add<Output = W> + Into<S>,
    U: Copy + MultiLane<[u32; 4]> + Into<vec128_storage>
        + Add<Output = U> + AddAssign + BitXor<Output = U> + RotateEachWord32,
    Q: Copy + MultiLane<[U; 4]> + Store<S> + Vec4Ext<U> + Vector<[u32; 16]>
        + Add<Output = Q> + AddAssign + BitXor<Output = Q> + RotateEachWord32,
    requires
        x4_primitive_ops::<V, W, S, U, Q>(),
    ensures
        counter_ops::<V, W, S, Q>(),
{
    assert forall|a: W, b: W|
        w(a).len() == 16 && w(b).len() == 16
        implies #[trigger] a.add_req(b) && w(#[trigger] a.add_spec(b)).len() == 16 &&
            words(w(a.add_spec(b))) == Seq::new(8, |i: int| (words(w(a))[i] + words(w(b))[i]) as u64) by
    {
        let la: [V; 4] = choose|lx: [V; 4]|
            w(a) == W::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        let lb: [V; 4] = choose|lx: [V; 4]|
            w(b) == W::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        assert(W::lanes(la) == w(a) && W::lanes(lb) == w(b));
        let lr = [
            la[0].add_spec(lb[0]), la[1].add_spec(lb[1]),
            la[2].add_spec(lb[2]), la[3].add_spec(lb[3]),
        ];
        assert(a.add_req(b) && w(a.add_spec(b)) == W::lanes(lr));
        assert(words(w(a.add_spec(b))) =~= Seq::new(8, |i: int| (words(w(a))[i] + words(w(b))[i]) as u64)) by {
            assert forall|i: int| 0 <= i < 8 implies
                #[trigger] words(w(a.add_spec(b)))[i] == (words(w(a))[i] + words(w(b))[i]) as u64 by
            {
                let j = i / 2;
                assert(j == 0 || j == 1 || j == 2 || j == 3);
                lemma_vec4_matches_w(la[j]);
                lemma_vec4_matches_w(lb[j]);
                lemma_vec4_matches_w(lr[j]);
                assert(i % 2 == 0 || i % 2 == 1);
            };
        };
    };
}

pub(crate) proof fn lemma_x4_backend_instantiation<V, W, S, U, Q>()
where
    V: Copy + MultiLane<[u64; 2]> + Add<Output = V>,
    W: Copy + MultiLane<[V; 4]> + Add<Output = W> + Into<S>,
    U: Copy + MultiLane<[u32; 4]> + Into<vec128_storage>
        + Add<Output = U> + AddAssign + BitXor<Output = U> + RotateEachWord32,
    Q: Copy + MultiLane<[U; 4]> + Store<S> + Vec4Ext<U> + Vector<[u32; 16]>
        + Add<Output = Q> + AddAssign + BitXor<Output = Q> + RotateEachWord32,
    requires
        x4_primitive_ops::<V, W, S, U, Q>(),
    ensures
        ops::<Q>(16),
        refill_ops::<U, Q>(),
        counter_ops::<V, W, S, Q>(),
{
    lemma_x4_lift_ops::<V, W, S, U, Q>();
    lemma_x4_lift_refill_ops::<V, W, S, U, Q>();
    lemma_x4_lift_counter_ops::<V, W, S, U, Q>();
}

// =========================================================================
// 3. AVX2 backend (Avx2Machine<NoNI>: Q = x2<u32x4x2_avx2, G0>, W = x4<u64x2_sse2>)
//    Lifts 256-bit primitive H laws + 8x _mm256_permute2x128_si256 transpose
//    into the full 512-bit refill_wide_impl preconditions.
// =========================================================================

// Minimal 8-word (256-bit) arithmetic/bit/rotate laws for u32x4x2_avx2 (sse2.rs:1475-1561).
pub(crate) open spec fn avx2_half_ops<H: Copy + Add<Output = H> + AddAssign + BitXor<Output = H> + RotateEachWord32>() -> bool {
    &&& H::obeys_add_spec() && H::obeys_add_assign_spec() && H::obeys_bitxor_spec() && H::obeys_rot_spec()
    &&& forall|a: H| w(a).len() == 8 ==> #[trigger] a.rot_req()
    &&& forall|a: H, k: u32| w(a).len() == 8 && (k == 16 || k == 20 || k == 24 || k == 25) ==>
        w(#[trigger] a.rot_spec(k)) == rotate(w(a), k)
    &&& forall|a: H, b: H| #![trigger a.add_req(b)] #![trigger a.add_spec(b)]
        w(a).len() == 8 && w(b).len() == 8 ==> a.add_req(b) && w(a.add_spec(b)) == plus(w(a), w(b))
    &&& forall|a: H, b: H| #![trigger a.add_assign_req(b)] #![trigger a.add_assign_spec(b)]
        w(a).len() == 8 && w(b).len() == 8 ==> a.add_assign_req(b) && w(*a.add_assign_spec(b)) == plus(w(a), w(b))
    &&& forall|a: H, b: H| #![trigger a.bitxor_req(b)] #![trigger a.bitxor_spec(b)]
        w(a).len() == 8 && w(b).len() == 8 ==> a.bitxor_req(b) && w(a.bitxor_spec(b)) == xor(w(a), w(b))
}

// Exact 8x _mm256_permute2x128_si256 + x2([ab, cd]) register trace of sse2.rs:1653-1681.
// Names neither `avx2_row` nor target scalar `row`.
pub(crate) open spec fn avx2_permute_transpose_with<H: Copy, Q>(
    a: Q, b: Q, c: Q, d: Q,
    r: (Q, Q, Q, Q),
    ha: [H; 2], hb: [H; 2], hc: [H; 2], hd: [H; 2],
    hr0: [H; 2], hr1: [H; 2], hr2: [H; 2], hr3: [H; 2],
) -> bool {
    &&& w(ha[0]).len() == 8 && w(ha[1]).len() == 8 && w(a) == w(ha[0]) + w(ha[1])
    &&& w(hb[0]).len() == 8 && w(hb[1]).len() == 8 && w(b) == w(hb[0]) + w(hb[1])
    &&& w(hc[0]).len() == 8 && w(hc[1]).len() == 8 && w(c) == w(hc[0]) + w(hc[1])
    &&& w(hd[0]).len() == 8 && w(hd[1]).len() == 8 && w(d) == w(hd[0]) + w(hd[1])
    // 8 calls to _mm256_permute2x128_si256 (sse2.rs:1666-1673)
    &&& w(hr0[0]) == permute128(w(a), w(b), 0, 0x20)
    &&& w(hr0[1]) == permute128(w(c), w(d), 0, 0x20)
    &&& w(hr1[0]) == permute128(w(a), w(b), 0, 0x31)
    &&& w(hr1[1]) == permute128(w(c), w(d), 0, 0x31)
    &&& w(hr2[0]) == permute128(w(a), w(b), 1, 0x20)
    &&& w(hr2[1]) == permute128(w(c), w(d), 1, 0x20)
    &&& w(hr3[0]) == permute128(w(a), w(b), 1, 0x31)
    &&& w(hr3[1]) == permute128(w(c), w(d), 1, 0x31)
    // Self::new([ab, cd]) assembly (sse2.rs:1674-1679)
    &&& w(r.0) == w(hr0[0]) + w(hr0[1])
    &&& w(r.1) == w(hr1[0]) + w(hr1[1])
    &&& w(r.2) == w(hr2[0]) + w(hr2[1])
    &&& w(r.3) == w(hr3[0]) + w(hr3[1])
}

pub(crate) open spec fn avx2_permute_transpose<H: Copy, Q>(
    a: Q, b: Q, c: Q, d: Q,
    r: (Q, Q, Q, Q),
) -> bool {
    exists|ha: [H; 2], hb: [H; 2], hc: [H; 2], hd: [H; 2],
           hr0: [H; 2], hr1: [H; 2], hr2: [H; 2], hr3: [H; 2]|
        avx2_permute_transpose_with::<H, Q>(a, b, c, d, r, ha, hb, hc, hd, hr0, hr1, hr2, hr3)
}

pub(crate) proof fn lemma_avx2_permute_to_trace<H: Copy, Q>(
    a: Q, b: Q, c: Q, d: Q,
    r: (Q, Q, Q, Q),
)
    requires
        avx2_permute_transpose::<H, Q>(a, b, c, d, r),
    ensures
        w(a).len() == 16 && w(b).len() == 16 && w(c).len() == 16 && w(d).len() == 16,
        backend_transpose(w(a), w(b), w(c), w(d), (w(r.0), w(r.1), w(r.2), w(r.3))),
        (w(r.0), w(r.1), w(r.2), w(r.3)) == (
            row(w(a), w(b), w(c), w(d), 0),
            row(w(a), w(b), w(c), w(d), 1),
            row(w(a), w(b), w(c), w(d), 2),
            row(w(a), w(b), w(c), w(d), 3),
        ),
{
    let (ha, hb, hc, hd, hr0, hr1, hr2, hr3): (
        [H; 2], [H; 2], [H; 2], [H; 2], [H; 2], [H; 2], [H; 2], [H; 2]
    ) = choose|ha: [H; 2], hb: [H; 2], hc: [H; 2], hd: [H; 2],
               hr0: [H; 2], hr1: [H; 2], hr2: [H; 2], hr3: [H; 2]|
        avx2_permute_transpose_with::<H, Q>(a, b, c, d, r, ha, hb, hc, hd, hr0, hr1, hr2, hr3);
    assert(w(r.0) =~= avx2_row(w(a), w(b), w(c), w(d), 0, 0x20));
    assert(w(r.1) =~= avx2_row(w(a), w(b), w(c), w(d), 0, 0x31));
    assert(w(r.2) =~= avx2_row(w(a), w(b), w(c), w(d), 1, 0x20));
    assert(w(r.3) =~= avx2_row(w(a), w(b), w(c), w(d), 1, 0x31));
    lemma_avx2_rows_to_backend_transpose(w(a), w(b), w(c), w(d), (w(r.0), w(r.1), w(r.2), w(r.3)));
    transpose_rows(w(a), w(b), w(c), w(d), (w(r.0), w(r.1), w(r.2), w(r.3)));
}

pub(crate) closed spec fn avx2_primitive_ops<V, W, S, U, H, Q>() -> bool
where
    V: Copy + MultiLane<[u64; 2]> + Add<Output = V>,
    W: Copy + MultiLane<[V; 4]> + Add<Output = W> + Into<S>,
    U: Copy + MultiLane<[u32; 4]> + Into<vec128_storage>,
    H: Copy + Add<Output = H> + AddAssign + BitXor<Output = H> + RotateEachWord32,
    Q: Copy + MultiLane<[U; 4]> + Store<S> + Vec4Ext<U> + Vector<[u32; 16]>
        + Add<Output = Q> + AddAssign + BitXor<Output = Q> + RotateEachWord32,
{
    // (a) 256-bit u32x4x2_avx2 primitive laws + 128-bit U lanes/packing
    &&& avx2_half_ops::<H>()
    &&& U::obeys_lanes()
    &&& packing_ops::<U>()
    &&& forall|a: [u32; 4]| #[trigger] U::lanes(a) == a@
    // (b) 128-bit V (u64x2_sse2) + W = x4<V> counter laws (reused by Avx2Machine, x86_64/mod.rs:88)
    &&& V::obeys_lanes()
    &&& V::obeys_add_spec()
    &&& forall|a: [u64; 2]| #![trigger V::lanes(a)]
        V::lanes(a).len() == 4 && pair(V::lanes(a), 0) == a[0] && pair(V::lanes(a), 2) == a[1]
    &&& forall|a: V, b: V| #![trigger a.add_req(b)] #![trigger a.add_spec(b)]
        w(a).len() == 4 && w(b).len() == 4 ==>
            a.add_req(b) && w(a.add_spec(b)).len() == 4 &&
            pair(w(a.add_spec(b)), 0) == (pair(w(a), 0) + pair(w(b), 0)) as u64 &&
            pair(w(a.add_spec(b)), 2) == (pair(w(a), 2) + pair(w(b), 2)) as u64
    &&& W::obeys_lanes()
    &&& W::obeys_add_spec()
    &&& <W as IntoSpec<S>>::obeys_into_spec()
    &&& Q::preserves_words()
    &&& x4_u64_lanes_law::<V, W>()
    &&& forall|x: W| #![auto] w(x).len() == 16 ==> exists|lx: [V; 4]| #![auto]
        w(x) == W::lanes(lx) &&
        w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4
    &&& forall|a: W, b: W, la: [V; 4], lb: [V; 4]|
        #![trigger a.add_req(b), W::lanes(la), W::lanes(lb)]
        #![trigger a.add_spec(b), W::lanes(la), W::lanes(lb)]
        w(a) == W::lanes(la) && w(b) == W::lanes(lb) &&
        (forall|j: int| 0 <= j < 4 ==> w(#[trigger] la[j]).len() == 4 && w(#[trigger] lb[j]).len() == 4) &&
        (forall|j: int| #![auto] 0 <= j < 4 ==> la[j].add_req(lb[j])) ==>
            a.add_req(b) &&
            w(a.add_spec(b)) == W::lanes([
                la[0].add_spec(lb[0]), la[1].add_spec(lb[1]),
                la[2].add_spec(lb[2]), la[3].add_spec(lb[3]),
            ])
    &&& forall|a: W| w(a).len() == 16 ==> w(#[trigger] <W as IntoSpec<S>>::into_spec(a)) == w(a)
    // (c) Q = x2<H, G0> structural representation & half-register forwarding (soft.rs:21-109, sse2.rs:1605-1688)
    &&& Q::obeys_lanes()
    &&& Q::obeys_add_spec()
    &&& Q::obeys_add_assign_spec()
    &&& Q::obeys_bitxor_spec()
    &&& Q::obeys_rot_spec()
    &&& Q::obeys_transpose()
    &&& Q::obeys_scalar()
    &&& x4_lanes_concat_law::<U, Q>()
    &&& forall|x: Q| #![auto] w(x).len() == 16 ==> exists|hx: [H; 2]| #![auto]
        w(hx[0]).len() == 8 && w(hx[1]).len() == 8 && w(x) == w(hx[0]) + w(hx[1])
    &&& forall|a: Q, b: Q, ha: [H; 2], hb: [H; 2]|
        #![trigger a.add_req(b), w(ha[0]), w(hb[0])]
        #![trigger a.add_spec(b), w(ha[0]), w(hb[0])]
        w(ha[0]).len() == 8 && w(ha[1]).len() == 8 && w(a) == w(ha[0]) + w(ha[1]) &&
        w(hb[0]).len() == 8 && w(hb[1]).len() == 8 && w(b) == w(hb[0]) + w(hb[1]) &&
        ha[0].add_req(hb[0]) && ha[1].add_req(hb[1]) ==>
            a.add_req(b) && w(a.add_spec(b)) == w(ha[0].add_spec(hb[0])) + w(ha[1].add_spec(hb[1]))
    &&& forall|a: Q, b: Q, ha: [H; 2], hb: [H; 2]|
        #![trigger a.add_assign_req(b), w(ha[0]), w(hb[0])]
        #![trigger a.add_assign_spec(b), w(ha[0]), w(hb[0])]
        w(ha[0]).len() == 8 && w(ha[1]).len() == 8 && w(a) == w(ha[0]) + w(ha[1]) &&
        w(hb[0]).len() == 8 && w(hb[1]).len() == 8 && w(b) == w(hb[0]) + w(hb[1]) &&
        ha[0].add_assign_req(hb[0]) && ha[1].add_assign_req(hb[1]) ==>
            a.add_assign_req(b) && w(*a.add_assign_spec(b)) == w(*ha[0].add_assign_spec(hb[0])) + w(*ha[1].add_assign_spec(hb[1]))
    &&& forall|a: Q, b: Q, ha: [H; 2], hb: [H; 2]|
        #![trigger a.bitxor_req(b), w(ha[0]), w(hb[0])]
        #![trigger a.bitxor_spec(b), w(ha[0]), w(hb[0])]
        w(ha[0]).len() == 8 && w(ha[1]).len() == 8 && w(a) == w(ha[0]) + w(ha[1]) &&
        w(hb[0]).len() == 8 && w(hb[1]).len() == 8 && w(b) == w(hb[0]) + w(hb[1]) &&
        ha[0].bitxor_req(hb[0]) && ha[1].bitxor_req(hb[1]) ==>
            a.bitxor_req(b) && w(a.bitxor_spec(b)) == w(ha[0].bitxor_spec(hb[0])) + w(ha[1].bitxor_spec(hb[1]))
    &&& forall|a: Q, ha: [H; 2]|
        #![trigger a.rot_req(), w(ha[0])]
        w(ha[0]).len() == 8 && w(ha[1]).len() == 8 && w(a) == w(ha[0]) + w(ha[1]) &&
        ha[0].rot_req() && ha[1].rot_req() ==>
            a.rot_req()
    &&& forall|a: Q, k: u32, ha: [H; 2]|
        #![trigger a.rot_spec(k), w(ha[0])]
        w(ha[0]).len() == 8 && w(ha[1]).len() == 8 && w(a) == w(ha[0]) + w(ha[1]) &&
        (k == 16 || k == 20 || k == 24 || k == 25) &&
        ha[0].rot_req() && ha[1].rot_req() ==>
            w(a.rot_spec(k)) == w(ha[0].rot_spec(k)) + w(ha[1].rot_spec(k))
    &&& forall|a: Q, b: Q, c: Q, d: Q, r: (Q, Q, Q, Q)|
        #[trigger] Q::transpose_trace(a, b, c, d, r)
        ==> avx2_permute_transpose::<H, Q>(a, b, c, d, r)
    &&& forall|a: Q| w(a).len() == 16 ==> (#[trigger] a.scalars())@ == w(a)
}

pub(crate) proof fn lemma_avx2_backend_instantiation<V, W, S, U, H, Q>()
where
    V: Copy + MultiLane<[u64; 2]> + Add<Output = V>,
    W: Copy + MultiLane<[V; 4]> + Add<Output = W> + Into<S>,
    U: Copy + MultiLane<[u32; 4]> + Into<vec128_storage>,
    H: Copy + Add<Output = H> + AddAssign + BitXor<Output = H> + RotateEachWord32,
    Q: Copy + MultiLane<[U; 4]> + Store<S> + Vec4Ext<U> + Vector<[u32; 16]>
        + Add<Output = Q> + AddAssign + BitXor<Output = Q> + RotateEachWord32,
    requires
        avx2_primitive_ops::<V, W, S, U, H, Q>(),
    ensures
        ops::<Q>(16),
        refill_ops::<U, Q>(),
        counter_ops::<V, W, S, Q>(),
{
    reveal(ops::ops);
    // 1. Lift ops::<Q>(16) from 256-bit H
    assert forall|a: Q| w(a).len() == 16 implies #[trigger] a.rot_req() by {
        let ha: [H; 2] = choose|hx: [H; 2]| w(hx[0]).len() == 8 && w(hx[1]).len() == 8 && w(a) == w(hx[0]) + w(hx[1]);
        assert(w(ha[0]).len() == 8);
        assert(a.rot_spec(16) == a.rot_spec(16));
    };
    assert forall|a: Q, k: u32|
        w(a).len() == 16 && (k == 16 || k == 20 || k == 24 || k == 25)
        implies w(#[trigger] a.rot_spec(k)) == rotate(w(a), k) by
    {
        let ha: [H; 2] = choose|hx: [H; 2]| w(hx[0]).len() == 8 && w(hx[1]).len() == 8 && w(a) == w(hx[0]) + w(hx[1]);
        assert(w(ha[0]).len() == 8);
        assert(w(a.rot_spec(k)) == w(ha[0].rot_spec(k)) + w(ha[1].rot_spec(k)));
        assert(w(a.rot_spec(k)) =~= rotate(w(a), k));
    };
    assert forall|a: Q, b: Q|
        w(a).len() == 16 && w(b).len() == 16
        implies #[trigger] a.add_assign_req(b) && w(*#[trigger] a.add_assign_spec(b)) == plus(w(a), w(b)) by
    {
        let ha: [H; 2] = choose|hx: [H; 2]| w(hx[0]).len() == 8 && w(hx[1]).len() == 8 && w(a) == w(hx[0]) + w(hx[1]);
        let hb: [H; 2] = choose|hx: [H; 2]| w(hx[0]).len() == 8 && w(hx[1]).len() == 8 && w(b) == w(hx[0]) + w(hx[1]);
        assert(w(ha[0]).len() == 8 && w(hb[0]).len() == 8);
        assert(a.add_assign_req(b) && w(*a.add_assign_spec(b)) == w(*ha[0].add_assign_spec(hb[0])) + w(*ha[1].add_assign_spec(hb[1])));
        assert(w(*a.add_assign_spec(b)) =~= plus(w(a), w(b)));
    };
    assert forall|a: Q, b: Q|
        w(a).len() == 16 && w(b).len() == 16
        implies #[trigger] a.bitxor_req(b) && w(#[trigger] a.bitxor_spec(b)) == xor(w(a), w(b)) by
    {
        let ha: [H; 2] = choose|hx: [H; 2]| w(hx[0]).len() == 8 && w(hx[1]).len() == 8 && w(a) == w(hx[0]) + w(hx[1]);
        let hb: [H; 2] = choose|hx: [H; 2]| w(hx[0]).len() == 8 && w(hx[1]).len() == 8 && w(b) == w(hx[0]) + w(hx[1]);
        assert(w(ha[0]).len() == 8 && w(hb[0]).len() == 8);
        assert(a.bitxor_req(b) && w(a.bitxor_spec(b)) == w(ha[0].bitxor_spec(hb[0])) + w(ha[1].bitxor_spec(hb[1])));
        assert(w(a.bitxor_spec(b)) =~= xor(w(a), w(b)));
    };
    // 2. Lift refill_ops::<U, Q>() (Add + AVX2 permute transpose)
    assert forall|a: Q, b: Q|
        w(a).len() == 16 && w(b).len() == 16
        implies #[trigger] a.add_req(b) && w(#[trigger] a.add_spec(b)) == plus(w(a), w(b)) by
    {
        let ha: [H; 2] = choose|hx: [H; 2]| w(hx[0]).len() == 8 && w(hx[1]).len() == 8 && w(a) == w(hx[0]) + w(hx[1]);
        let hb: [H; 2] = choose|hx: [H; 2]| w(hx[0]).len() == 8 && w(hx[1]).len() == 8 && w(b) == w(hx[0]) + w(hx[1]);
        assert(w(ha[0]).len() == 8 && w(hb[0]).len() == 8);
        assert(a.add_req(b) && w(a.add_spec(b)) == w(ha[0].add_spec(hb[0])) + w(ha[1].add_spec(hb[1])));
        assert(w(a.add_spec(b)) =~= plus(w(a), w(b)));
    };
    assert forall|a: Q, b: Q, c: Q, d: Q, r: (Q, Q, Q, Q)|
        w(a).len() == 16 && w(b).len() == 16 && w(c).len() == 16 && w(d).len() == 16
        && #[trigger] Q::transpose_trace(a, b, c, d, r)
        implies backend_transpose(w(a), w(b), w(c), w(d), (w(r.0), w(r.1), w(r.2), w(r.3))) by
    {
        lemma_avx2_permute_to_trace::<H, Q>(a, b, c, d, r);
    };
    // 3. Lift counter_ops::<V, W, S, Q>() (W = x4<V> reused from SSE2)
    assert forall|a: W, b: W|
        w(a).len() == 16 && w(b).len() == 16
        implies #[trigger] a.add_req(b) && w(#[trigger] a.add_spec(b)).len() == 16 &&
            words(w(a.add_spec(b))) == Seq::new(8, |i: int| (words(w(a))[i] + words(w(b))[i]) as u64) by
    {
        let la: [V; 4] = choose|lx: [V; 4]|
            w(a) == W::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        let lb: [V; 4] = choose|lx: [V; 4]|
            w(b) == W::lanes(lx) &&
            w(lx[0]).len() == 4 && w(lx[1]).len() == 4 && w(lx[2]).len() == 4 && w(lx[3]).len() == 4;
        assert(W::lanes(la) == w(a) && W::lanes(lb) == w(b));
        let lr = [
            la[0].add_spec(lb[0]), la[1].add_spec(lb[1]),
            la[2].add_spec(lb[2]), la[3].add_spec(lb[3]),
        ];
        assert(a.add_req(b) && w(a.add_spec(b)) == W::lanes(lr));
        assert(words(w(a.add_spec(b))) =~= Seq::new(8, |i: int| (words(w(a))[i] + words(w(b))[i]) as u64)) by {
            assert forall|i: int| 0 <= i < 8 implies
                #[trigger] words(w(a.add_spec(b)))[i] == (words(w(a))[i] + words(w(b))[i]) as u64 by
            {
                let j = i / 2;
                assert(j == 0 || j == 1 || j == 2 || j == 3);
                lemma_vec4_matches_w(la[j]);
                lemma_vec4_matches_w(lb[j]);
                lemma_vec4_matches_w(lr[j]);
                assert(i % 2 == 0 || i % 2 == 1);
            };
        };
    };
}

// =========================================================================
// 4. CPU dispatch! macro decision-tree & ISA admissibility proofs
//    Mirrors ppv-lite86 0.2.21 x86_64/mod.rs:251-319 (std & no_std branches).
// =========================================================================

pub struct CpuFeatures {
    pub sse2: bool,
    pub ssse3: bool,
    pub sse41: bool,
    pub avx: bool,
    pub avx2: bool,
}

#[derive(PartialEq, Eq)]
pub enum DispatchBranch {
    Avx2,
    Avx,
    Sse41,
    Ssse3,
    Sse2,
    Unreachable,
}

#[derive(PartialEq, Eq)]
pub enum BackendFamily {
    Avx2,
    X4,
}

// x86_64 ISA feature hierarchy (Intel SDM / Rust std_detect).
pub open spec fn x86_64_isa_valid(f: CpuFeatures) -> bool {
    &&& (f.avx2 ==> f.avx)
    &&& (f.avx ==> f.sse41)
    &&& (f.sse41 ==> f.ssse3)
    &&& (f.ssse3 ==> f.sse2)
}

// Exact mirror of ppv-lite86 0.2.21 x86_64/mod.rs:286-298 (cfg(feature = "std")).
pub open spec fn select_x86_dispatch_std(f: CpuFeatures) -> DispatchBranch {
    if f.avx2 { DispatchBranch::Avx2 }
    else if f.avx { DispatchBranch::Avx }
    else if f.sse41 { DispatchBranch::Sse41 }
    else if f.ssse3 { DispatchBranch::Ssse3 }
    else if f.sse2 { DispatchBranch::Sse2 }
    else { DispatchBranch::Unreachable }
}

// Exact mirror of ppv-lite86 0.2.21 x86_64/mod.rs:306-316 (cfg(not(feature = "std"))).
pub open spec fn select_x86_dispatch_nostd(f: CpuFeatures) -> DispatchBranch {
    if f.avx2 { DispatchBranch::Avx2 }
    else if f.avx { DispatchBranch::Avx }
    else if f.sse41 { DispatchBranch::Sse41 }
    else if f.ssse3 { DispatchBranch::Ssse3 }
    else { DispatchBranch::Sse2 }
}

// Exact #[target_feature] + SseMachine/Avx2Machine type-level requirements (x86_64/mod.rs:258-284).
pub open spec fn branch_admissible(b: DispatchBranch, f: CpuFeatures) -> bool {
    match b {
        DispatchBranch::Avx2 => f.avx2 && f.avx && f.sse41 && f.ssse3 && f.sse2,
        DispatchBranch::Avx => f.avx && f.sse41 && f.ssse3 && f.sse2,
        DispatchBranch::Sse41 => f.sse41 && f.ssse3 && f.sse2,
        DispatchBranch::Ssse3 => f.ssse3 && f.sse2,
        DispatchBranch::Sse2 => f.sse2,
        DispatchBranch::Unreachable => false,
    }
}

pub open spec fn branch_backend_family(b: DispatchBranch) -> BackendFamily {
    match b {
        DispatchBranch::Avx2 => BackendFamily::Avx2,
        _ => BackendFamily::X4,
    }
}

pub(crate) proof fn lemma_dispatch_macro_sound(f: CpuFeatures)
    requires
        x86_64_isa_valid(f),
        f.sse2,
    ensures
        select_x86_dispatch_std(f) != DispatchBranch::Unreachable,
        select_x86_dispatch_std(f) == select_x86_dispatch_nostd(f),
        branch_admissible(select_x86_dispatch_std(f), f),
        branch_admissible(select_x86_dispatch_nostd(f), f),
        branch_backend_family(select_x86_dispatch_std(f)) == BackendFamily::Avx2
            || branch_backend_family(select_x86_dispatch_std(f)) == BackendFamily::X4,
{
}

}

verus! {

// =========================================================================
// 5. Wide and light128 dispatch priority, admissibility & family agreement
// =========================================================================

pub open spec fn select_light128_std(f: CpuFeatures) -> DispatchBranch {
    if f.avx { DispatchBranch::Avx }
    else if f.sse2 { DispatchBranch::Sse2 }
    else { DispatchBranch::Unreachable }
}

pub open spec fn select_light128_nostd(f: CpuFeatures) -> DispatchBranch {
    if f.avx2 { DispatchBranch::Avx2 }
    else if f.avx { DispatchBranch::Avx }
    else if f.sse41 { DispatchBranch::Sse41 }
    else if f.ssse3 { DispatchBranch::Ssse3 }
    else { DispatchBranch::Sse2 }
}

// Exact priority laws hold even for feature combinations outside the ISA hierarchy.

pub(crate) proof fn lemma_wide_std_exact_priority(f: CpuFeatures)
    ensures
        (select_x86_dispatch_std(f) == DispatchBranch::Avx2)
            <==> f.avx2,
        (select_x86_dispatch_std(f) == DispatchBranch::Avx)
            <==> (!f.avx2 && f.avx),
        (select_x86_dispatch_std(f) == DispatchBranch::Sse41)
            <==> (!f.avx2 && !f.avx && f.sse41),
        (select_x86_dispatch_std(f) == DispatchBranch::Ssse3)
            <==> (!f.avx2 && !f.avx && !f.sse41 && f.ssse3),
        (select_x86_dispatch_std(f) == DispatchBranch::Sse2)
            <==> (!f.avx2 && !f.avx && !f.sse41 && !f.ssse3 && f.sse2),
        (select_x86_dispatch_std(f) == DispatchBranch::Unreachable)
            <==> (!f.avx2 && !f.avx && !f.sse41 && !f.ssse3 && !f.sse2),
{
}

pub(crate) proof fn lemma_wide_nostd_exact_priority(f: CpuFeatures)
    ensures
        (select_x86_dispatch_nostd(f) == DispatchBranch::Avx2)
            <==> f.avx2,
        (select_x86_dispatch_nostd(f) == DispatchBranch::Avx)
            <==> (!f.avx2 && f.avx),
        (select_x86_dispatch_nostd(f) == DispatchBranch::Sse41)
            <==> (!f.avx2 && !f.avx && f.sse41),
        (select_x86_dispatch_nostd(f) == DispatchBranch::Ssse3)
            <==> (!f.avx2 && !f.avx && !f.sse41 && f.ssse3),
        (select_x86_dispatch_nostd(f) == DispatchBranch::Sse2)
            <==> (!f.avx2 && !f.avx && !f.sse41 && !f.ssse3),
        (select_x86_dispatch_nostd(f) == DispatchBranch::Unreachable)
            <==> false,
{
}

pub(crate) proof fn lemma_light128_std_exact_priority(f: CpuFeatures)
    ensures
        (select_light128_std(f) == DispatchBranch::Avx2)
            <==> false,
        (select_light128_std(f) == DispatchBranch::Avx)
            <==> f.avx,
        (select_light128_std(f) == DispatchBranch::Sse41)
            <==> false,
        (select_light128_std(f) == DispatchBranch::Ssse3)
            <==> false,
        (select_light128_std(f) == DispatchBranch::Sse2)
            <==> (!f.avx && f.sse2),
        (select_light128_std(f) == DispatchBranch::Unreachable)
            <==> (!f.avx && !f.sse2),
{
}

pub(crate) proof fn lemma_light128_nostd_exact_priority(f: CpuFeatures)
    ensures
        (select_light128_nostd(f) == DispatchBranch::Avx2)
            <==> f.avx2,
        (select_light128_nostd(f) == DispatchBranch::Avx)
            <==> (!f.avx2 && f.avx),
        (select_light128_nostd(f) == DispatchBranch::Sse41)
            <==> (!f.avx2 && !f.avx && f.sse41),
        (select_light128_nostd(f) == DispatchBranch::Ssse3)
            <==> (!f.avx2 && !f.avx && !f.sse41 && f.ssse3),
        (select_light128_nostd(f) == DispatchBranch::Sse2)
            <==> (!f.avx2 && !f.avx && !f.sse41 && !f.ssse3),
        (select_light128_nostd(f) == DispatchBranch::Unreachable)
            <==> false,
{
}

// The ISA hierarchy alone permits all features to be false.
// The no_std fallback selects SSE2 without testing its feature flag.

pub(crate) proof fn lemma_dispatch_all_features_false(f: CpuFeatures)
    requires
        !f.avx2,
        !f.avx,
        !f.sse41,
        !f.ssse3,
        !f.sse2,
    ensures
        x86_64_isa_valid(f),
        select_x86_dispatch_std(f) == DispatchBranch::Unreachable,
        select_x86_dispatch_nostd(f) == DispatchBranch::Sse2,
        select_light128_std(f) == DispatchBranch::Unreachable,
        select_light128_nostd(f) == DispatchBranch::Sse2,
        !branch_admissible(select_x86_dispatch_std(f), f),
        !branch_admissible(select_x86_dispatch_nostd(f), f),
        !branch_admissible(select_light128_std(f), f),
        !branch_admissible(select_light128_nostd(f), f),
{
    lemma_wide_std_exact_priority(f);
    lemma_wide_nostd_exact_priority(f);
    lemma_light128_std_exact_priority(f);
    lemma_light128_nostd_exact_priority(f);
}

// Under the ISA hierarchy, SSE2 is necessary and sufficient for
// admissibility of every selector, including the no_std fallback.

pub(crate) proof fn lemma_dispatch_exact_admissibility(f: CpuFeatures)
    requires
        x86_64_isa_valid(f),
    ensures
        branch_admissible(select_x86_dispatch_std(f), f) <==> f.sse2,
        branch_admissible(select_x86_dispatch_nostd(f), f) <==> f.sse2,
        branch_admissible(select_light128_std(f), f) <==> f.sse2,
        branch_admissible(select_light128_nostd(f), f) <==> f.sse2,
        (select_x86_dispatch_std(f) != DispatchBranch::Unreachable)
            <==> f.sse2,
        (select_light128_std(f) != DispatchBranch::Unreachable)
            <==> f.sse2,
        select_x86_dispatch_nostd(f) != DispatchBranch::Unreachable,
        select_light128_nostd(f) != DispatchBranch::Unreachable,
{
    if f.sse2 {
        lemma_dispatch_macro_sound(f);
        assert(select_light128_nostd(f) == select_x86_dispatch_nostd(f));
        if f.avx {
            assert(select_light128_std(f) == DispatchBranch::Avx);
            assert(f.sse41 && f.ssse3);
        } else {
            assert(select_light128_std(f) == DispatchBranch::Sse2);
        }
    } else {
        assert(!f.ssse3 && !f.sse41 && !f.avx && !f.avx2);
        lemma_dispatch_all_features_false(f);
    }
}

pub(crate) proof fn lemma_light128_dispatch_sound(f: CpuFeatures)
    requires
        x86_64_isa_valid(f),
        f.sse2,
    ensures
        select_light128_std(f) != DispatchBranch::Unreachable,
        select_light128_nostd(f) != DispatchBranch::Unreachable,
        branch_admissible(select_light128_std(f), f),
        branch_admissible(select_light128_nostd(f), f),
        select_light128_std(f) == DispatchBranch::Avx
            || select_light128_std(f) == DispatchBranch::Sse2,
        select_light128_nostd(f) == select_x86_dispatch_nostd(f),
        select_light128_nostd(f) == select_x86_dispatch_std(f),
{
    lemma_dispatch_macro_sound(f);
    lemma_dispatch_exact_admissibility(f);
}

// Exact branch agreement distinguishes the std light128 reduced
// decision tree from the full wide and no_std decision trees.

pub(crate) proof fn lemma_dispatch_exact_branch_agreement(f: CpuFeatures)
    ensures
        select_x86_dispatch_nostd(f) == select_light128_nostd(f),
        (select_x86_dispatch_std(f) == select_x86_dispatch_nostd(f))
            <==> (f.avx2 || f.avx || f.sse41 || f.ssse3 || f.sse2),
        (select_x86_dispatch_std(f) == select_light128_std(f))
            <==> (!f.avx2 && (f.avx || (!f.sse41 && !f.ssse3))),
        (select_light128_std(f) == select_light128_nostd(f))
            <==> (!f.avx2 && (f.avx || (!f.sse41 && !f.ssse3 && f.sse2))),
{
    lemma_wide_std_exact_priority(f);
    lemma_wide_nostd_exact_priority(f);
    lemma_light128_std_exact_priority(f);
    lemma_light128_nostd_exact_priority(f);
}

// Family classification is total because branch_backend_family maps
// Unreachable to X4. Admissibility is established separately above.

pub(crate) proof fn lemma_dispatch_exact_backend_family(f: CpuFeatures)
    ensures
        (branch_backend_family(select_x86_dispatch_std(f)) == BackendFamily::Avx2)
            <==> f.avx2,
        (branch_backend_family(select_x86_dispatch_std(f)) == BackendFamily::X4)
            <==> !f.avx2,
        (branch_backend_family(select_x86_dispatch_nostd(f)) == BackendFamily::Avx2)
            <==> f.avx2,
        (branch_backend_family(select_x86_dispatch_nostd(f)) == BackendFamily::X4)
            <==> !f.avx2,
        branch_backend_family(select_light128_std(f)) == BackendFamily::X4,
        branch_backend_family(select_light128_std(f)) != BackendFamily::Avx2,
        (branch_backend_family(select_light128_nostd(f)) == BackendFamily::Avx2)
            <==> f.avx2,
        (branch_backend_family(select_light128_nostd(f)) == BackendFamily::X4)
            <==> !f.avx2,
{
    lemma_wide_std_exact_priority(f);
    lemma_wide_nostd_exact_priority(f);
    lemma_light128_std_exact_priority(f);
    lemma_light128_nostd_exact_priority(f);
}

pub(crate) proof fn lemma_dispatch_backend_family_agreement(f: CpuFeatures)
    ensures
        branch_backend_family(select_x86_dispatch_std(f))
            == branch_backend_family(select_x86_dispatch_nostd(f)),
        branch_backend_family(select_x86_dispatch_nostd(f))
            == branch_backend_family(select_light128_nostd(f)),
        branch_backend_family(select_x86_dispatch_std(f))
            == branch_backend_family(select_light128_nostd(f)),
        (branch_backend_family(select_x86_dispatch_std(f))
            == branch_backend_family(select_light128_std(f)))
            <==> !f.avx2,
        (branch_backend_family(select_x86_dispatch_nostd(f))
            == branch_backend_family(select_light128_std(f)))
            <==> !f.avx2,
        (branch_backend_family(select_light128_std(f))
            == branch_backend_family(select_light128_nostd(f)))
            <==> !f.avx2,
{
    lemma_dispatch_exact_backend_family(f);
}

// Combined soundness and family agreement for admissible x86_64 targets.

pub(crate) proof fn lemma_wide_light128_dispatch_sound(f: CpuFeatures)
    requires
        x86_64_isa_valid(f),
        f.sse2,
    ensures
        select_x86_dispatch_std(f) != DispatchBranch::Unreachable,
        select_x86_dispatch_nostd(f) != DispatchBranch::Unreachable,
        select_light128_std(f) != DispatchBranch::Unreachable,
        select_light128_nostd(f) != DispatchBranch::Unreachable,
        branch_admissible(select_x86_dispatch_std(f), f),
        branch_admissible(select_x86_dispatch_nostd(f), f),
        branch_admissible(select_light128_std(f), f),
        branch_admissible(select_light128_nostd(f), f),
        select_x86_dispatch_std(f) == select_x86_dispatch_nostd(f),
        select_x86_dispatch_nostd(f) == select_light128_nostd(f),
        branch_backend_family(select_x86_dispatch_std(f))
            == branch_backend_family(select_x86_dispatch_nostd(f)),
        branch_backend_family(select_x86_dispatch_std(f))
            == branch_backend_family(select_light128_nostd(f)),
        branch_backend_family(select_light128_std(f)) == BackendFamily::X4,
        (branch_backend_family(select_x86_dispatch_std(f))
            == branch_backend_family(select_light128_std(f)))
            <==> !f.avx2,
        (branch_backend_family(select_light128_std(f))
            == branch_backend_family(select_light128_nostd(f)))
            <==> !f.avx2,
        f.avx2 ==> (
            select_x86_dispatch_std(f) == DispatchBranch::Avx2
            && select_light128_std(f) == DispatchBranch::Avx
            && branch_backend_family(select_x86_dispatch_std(f)) == BackendFamily::Avx2
            && branch_backend_family(select_light128_nostd(f)) == BackendFamily::Avx2
        ),
        !f.avx2 ==> (
            branch_backend_family(select_x86_dispatch_std(f)) == BackendFamily::X4
            && branch_backend_family(select_x86_dispatch_nostd(f)) == BackendFamily::X4
            && branch_backend_family(select_light128_std(f)) == BackendFamily::X4
            && branch_backend_family(select_light128_nostd(f)) == BackendFamily::X4
        ),
{
    lemma_dispatch_macro_sound(f);
    lemma_light128_dispatch_sound(f);
    lemma_dispatch_exact_admissibility(f);
    lemma_dispatch_exact_branch_agreement(f);
    lemma_dispatch_exact_backend_family(f);
    lemma_dispatch_backend_family_agreement(f);
}

}
