//! Conditional checks only. No implementation is given any law.
//! ppv-lite86 0.2.21 x86_64/mod.rs:35-103; sse2.rs:14-38,128,171-226,
//! 457-460,794-796,1475-1561; soft.rs:21-109,240-315. On dispatched
//! hardware these use constant shifts and in-range fixed indices, no panic.
//! Only += modifies its receiver. Retain vstd trait unwind semantics.
use crate::external::spec_lanes4 as w;
use crate::external::{LanesSpec, StoreSpec};
use crate::guts::{pair, spec_chacha_block, spec_refill4, State};
use core::ops::{AddAssign, BitXor};
use ppv_lite86::RotateEachWord32;
use ppv_lite86::{MultiLane, Store};
use vstd::prelude::*;
use vstd::std_specs::convert::IntoSpec;
use vstd::std_specs::ops::AddSpec;
use vstd::std_specs::ops::{AddAssignSpec, BitXorSpec};
verus! {
pub(crate) open spec fn plus(a:Seq<u32>,b:Seq<u32>)->Seq<u32> {
    Seq::new(a.len(),|i:int| ((a[i]+b[i])%0x1_0000_0000) as u32)
}
pub(crate) open spec fn xor(a:Seq<u32>,b:Seq<u32>)->Seq<u32> {
    Seq::new(a.len(),|i:int| a[i]^b[i])
}
// types.rs:31-40. By-value methods, no mutable argument. As in vstd ops,
// this extension supplies no opt-in, validity or arithmetic law for any V.
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(RotSpec via RotSpecImpl)]
pub trait ExRotate {
    type ExternalTraitSpecificationFor: RotateEachWord32;
    spec fn rot_req(self) -> bool where Self: Sized;
    spec fn rot_spec(self,k:u32) -> Self where Self: Sized;
    spec fn obeys_rot_spec() -> bool;
    fn rotate_each_word_right16(self) -> (r:Self) where Self:Sized
        requires self.rot_req(), ensures Self::obeys_rot_spec() ==> r==self.rot_spec(16);
    fn rotate_each_word_right20(self) -> (r:Self) where Self:Sized
        requires self.rot_req(), ensures Self::obeys_rot_spec() ==> r==self.rot_spec(20);
    fn rotate_each_word_right24(self) -> (r:Self) where Self:Sized
        requires self.rot_req(), ensures Self::obeys_rot_spec() ==> r==self.rot_spec(24);
    fn rotate_each_word_right25(self) -> (r:Self) where Self:Sized
        requires self.rot_req(), ensures Self::obeys_rot_spec() ==> r==self.rot_spec(25);
}
pub(crate) open spec fn rotate(a:Seq<u32>,k:u32)->Seq<u32> {
    Seq::new(a.len(),|i:int| (a[i]<<(32-k) as u32)|(a[i]>>k))
}
proof fn lemma_rotate_word16(x: u32)
    ensures (x << 16) | (x >> 16) == x.rotate_right(16)
{
    assert((x << 16) | (x >> 16) == x.rotate_right(16)) by (bit_vector);
}
proof fn lemma_rotate_word20(x: u32)
    ensures (x << 12) | (x >> 20) == x.rotate_right(20)
{
    assert((x << 12) | (x >> 20) == x.rotate_right(20)) by (bit_vector);
}
proof fn lemma_rotate_word24(x: u32)
    ensures (x << 8) | (x >> 24) == x.rotate_right(24)
{
    assert((x << 8) | (x >> 24) == x.rotate_right(24)) by (bit_vector);
}
proof fn lemma_rotate_word25(x: u32)
    ensures (x << 7) | (x >> 25) == x.rotate_right(25)
{
    assert((x << 7) | (x >> 25) == x.rotate_right(25)) by (bit_vector);
}
pub(crate) open spec fn width<V>(s:State<V>,n:nat)->bool {
    w(s.a).len()==n && w(s.b).len()==n && w(s.c).len()==n && w(s.d).len()==n
}
// Caller obligations, not consequences of ArithOps, BitOps32, or Machine.
#[verifier::opaque]
pub(crate) open spec fn ops<V:Copy+AddAssign+BitXor<Output=V>+RotateEachWord32>(n:nat)->bool {
    &&& n==4 || n==16
    &&& V::obeys_add_assign_spec() && V::obeys_bitxor_spec() && V::obeys_rot_spec()
    &&& forall|a:V| w(a).len()==n ==> #[trigger] a.rot_req()
    &&& forall|a:V,k:u32| w(a).len()==n && (k==16 || k==20 || k==24 || k==25) ==> w(#[trigger] a.rot_spec(k))==rotate(w(a),k)
    &&& forall|a:V,b:V| #![trigger a.add_assign_req(b)] #![trigger a.add_assign_spec(b)]
        w(a).len()==n && w(b).len()==n ==> a.add_assign_req(b) && w(*a.add_assign_spec(b))==plus(w(a),w(b))
    &&& forall|a:V,b:V| #![trigger a.bitxor_req(b)] #![trigger a.bitxor_spec(b)]
        w(a).len()==n && w(b).len()==n ==> a.bitxor_req(b) && w(a.bitxor_spec(b))==xor(w(a),w(b))
}
pub(crate) open spec fn at<V>(s:State<V>,i:int)->(u32,u32,u32,u32) {
    (w(s.a)[i],w(s.b)[i],w(s.c)[i],w(s.d)[i])
}
// Pure model of the little-endian d0123 arithmetic. No SIMD binding.
pub(crate) open spec fn counters(d: Seq<u32>) -> Seq<u64> {
    let a = Seq::new(8, |i: int| pair(d, 2 * (i % 2)));
    let b = seq![0u64, 0, 1, 0, 2, 0, 3, 0];
    Seq::new(8, |i: int| (a[i] + b[i]) as u64)
}

pub(crate) proof fn counters_refine_refill(
    d: Seq<u32>, seed: [u8; 32], rounds: nat, i: int,
)
    requires d.len() == 4, 0 <= i < 64,
    ensures
        counters(d)[2 * (i / 16)] == (pair(d, 0) + i / 16) as u64,
        counters(d)[2 * (i / 16) + 1] == pair(d, 2),
        spec_refill4(seed, pair(d, 0), pair(d, 2), rounds)[i]
            == spec_chacha_block(seed, counters(d)[2 * (i / 16)],
                counters(d)[2 * (i / 16) + 1], rounds)[i % 16],
{
    let j = i / 16;
    assert(j == 0 || j == 1 || j == 2 || j == 3);
}

pub(crate) open spec fn words(x: Seq<u32>) -> Seq<u64> {
    Seq::new(x.len()/2, |i:int| pair(x, 2*i))
}
pub(crate) open spec fn counter_ops<V,W,S,O>() -> bool
where
    V: Copy + MultiLane<[u64;2]>,
    W: Copy + MultiLane<[V;4]> + core::ops::Add<Output=W> + Into<S>,
    O: Store<S>,
{
    &&& V::obeys_lanes()
    &&& W::obeys_lanes()
    &&& W::obeys_add_spec()
    &&& <W as IntoSpec<S>>::obeys_into_spec()
    &&& O::preserves_words()
    &&& forall|a:[u64;2]| #![trigger V::lanes(a)] V::lanes(a).len()==4 && pair(V::lanes(a),0)==a[0] && pair(V::lanes(a),2)==a[1]
    &&& forall|a:[V;4]| #![trigger W::lanes(a)] W::lanes(a).len()==16 && words(W::lanes(a)) ==
        Seq::new(8, |i:int| pair(crate::external::spec_vec4(a[i/2]), 2*(i%2)))
    &&& forall|a:W,b:W| #![trigger a.add_req(b)] #![trigger a.add_spec(b)]
        w(a).len()==16 && w(b).len()==16 ==>
            a.add_req(b) && w(a.add_spec(b)).len()==16 &&
            words(w(a.add_spec(b))) == Seq::new(8, |i:int| (words(w(a))[i]+words(w(b))[i]) as u64)
    &&& forall|a:W| w(a).len()==16 ==> w(#[trigger] <W as IntoSpec<S>>::into_spec(a))==w(a)
}

// ppv-lite86 0.2.21 types.rs:77-84. Laws remain opt-in for both traits.
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(TransposeSpec via TransposeSpecImpl)]
pub trait ExVec4Ext<U> {
    type ExternalTraitSpecificationFor: ppv_lite86::Vec4Ext<U>;
    spec fn obeys_transpose() -> bool;
    spec fn transpose_trace(
        a: Self, b: Self, c: Self, d: Self,
        r: (Self, Self, Self, Self),
    ) -> bool where Self: Sized;
    fn transpose4(a:Self,b:Self,c:Self,d:Self) -> (r:(Self,Self,Self,Self))
        where Self:Sized
        ensures Self::obeys_transpose() ==> Self::transpose_trace(a, b, c, d, r);
}
pub open spec fn row(a:Seq<u32>,b:Seq<u32>,c:Seq<u32>,d:Seq<u32>,j:int)->Seq<u32>{
    Seq::new(16,|i:int| {
        let k=4*j+i%4;
        if i<4 {a[k]} else if i<8 {b[k]} else if i<12 {c[k]} else {d[k]}
    })
}
// stdarch x86/avx.rs _mm256_permute2f128_si256, in u32 units.
// Each nibble selects a 128-bit lane of x || y, with bit 3 forcing zero.
// reg selects one of the two 256-bit registers in each input.
pub(crate) open spec fn permute128(x: Seq<u32>, y: Seq<u32>, reg: int, imm: u8) -> Seq<u32>
    recommends x.len() == 16, y.len() == 16, 0 <= reg < 2,
{
    Seq::new(8, |i: int| {
        let part = if i < 4 { (imm as int) % 16 } else { (imm as int) / 16 };
        let k = 8 * reg + 4 * (part % 2) + i % 4;
        if part >= 8 { 0u32 } else if part % 4 < 2 { x[k] } else { y[k] }
    })
}

// ppv-lite86 0.2.21 x86_64/sse2.rs transpose4. This models register
// contents only. It grants no law to the external trait implementation.
pub(crate) open spec fn avx2_row(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, d: Seq<u32>,
    reg: int, imm: u8) -> Seq<u32>
{
    permute128(a, b, reg, imm) + permute128(c, d, reg, imm)
}

proof fn lemma_avx2_transpose4(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, d: Seq<u32>)
    requires a.len() == 16, b.len() == 16, c.len() == 16, d.len() == 16,
    ensures
        avx2_row(a, b, c, d, 0, 0x20) == row(a, b, c, d, 0),
        avx2_row(a, b, c, d, 0, 0x31) == row(a, b, c, d, 1),
        avx2_row(a, b, c, d, 1, 0x20) == row(a, b, c, d, 2),
        avx2_row(a, b, c, d, 1, 0x31) == row(a, b, c, d, 3),
{
    assert forall |j: int| 0 <= j < 4 implies
        avx2_row(a, b, c, d, j / 2, if j % 2 == 0 { 0x20 } else { 0x31 })
            =~= #[trigger] row(a, b, c, d, j) by {
        let imm: u8 = if j % 2 == 0 { 0x20 } else { 0x31 };
        let r = avx2_row(a, b, c, d, j / 2, imm);
        assert forall |i: int| 0 <= i < 16 implies #[trigger] r[i] == row(a, b, c, d, j)[i] by {
            if i >= 8 { assert((i - 8) % 4 == i % 4); }
        }
    }
}

// soft.rs:347 (also SSE2, SSSE3, SSE4.1 and AVX) constructs each x4
// from the same 128-bit lane of the four inputs.
pub(crate) open spec fn x4_row(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, d: Seq<u32>, j: int) -> Seq<u32> {
    let lo = 4 * j;
    let hi = lo + 4;
    a.subrange(lo, hi) + b.subrange(lo, hi) + c.subrange(lo, hi) + d.subrange(lo, hi)
}

// A backend owes one complete register trace. The scalar row ordering is
// derived below, rather than supplied as a postcondition of transpose4.
pub closed spec fn backend_transpose(
    a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, d: Seq<u32>,
    r: (Seq<u32>, Seq<u32>, Seq<u32>, Seq<u32>),
) -> bool {
    ||| r == (x4_row(a,b,c,d,0), x4_row(a,b,c,d,1), x4_row(a,b,c,d,2), x4_row(a,b,c,d,3))
    ||| r == (avx2_row(a,b,c,d,0,0x20), avx2_row(a,b,c,d,0,0x31),
              avx2_row(a,b,c,d,1,0x20), avx2_row(a,b,c,d,1,0x31))
}

pub(crate) proof fn transpose_rows(
    a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, d: Seq<u32>,
    r: (Seq<u32>, Seq<u32>, Seq<u32>, Seq<u32>),
)
    requires a.len()==16, b.len()==16, c.len()==16, d.len()==16, backend_transpose(a,b,c,d,r),
    ensures r == (row(a,b,c,d,0), row(a,b,c,d,1), row(a,b,c,d,2), row(a,b,c,d,3)),
{
    lemma_avx2_transpose4(a,b,c,d);
    assert forall|j:int| 0 <= j < 4 implies
        #[trigger] x4_row(a,b,c,d,j) =~= row(a,b,c,d,j) by {
        assert forall|i:int| 0 <= i < 16 implies
            #[trigger] x4_row(a,b,c,d,j)[i] == row(a,b,c,d,j)[i] by {
            if i < 4 {} else if i < 8 {} else if i < 12 {} else {}
        }
    }
}

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(ScalarSpec via ScalarSpecImpl)]
pub trait ExVector<T> {
    type ExternalTraitSpecificationFor: ppv_lite86::Vector<T>;
    spec fn obeys_scalar() -> bool;
    spec fn scalars(self) -> T where Self:Sized;
    fn to_scalars(self) -> (r:T) where Self:Sized
        ensures Self::obeys_scalar() ==> r == self.scalars();
}
// The backend must preserve the counter and stream words across the upstream
// Into conversion. See ppv-lite86 0.2.21 x86_64/sse2.rs:60-65 for the register copy.
#[verifier::opaque]
pub(crate) open spec fn packing_ops<U: Into<ppv_lite86::vec128_storage>>() -> bool {
    &&& <U as IntoSpec<ppv_lite86::vec128_storage>>::obeys_into_spec()
    &&& forall|a: U| crate::external::spec_vec4(
        #[trigger] <U as IntoSpec<ppv_lite86::vec128_storage>>::into_spec(a)
    ) == crate::external::spec_vec4(a)
}

pub(crate) proof fn lemma_pack_lane<U: Into<ppv_lite86::vec128_storage>>(lane: U)
    requires packing_ops::<U>(),
    ensures
        <U as IntoSpec<ppv_lite86::vec128_storage>>::obeys_into_spec(),
        crate::external::spec_vec4(<U as IntoSpec<ppv_lite86::vec128_storage>>::into_spec(lane))
            == crate::external::spec_vec4(lane),
{
    reveal(packing_ops);
}

pub(crate) open spec fn refill_ops<U,Q>() -> bool
where
    U: Copy + MultiLane<[u32;4]> + Into<ppv_lite86::vec128_storage>,
    Q: Copy + MultiLane<[U;4]> + ppv_lite86::Vec4Ext<U> + ppv_lite86::Vector<[u32;16]> + core::ops::Add<Output=Q>,
{
    &&& Q::obeys_scalar() && Q::obeys_transpose() && Q::obeys_add_spec()
    &&& U::obeys_lanes() && Q::obeys_lanes()
    &&& packing_ops::<U>()
    &&& forall|a:[u32;4]| #[trigger] U::lanes(a)==a@
    &&& forall|a:[U;4]| #[trigger] Q::lanes(a)==Seq::new(16, |i:int| crate::external::spec_vec4(a[i/4])[i%4])
    &&& forall|a:Q,b:Q,c:Q,d:Q,r:(Q,Q,Q,Q)|
        w(a).len()==16 && w(b).len()==16 && w(c).len()==16 && w(d).len()==16
        && #[trigger] Q::transpose_trace(a,b,c,d,r)
        ==> backend_transpose(w(a), w(b), w(c), w(d), (w(r.0), w(r.1), w(r.2), w(r.3)))
    &&& forall|a:Q| w(a).len()==16 ==> (#[trigger] a.scalars())@ == w(a)
    &&& forall|a:Q,b:Q| #![trigger a.add_req(b)] #![trigger a.add_spec(b)]
        w(a).len()==16 && w(b).len()==16 ==> a.add_req(b) && w(a.add_spec(b))==plus(w(a),w(b))
}
}
