//! Existing ppv-lite86 0.2.21 specifications.
use vstd::prelude::*;
use ppv_lite86::{LaneWords4, Machine, Store, StoreBytes, Vec4, vec128_storage};
verus! {
pub uninterp spec fn spec_lanes4<T>(v: T) -> Seq<u32>;
// Opaque SIMD union: src/x86_64/mod.rs:105-244.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExVec128Storage(vec128_storage);

pub open spec fn spec_vec4<T>(v: T) -> Seq<u32> {
    Seq::new(4, |i: int| spec_lanes4(v)[i])
}
pub trait SpecScalar: Copy {
    spec fn spec_scalar(self) -> u32;
}
impl SpecScalar for u32 {
    open spec fn spec_scalar(self) -> u32 { self }
}
pub open spec fn spec_u32_byte(word: u32, k: int) -> u8 {
    if k == 0 { word as u8 }
    else if k == 1 { (word >> 8) as u8 }
    else if k == 2 { (word >> 16) as u8 }
    else { (word >> 24) as u8 }
}
pub open spec fn spec_words_to_le_bytes(words: Seq<u32>) -> Seq<u8> {
    Seq::new(words.len() * 4, |i: int| spec_u32_byte(words[i / 4], i % 4))
}
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(StoreSpec via StoreSpecImpl)]
pub trait ExStore<S> {
    spec fn preserves_words() -> bool;
    type ExternalTraitSpecificationFor: Store<S>;
}
// sse2.rs:54-95. The 32-byte AVX2 implementation uses vec256_storage.
#[verifier::external_trait_specification]
pub trait ExStoreBytes {
    type ExternalTraitSpecificationFor: StoreBytes;
    fn write_le(self, out: &mut [u8])
        where Self: Store<vec128_storage> + Vec4<u32>
        requires old(out)@.len() == 16,
        ensures final(out)@ == spec_words_to_le_bytes(spec_vec4(self));
}
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(LanesSpec via LanesSpecImpl)]
pub trait ExMultiLane<A> {
    spec fn obeys_lanes() -> bool;
    spec fn lanes(a:A) -> Seq<u32>;
    type ExternalTraitSpecificationFor: ppv_lite86::MultiLane<A>;
    fn to_lanes(self) -> (r:A) where Self:Sized
        ensures Self::obeys_lanes() ==> Self::lanes(r) == spec_lanes4(self);
    fn from_lanes(a:A) -> (r:Self) where Self:Sized
        ensures Self::obeys_lanes() ==> spec_lanes4(r) == Self::lanes(a);
}
#[verifier::external_trait_specification]
pub trait ExMachine: Sized + Copy {
    type ExternalTraitSpecificationFor: Machine;
    fn vec<V: ppv_lite86::MultiLane<A>, A>(self, a:A) -> (r:V)
        ensures V::obeys_lanes() ==> spec_lanes4(r) == V::lanes(a);
    fn unpack<S: crate::guts::SimdStorage, V: Store<S>>(self, s: S) -> (r: V)
        ensures S::narrow() ==> spec_vec4(r) == spec_vec4(s),
            V::preserves_words() ==> spec_lanes4(r) == spec_lanes4(s);
    fn read_le<V>(self, input: &[u8]) -> (r: V)
        where V: StoreBytes + Store<vec128_storage> + Vec4<u32>
        requires input@.len() == 16,
        ensures spec_vec4(r) == Seq::new(4, |i: int| crate::guts::spec_read_u32le(input@.subrange(4 * i, 4 * i + 4)));
}
#[verifier::external_trait_specification]
pub trait ExVec4<W> {
    type ExternalTraitSpecificationFor: Vec4<W>;
    fn extract(self, i: u32) -> (r: W)
        where W: SpecScalar
        requires i < 4,
        ensures r.spec_scalar() == spec_vec4(self)[i as int];
    fn insert(self, w: W, i: u32) -> (r: Self)
        where W: SpecScalar
        requires i < 4,
        ensures spec_vec4(r) == spec_vec4(self).update(i as int, w.spec_scalar());
}
// sse2.rs:578-606. A partial final group is outside the SIMD domain.
pub open spec fn lane_index(n: nat, i: int, k: int) -> int {
    let base = 4 * (i / 4);
    if base + 4 <= n { base + (i + k) % 4 } else { i }
}
pub open spec fn spec_shuffle_lane_1230(a: Seq<u32>) -> Seq<u32> {
    Seq::new(a.len(), |i: int| a[lane_index(a.len(), i, 3)])
}
pub open spec fn spec_shuffle_lane_2301(a: Seq<u32>) -> Seq<u32> {
    Seq::new(a.len(), |i: int| a[lane_index(a.len(), i, 2)])
}
pub open spec fn spec_shuffle_lane_3012(a: Seq<u32>) -> Seq<u32> {
    Seq::new(a.len(), |i: int| a[lane_index(a.len(), i, 1)])
}
proof fn lemma_index(n: nat, i: int, k: int)
    requires 0 <= i < n, 1 <= k <= 3,
    ensures 0 <= lane_index(n,i,k) < n,
        lane_index(n,lane_index(n,i,k),4-k) == i,
{
    let j = lane_index(n,i,k);
    if 4 * (i / 4) + 4 <= n {
        assert(j / 4 == i / 4);
        assert((j + 4 - k) % 4 == i % 4);
    } else { assert(j == i); }
}
pub proof fn lemma_shuffle_inverse(a: Seq<u32>)
    ensures spec_shuffle_lane_1230(spec_shuffle_lane_3012(a)) == a,
        spec_shuffle_lane_3012(spec_shuffle_lane_1230(a)) == a,
        spec_shuffle_lane_2301(spec_shuffle_lane_2301(a)) == a,
{
    assert(spec_shuffle_lane_1230(spec_shuffle_lane_3012(a)) =~= a) by {
        assert forall |i: int| 0 <= i < a.len() implies
            #[trigger] spec_shuffle_lane_1230(spec_shuffle_lane_3012(a))[i] == a[i] by {
            lemma_index(a.len(),i,3);
        };
    }
    assert(spec_shuffle_lane_3012(spec_shuffle_lane_1230(a)) =~= a) by {
        assert forall |i: int| 0 <= i < a.len() implies
            #[trigger] spec_shuffle_lane_3012(spec_shuffle_lane_1230(a))[i] == a[i] by {
            lemma_index(a.len(),i,1);
        };
    }
    assert(spec_shuffle_lane_2301(spec_shuffle_lane_2301(a)) =~= a) by {
        assert forall |i: int| 0 <= i < a.len() implies
            #[trigger] spec_shuffle_lane_2301(spec_shuffle_lane_2301(a))[i] == a[i] by {
            lemma_index(a.len(),i,2);
        };
    }
}
// spec_lanes4 is uninterpreted. This premise cannot be inferred from a Machine type.
pub open spec fn mapping16(a: Seq<u32>, b: Seq<u32>, k: int) -> bool {
    b.len() == 16 && forall |i: int| 0 <= i < 16 ==>
        #[trigger] b[i] == a[4 * (i / 4) + (i % 4 + k) % 4]
}
pub proof fn lemma_shuffle16(a: Seq<u32>)
    requires a.len() == 16,
    ensures mapping16(a,spec_shuffle_lane_1230(a),3),
        mapping16(a,spec_shuffle_lane_2301(a),2),
        mapping16(a,spec_shuffle_lane_3012(a),1),
{
    assert forall |i: int| 0 <= i < 16 implies
        #[trigger] spec_shuffle_lane_1230(a)[i] == a[4*(i/4)+(i%4+3)%4] &&
        spec_shuffle_lane_2301(a)[i] == a[4*(i/4)+(i%4+2)%4] &&
        spec_shuffle_lane_3012(a)[i] == a[4*(i/4)+(i%4+1)%4] by {
        assert(4 * (i / 4) + 4 <= 16);
    };
}
#[verifier::external_trait_specification]
pub trait ExLaneWords4 {
    type ExternalTraitSpecificationFor: LaneWords4;
    fn shuffle_lane_words1230(self) -> (r: Self)
        ensures spec_lanes4(r) == spec_shuffle_lane_1230(spec_lanes4(self));
    fn shuffle_lane_words2301(self) -> (r: Self)
        ensures spec_lanes4(r) == spec_shuffle_lane_2301(spec_lanes4(self));
    fn shuffle_lane_words3012(self) -> (r: Self)
        ensures spec_lanes4(r) == spec_shuffle_lane_3012(spec_lanes4(self));
}
}
