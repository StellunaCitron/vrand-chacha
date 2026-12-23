//! VOSTD-style behavioral models for rand_core 0.10.1.
use rand_core::block::{BlockRng, Generator};
use rand_core::utils::Word;
use vstd::prelude::*;

verus! {
// Rust 1.100: core::convert::Infallible aliases `!`, not an ADT for an
// ExInfallible proxy. Verus already models it directly.

#[verifier::external_trait_specification]
#[verifier::external_trait_private_bound(rand_core::word::sealed::Sealed)]
#[verifier::external_trait_extension(WordSpec via WordSpecImpl)]
pub trait ExWord {
    type ExternalTraitSpecificationFor: Word;
    spec fn is_u32() -> bool;
    spec fn from_index(i: usize) -> Self where Self: Sized;
    spec fn word_as_usize(word: Self) -> usize where Self: Sized;
    spec fn word_le_bytes(word: Self) -> Seq<u8> where Self: Sized;
}

#[verifier::assume_external_impl]
impl WordSpecImpl for u32 {
    open spec fn is_u32() -> bool { true }
    open spec fn from_index(i: usize) -> u32 { i as u32 }
    open spec fn word_as_usize(word: u32) -> usize { word as usize }
    open spec fn word_le_bytes(word: u32) -> Seq<u8> {
        seq![word as u8, (word >> 8) as u8, (word >> 16) as u8, (word >> 24) as u8]
    }
}

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(GeneratorSpec via GeneratorSpecImpl)]
pub trait ExGenerator {
    type ExternalTraitSpecificationFor: Generator;
    type Output;
    spec fn generated(&self, next: &Self, out: &Self::Output) -> bool;
    fn generate(&mut self, output: &mut Self::Output)
        ensures old(self).generated(final(self), final(output));
}

pub uninterp spec fn spec_block_core<G: Generator>(rng: BlockRng<G>) -> G;
pub uninterp spec fn spec_block_results<G: Generator>(rng: BlockRng<G>) -> G::Output;

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(G)]
pub struct ExBlockRng<G: Generator>(BlockRng<G>);

pub open spec fn index<W: Word, const N: usize, G: Generator<Output = [W; N]>>(
    rng: BlockRng<G>,
) -> int {
    W::word_as_usize(spec_block_results(rng)[0]) as int
}

// Slot zero is overwritten by set_index; all other slots are preserved.
pub open spec fn stored<W: Word, const N: usize, G: Generator<Output = [W; N]>>(
    rng: BlockRng<G>, data: [W; N], i: int,
) -> bool {
    &&& index(rng) == i
    &&& spec_block_results(rng)[0] == W::from_index(i as usize)
    &&& spec_block_results(rng)@.skip(1) == data@.skip(1)
}

// The u32 default array and cursor initialization are deterministic.
pub uninterp spec fn spec_new<G: Generator>(core: G) -> BlockRng<G>;

#[verifier(external_fn_specification)]
pub fn ex_new<W: Word + Default, const N: usize, G: Generator<Output = [W; N]>>(
    core: G,
) -> (r: BlockRng<G>)
    requires W::is_u32(), N == 64,
    ensures r == spec_new(core), spec_block_core(r) == core, index(r) == 64,
        spec_block_results(r)[0] == W::from_index(64),
{
    BlockRng::<G>::new(core)
}

pub open spec fn word_step<W: Word, const N: usize, G: Generator<Output = [W; N]>>(
    a: BlockRng<G>, b: BlockRng<G>, value: W,
) -> bool {
    let i = index(a);
    if i == 64 {
        exists |out: [W; N]| #[trigger] spec_block_core(a).generated(&spec_block_core(b), &out)
            && stored(b, out, 1) && value == out[0]
    } else {
        &&& spec_block_core(b) == spec_block_core(a)
        &&& stored(b, spec_block_results(a), i + 1)
        &&& value == spec_block_results(a)[i]
    }
}

#[verifier(external_fn_specification)]
pub fn ex_next_word<W: Word, const N: usize, G: Generator<Output = [W; N]>>(
    rng: &mut BlockRng<G>,
) -> (value: W)
    requires W::is_u32(), N == 64, 1 <= index(*old(rng)) <= 64,
    ensures word_step(*old(rng), *final(rng), value),
{
    BlockRng::<G>::next_word(rng)
}

pub open spec fn join_words(lo: u32, hi: u32) -> u64 {
    ((hi as u64) << 32) | (lo as u64)
}

pub open spec fn double_step<const N: usize, G: Generator<Output = [u32; N]>>(
    a: BlockRng<G>, b: BlockRng<G>, value: u64,
) -> bool {
    let i = index(a);
    let data = spec_block_results(a);
    if i < 63 {
        &&& spec_block_core(b) == spec_block_core(a)
        &&& stored(b, data, i + 2)
        &&& value == join_words(data[i], data[i + 1])
    } else {
        exists |out: [u32; N]| #[trigger] spec_block_core(a).generated(&spec_block_core(b), &out)
            && (if i == 63 {
                stored(b, out, 1) && value == join_words(data[63], out[0])
            } else {
                stored(b, out, 2) && value == join_words(out[0], out[1])
            })
    }
}

#[verifier(external_fn_specification)]
pub fn ex_next_u64<const N: usize, G: Generator<Output = [u32; N]>>(
    rng: &mut BlockRng<G>,
) -> (value: u64)
    requires N == 64, 1 <= index(*old(rng)) <= 64,
    ensures double_step(*old(rng), *final(rng), value),
{
    BlockRng::<G>::next_u64_from_u32(rng)
}

// Each pair records the core *before* generate and its complete output,
// including word zero before the final set_index overwrites it.
pub open spec fn fill_step<W: Word, const N: usize, G: Generator<Output = [W; N]>>(
    a: BlockRng<G>, b: BlockRng<G>, bytes: Seq<u8>,
) -> bool {
    let i = index(a);
    // Round up the tail to one word. Exact window ends stay at 64:
    // generate is lazy, so only the next nonempty read advances the core.
    let end = i + (bytes.len() + 3) / 4;
    let count = (end - 1) / 64;
    &&& 1 <= index(b) <= 64
    &&& index(b) == end - 64 * count
    &&& bytes.len() == 0 ==> b == a
    &&& exists |blocks: Seq<(G, [W; N])>| {
        &&& #[trigger] blocks.len() == count
        &&& (if count == 0 {
            &&& spec_block_core(b) == spec_block_core(a)
            &&& stored(b, spec_block_results(a), end)
        } else {
            &&& blocks[0].0 == spec_block_core(a)
            &&& forall |k: int| 0 <= k < count - 1 ==>
                #[trigger] blocks[k].0.generated(&blocks[k + 1].0, &blocks[k].1)
            &&& blocks.last().0.generated(&spec_block_core(b), &blocks.last().1)
            &&& stored(b, blocks.last().1, index(b))
        })
        &&& forall |j: int| 0 <= j < bytes.len() ==> #[trigger] bytes[j] == {
            let pos = i + j / 4;
            let w = if pos < 64 { spec_block_results(a)[pos] }
                else { blocks[pos / 64 - 1].1[pos % 64] };
            W::word_le_bytes(w)[j % 4]
        }
    }
}

#[verifier(external_fn_specification)]
pub fn ex_fill_bytes<W: Word, const N: usize, G: Generator<Output = [W; N]>>(
    rng: &mut BlockRng<G>, dest: &mut [u8],
)
    requires W::is_u32(), N == 64, 1 <= index(*old(rng)) <= 64,
    ensures final(dest)@.len() == old(dest)@.len(),
        fill_step(*old(rng), *final(rng), final(dest)@),
{
    BlockRng::<G>::fill_bytes(rng, dest)
}
}
