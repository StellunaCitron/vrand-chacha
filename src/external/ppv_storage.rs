//! x86_64 packing via ppv-lite86 0.2.21.
#[cfg(verus_keep_ghost)]
use crate::external::spec_vec4;
use ppv_lite86::{vec128_storage, Vec4};
use vstd::prelude::*;
verus! {
// src/x86_64/mod.rs:112-117,132-137 initializes only the returned union by value.
// No panic path. Verus inherits unwind exclusively from the trait.
#[cfg(verus_keep_ghost)]
#[verifier(external_fn_specification)]
pub fn ex_vec128_from_words(words: [u32; 4]) -> (storage: vec128_storage)
    ensures spec_vec4(storage) == words@,
{
    <vec128_storage as From<[u32; 4]>>::from(words)
}
#[inline(always)]
pub(crate) fn pack_words<V: Vec4<u32> + Copy>(row: V) -> (storage: vec128_storage)
    ensures spec_vec4(storage) == spec_vec4(row)
{
    let words = [row.extract(0), row.extract(1), row.extract(2), row.extract(3)];
    assert(words@ =~= spec_vec4(row));
    vec128_storage::from(words)
}
}
