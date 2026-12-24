//! Array conversion used by stream setup and initialization on x86_64.
use crate::external::spec_vec4;
use ppv_lite86::vec128_storage;
use vstd::prelude::*;
verus! {
// src/x86_64/mod.rs:112-117,132-137 initializes only the returned union by value.
// No panic path. Verus inherits unwind exclusively from the trait.
#[verifier(external_fn_specification)]
pub fn ex_vec128_from_words(words: [u32; 4]) -> (storage: vec128_storage)
    ensures spec_vec4(storage) == words@,
{
    <vec128_storage as From<[u32; 4]>>::from(words)
}
}
