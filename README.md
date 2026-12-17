# vrand-chacha

Partial Verus verification of `rand_chacha` 0.10.0. The reference source is in `upstream/`.

**What is proved**

- The scalar block model decodes the key little-endian, iterates column and diagonal rounds, and applies feed-forward. For ten double rounds, the all-zero key, counter and stream produce all 16 words of the reference block. This is a functional test vector, not a security proof.
- The executable four-byte decoder implements the little-endian model without panicking on a four-byte slice. Encoding then decoding any 32-bit word is the identity.
- All seven low-level `ChaCha` methods satisfy their state contracts **conditional on the dispatch contracts**. Generation exposes four consecutive blocks, preserves the seed and stream, and advances the counter by four modulo 2^64. All three core generators verify generation and initialization from a seed.
- Pure Verus lemmas show that splitting a 128-bit seek and reconstructing the position after a modeled reset gives the seek modulo 2^68. They also show that a next-block counter of 3 and offsets 16 through 63 yield positions 2^68 through 2^68 + 47. `get_word_pos` and `set_word_pos` are verbatim upstream Rust, not verified implementations of the model.

**Trust and limits**

Five SIMD dispatch wrappers and the opaque `ChaChaStorage` type specification live in `src/guts.rs` and are allowlisted in `verikit.toml`. The SIMD instructions, lane permutations, refill implementation and output layout are not independently verified. The reference-vector proof checks the scalar model, not the SIMD code. The buffered RNG methods and their `rand_core::block::BlockRng` transitions, including equality and serialization, are not verified end to end. The installed Verus external-function specification macro generates unsafe Rust, which conflicts with this crate's unconditional unsafe-code ban.

**Upstream defect**

Seeking to the last word and consuming it can make `get_word_pos()` return 2^68 rather than zero. The runtime witness in `tests/position.rs` shows that the wrapped and fresh generators compare unequal, produce 48 matching words, then compare equal. This upstream behavior is intentionally unchanged; see `reports/bugs.json`.

**Reproduce**

```sh
cargo vk check-all
cargo vk test --features serde
cargo vk test --no-default-features
rustfmt --edition 2021 --check src/lib.rs src/chacha.rs src/guts.rs
```
