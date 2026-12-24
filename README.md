# vrand-chacha

Partial Verus verification of `rand_chacha` 0.10.0. The reference source is in `upstream/`.

## Verified behavior

- The scalar block specification decodes little-endian key words, applies column and diagonal rounds, and adds the original state. A proof checks the all-zero ChaCha20 reference block. The executable four-byte decoder and its little-endian round trip are verified separately.
- Under explicit SIMD operation contracts, Verus checks the generic round, counter expansion, and four-block refill. The proof relates the output to four consecutive scalar blocks, verifies their order in the caller's buffer, and checks that the counter advances by four modulo 2^64 while preserving the stream.
- The transpose proof derives scalar row order from the modeled lane grouping or AVX2 register permutations. The selected backend still has to satisfy the corresponding trace contract.
- The seven low-level `ChaCha` methods, `get_stream_param`, `set_stream_param` and `init_chacha` satisfy their contracts under the trust assumptions below. The three core generators use these methods to generate blocks and initialize the state from a seed.
- For `ChaCha20Rng`, `ChaCha12Rng` and `ChaCha8Rng`, `from_seed` and `From<Core>` establish an empty buffer. Given a valid buffer, all three `TryRng` methods return `Ok` and preserve the window invariant. Output relations cover split `u64` reads, empty fills, successive `spec_refill4` windows and little-endian tails that consume a whole word.

## Word-position model

The position lemmas describe a mathematical model. The executable `get_word_pos()` and `set_word_pos()` methods remain unverified.

- `lemma_split_word_pos` and `lemma_seek_round_trip` show that splitting a seek and reconstructing the position after a modeled reset recovers the requested position modulo 2^68.
- `lemma_buffered_wrap` covers counter 3 and offsets 16 through 63. `lemma_buffered_word_pos` generalizes the result to every 64-bit counter and offset from 0 through 63. The raw position agrees with the logical position modulo 2^68 and can reach 2^68 + 47.

## Trust and limits

The audit records four `external_body` hits and zero violations. Two hits cover `dispatch_wide` and `get_seed` in `src/guts.rs`. The other two cover opaque SIMD storage and `BlockRng`. The external contracts and their justifications are listed in `verikit.toml`.

- **Stream parameters.** Verus cannot check the `target_feature` code in the original dispatch macros. The getter reuses the trusted `get_seed` dispatch by passing `state.d` as both halves of a 32-byte seed. It decodes just 8 bytes. The setter uses the same path to read the unchanged pair before repacking all four words. This avoids a separate trusted wrapper. The runtime cost of the extra encoding has not been measured.
- **SIMD.** Runtime CPU selection and the concrete backends' satisfaction of the operator, counter, refill and transpose laws remain outside the proof. Refill uses the upstream `Into<vec128_storage>` conversion on all targets. The proof requires it to preserve the four counter and stream words. The x86_64 array conversion specification supports initialization and stream updates.
- **Buffering.** `src/external/rand_core.rs` models the locked crates.io `rand_core` 0.10.1. The proof relies on `BlockRng` contracts for 64 `u32` words. The dependency implementation remains unverified.
- **Coverage.** The x86_64 checks exclude the big-endian `d0123_be` branch. The RNG position, stream and seed accessors, seeking, equality, serialization, `refill_narrow_rounds` and `init_chacha_x` remain outside the proof. The line-count report scales verified and trusted lines to the upstream executable budget, so `unverified: 0` can coexist with unverified methods.

## Upstream defect

Seeking to the last word and consuming it can make `get_word_pos()` return 2^68 rather than zero. The runtime witness in `tests/position.rs` shows that the wrapped and fresh generators compare unequal, produce 48 matching words, then compare equal. This behavior is unchanged. See `reports/bugs.json`.

## Local checks

    cargo vk check-all
    cargo vk test --features serde
    cargo vk test --no-default-features
    rustfmt --edition 2021 --check $(git ls-files '*.rs' ':!upstream/*')
    rustfmt --edition 2021 --check --style-edition 2024 $(git ls-files 'upstream/*.rs')

Use the matching Verus `line_count` executable for report generation. If it is outside `PATH`, set `VERIKIT_LINE_COUNT` to its path.
