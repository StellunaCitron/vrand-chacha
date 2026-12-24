# vrand-chacha

Partial Verus verification of rand_chacha 0.10.0. The reference source is in upstream/.

## Verified behavior

- The scalar block specification decodes little-endian key words, applies column and diagonal rounds, and adds the original state. A proof checks the all-zero ChaCha20 reference block. The executable four-byte decoder and its little-endian round trip are verified separately.
- Under explicit SIMD operation contracts, Verus checks the generic round, counter expansion, and four-block refill. The proof relates the output to four consecutive scalar blocks, verifies their order in the caller's buffer, and checks that the counter advances by four modulo 2^64 while preserving the stream.
- The transpose proof derives scalar row order from the modeled lane grouping or AVX2 register permutations. The selected backend still has to satisfy the corresponding trace contract.
- The seven low-level ChaCha methods, together with `get_stream_param`, `set_stream_param`, and `init_chacha`, are verified (the latter three via pure-Rust little-endian lane decoding and `vec128_storage::from([u32; 4])`, with `get_stream_param` reusing `get_seed`). The three core generators verify generation and construction from a seed through those methods.
- For ChaCha20/12/8Rng, `from_seed` and `From<Core>` establish an empty buffer. Given a valid buffer, all three `TryRng` methods return `Ok` and preserve the window invariant. Output relations cover split `u64` reads, empty fills, successive `spec_refill4` windows and little-endian tails that consume a whole word.
- For any 64-bit next-block counter and buffer offset from 0 through 63, the buffered word-position model proves that the raw position reduces to the logical position modulo 2^68. It also characterizes when the raw position exceeds the logical position by exactly one period and bounds it by 2^68 + 47.

## Trust and limits

The remaining two dispatch wrappers in src/guts.rs (`dispatch_wide` and `get_seed`) and the opaque SIMD storage and BlockRng declarations remain trusted (4 audited `external_body` hits, 0 violations). Runtime CPU-feature selection and the concrete backends' satisfaction of the operator, counter, refill, and transpose laws remain outside the proof. Refill uses the upstream `Into<vec128_storage>` conversion on all targets. The generic proof requires this conversion to preserve the four counter and stream words. Concrete backends, including x86_64, must satisfy this condition. The x86_64 array conversion specification still supports initialization and stream updates. The external contracts are listed in verikit.toml.

`src/external/rand_core.rs` models the locked crates.io rand_core 0.10.1, without an overlay. Its BlockRng contracts are trusted for 64 u32 words, not proofs of dependency code. Verus handles Rust 1.100’s `Infallible` (`!`) directly.

Position, stream and seed accessors, seeking, serialization, narrow refill, and XChaCha setup are outside this verification. The line-count report applies the upstream executable line budget. Its unverified bucket can be zero even with these paths outside the proof.

## Upstream defect

Seeking to the last word and consuming it can make get_word_pos() return 2^68 rather than zero. The runtime witness in tests/position.rs shows that the wrapped and fresh generators compare unequal, produce 48 matching words, then compare equal. This behavior is unchanged. See reports/bugs.json.

## Local checks

    cargo vk check-all
    cargo vk test --features serde
    cargo vk test --no-default-features
    rustfmt --edition 2021 --check $(git ls-files '*.rs' ':!upstream/*')
    rustfmt --edition 2021 --check --style-edition 2024 $(git ls-files 'upstream/*.rs')

Use the matching Verus line_count executable for report generation. If it is outside PATH, set VERIKIT_LINE_COUNT to its path.
