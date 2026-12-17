# Upstream defects

| ID | Crate | Version | Location | Status | Severity | Summary | Witness |
| --- | --- | --- | --- | --- | --- | --- | --- |
| position-wrap | rand_chacha | 0.10.0 | upstream/src/chacha.rs:145 (get_word_pos) and upstream/src/chacha.rs:211 (PartialEq::eq) in chacha_impl! | confirmed | low | A four-block buffer spanning the end of the stream can report a position from 2^68 through 2^68 + 47. Equality compares raw positions, so equivalent streams can compare unequal. | tests/position.rs: seek to 2^68 - 1 and consume one word. The position is 2^68 instead of zero. The next 48 words match a fresh generator, and the positions and generators compare equal once the buffer empties. |
