use rand_chacha::ChaCha20Rng;
use rand_core::{Rng, SeedableRng};

#[test]
fn buffered_position_crosses_period() {
    let period = 1u128 << 68;
    let mut wrapped = ChaCha20Rng::from_seed([0; 32]);
    let mut origin = wrapped.clone();
    wrapped.set_word_pos(period - 1);
    wrapped.next_u32();
    assert_eq!(wrapped.get_word_pos(), period);
    assert_ne!(wrapped, origin);
    for offset in 0..48 {
        assert_eq!(wrapped.get_word_pos(), period + offset);
        assert_eq!(wrapped.next_u32(), origin.next_u32());
    }
    assert_eq!(wrapped.get_word_pos(), 48);
    assert_eq!(wrapped, origin);
}
