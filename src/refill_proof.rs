//! Relate four SIMD rows to one scalar ChaCha state per lane.
use super::ops::{at, counters, plus, row, width, words};
use super::*;
use crate::external::spec_lanes4 as w;

verus! {
pub(super) open spec fn block<Q>(x: State<Q>, j: int) -> Seq<u32> {
    row(w(x.a), w(x.b), w(x.c), w(x.d), j)
}

pub(super) open spec fn rounded<Q>(x: State<Q>, y: State<Q>) -> bool {
    forall|i: int| 0 <= i < 16 ==> #[trigger] at(y, i) == round_word(x, i)
}

pub(super) open spec fn shifted<Q>(x: State<Q>, y: State<Q>, k: int) -> bool {
    &&& w(y.a) == w(x.a)
    &&& mapping16(w(x.b), w(y.b), k)
    &&& mapping16(w(x.c), w(y.c), 2)
    &&& mapping16(w(x.d), w(y.d), 4 - k)
}

pub(super) proof fn columns<Q>(x: State<Q>, y: State<Q>, j: int)
    requires 0 <= j < 4, width(x, 16), width(y, 16), rounded(x, y),
    ensures block(y, j) == spec_column_round(block(x, j)),
{
    hide(spec_quarter_round);
    reveal(round_word);
    assert(at(y, 4 * j) == round_word(x, 4 * j));
    assert(at(y, 4 * j + 1) == round_word(x, 4 * j + 1));
    assert(at(y, 4 * j + 2) == round_word(x, 4 * j + 2));
    assert(at(y, 4 * j + 3) == round_word(x, 4 * j + 3));
    assert(block(y, j) =~= spec_column_round(block(x, j)));
}

pub(super) proof fn diagonals<Q>(x: State<Q>, d: State<Q>, r: State<Q>, y: State<Q>, j: int)
    requires 0 <= j < 4, width(x, 16), width(d, 16), width(r, 16), width(y, 16),
        shifted(x, d, 1), rounded(d, r), shifted(r, y, 3),
    ensures block(y, j) == spec_diagonal_round(block(x, j)),
{
    hide(spec_quarter_round);
    reveal(round_word);
    assert(at(r, 4 * j) == round_word(d, 4 * j));
    assert(at(r, 4 * j + 1) == round_word(d, 4 * j + 1));
    assert(at(r, 4 * j + 2) == round_word(d, 4 * j + 2));
    assert(at(r, 4 * j + 3) == round_word(d, 4 * j + 3));
    assert(block(y, j) =~= spec_diagonal_round(block(x, j)));
}

pub(super) open spec fn initial(t: ChaCha, j: int) -> Seq<u32> {
    let pos = (t.spec_block_pos() + j) as u64;
    let nonce = t.spec_nonce();
    seq![0x61707865u32, 0x3320646eu32, 0x79622d32u32, 0x6b206574u32]
        + spec_key_words(t.spec_seed())
        + seq![pos as u32, (pos >> 32) as u32, nonce as u32, (nonce >> 32) as u32]
}

proof fn split_pair(s: Seq<u32>, i: int)
    requires 0 <= i, i + 1 < s.len(),
    ensures s[i] == pair(s, i) as u32, s[i + 1] == (pair(s, i) >> 32) as u32,
{
    let a = s[i];
    let b = s[i + 1];
    assert(((((b as u64) << 32) | (a as u64)) as u32) == a &&
        (((((b as u64) << 32) | (a as u64)) >> 32) as u32) == b) by (bit_vector);
}

proof fn key_view(t: ChaCha)
    ensures spec_key_words(t.spec_seed()) == spec_vec4(t.b) + spec_vec4(t.c),
{
    reveal(ChaCha::spec_seed);
    let key = spec_vec4(t.b) + spec_vec4(t.c);
    assert forall|i: int| 0 <= i < 8 implies #[trigger] spec_key_words(t.spec_seed())[i] == key[i] by {
        lemma_little_endian_round_trip(key[i]);
        assert(t.spec_seed()@.subrange(4 * i, 4 * i + 4) =~= spec_u32_to_le_bytes(key[i]));
    };
    assert(spec_key_words(t.spec_seed()) =~= key);
}

pub(super) open spec fn packed(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, d: Seq<u32>, t: ChaCha) -> bool {
    &&& a == Seq::new(16, |i: int| seq![0x61707865u32, 0x3320646eu32, 0x79622d32u32, 0x6b206574u32][i % 4])
    &&& b == Seq::new(16, |i: int| spec_vec4(t.b)[i % 4])
    &&& c == Seq::new(16, |i: int| spec_vec4(t.c)[i % 4])
    &&& d.len() == 16 && words(d) == counters(spec_vec4(t.d))
}

pub(super) proof fn unpack_row(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, d: Seq<u32>, t: ChaCha, j: int)
    requires packed(a, b, c, d, t), 0 <= j < 4,
    ensures row(a, b, c, d, j) == initial(t, j),
{
    reveal(ChaCha::spec_block_pos);
    reveal(ChaCha::spec_nonce);
    key_view(t);
    split_pair(d, 4 * j);
    split_pair(d, 4 * j + 2);
    assert(words(d)[2 * j] == counters(spec_vec4(t.d))[2 * j]);
    assert(words(d)[2 * j + 1] == counters(spec_vec4(t.d))[2 * j + 1]);
    assert(row(a, b, c, d, j) =~= initial(t, j));
}

pub(super) open spec fn matches_lane<Q>(x: State<Q>, t: ChaCha, total: nat, left: nat, j: int) -> bool {
    spec_double_rounds(block(x, j), left) == spec_double_rounds(initial(t, j), total)
}

pub(super) closed spec fn progress<Q>(x: State<Q>, t: ChaCha, total: nat, left: nat) -> bool {
    width(x, 16) && forall|j: int| 0 <= j < 4 ==> #[trigger] matches_lane(x, t, total, left, j)
}

pub(super) proof fn begin<Q>(x: State<Q>, t: ChaCha, n: nat)
    requires packed(w(x.a), w(x.b), w(x.c), w(x.d), t),
    ensures progress(x, t, n, n),
{
    assert forall|j: int| 0 <= j < 4 implies #[trigger] matches_lane(x, t, n, n, j) by {
        unpack_row(w(x.a), w(x.b), w(x.c), w(x.d), t, j);
    };
}

pub(super) proof fn step<Q>(
    x: State<Q>, c: State<Q>, d: State<Q>, r: State<Q>, y: State<Q>,
    t: ChaCha, total: nat, left: nat
)
    requires progress(x, t, total, left), left > 0, width(c, 16), width(d, 16), width(r, 16), width(y, 16),
        rounded(x, c), shifted(c, d, 1), rounded(d, r), shifted(r, y, 3),
    ensures progress(y, t, total, (left - 1) as nat),
{
    assert forall|j: int| 0 <= j < 4 implies #[trigger] matches_lane(y, t, total, (left - 1) as nat, j) by {
        assert(matches_lane(x, t, total, left, j));
        columns(x, c, j);
        diagonals(c, d, r, y, j);
    };
}

pub(super) open spec fn result_row<Q>(x: State<Q>, a: Q, b: Q, c: Q, d: Q, j: int) -> Seq<u32> {
    row(plus(w(x.a), w(a)), plus(w(x.b), w(b)), plus(w(x.c), w(c)), plus(w(x.d), w(d)), j)
}

proof fn distribute<Q>(x: State<Q>, a: Q, b: Q, c: Q, d: Q, j: int)
    requires width(x, 16), w(a).len() == 16, w(b).len() == 16, w(c).len() == 16, w(d).len() == 16, 0 <= j < 4,
    ensures plus(block(x, j), row(w(a), w(b), w(c), w(d), j)) == result_row(x, a, b, c, d, j),
{
    assert(plus(block(x, j), row(w(a), w(b), w(c), w(d), j)) =~= result_row(x, a, b, c, d, j));
}

pub(super) proof fn finish_lane<Q>(x: State<Q>, a: Q, b: Q, c: Q, d: Q, t: ChaCha, n: nat, j: int)
    requires progress(x, t, n, 0), packed(w(a), w(b), w(c), w(d), t), 0 <= j < 4,
    ensures result_row(x, a, b, c, d, j)
        == spec_chacha_block(t.spec_seed(), (t.spec_block_pos() + j) as u64, t.spec_nonce(), n),
{
    assert(matches_lane(x, t, n, 0, j));
    unpack_row(w(a), w(b), w(c), w(d), t, j);
    distribute(x, a, b, c, d, j);
    reveal(spec_chacha_block);
    assert(result_row(x, a, b, c, d, j)
        =~= spec_chacha_block(t.spec_seed(), (t.spec_block_pos() + j) as u64, t.spec_nonce(), n));
}

pub(super) open spec fn batch_ok(batch: WideBatch, t: ChaCha, n: nat) -> bool {
    &&& pair(spec_vec4(batch.next), 0) == (t.spec_block_pos() + 4) as u64
    &&& pair(spec_vec4(batch.next), 2) == t.spec_nonce()
    &&& forall|j: int| 0 <= j < 4 ==> #[trigger] batch.blocks[j]@
        == spec_chacha_block(t.spec_seed(), (t.spec_block_pos() + j) as u64, t.spec_nonce(), n)
}

pub(super) proof fn finish(batch: WideBatch, t: ChaCha, n: nat, out: Seq<u32>)
    requires batch_ok(batch, t, n), out.len() == 64,
        out.subrange(0, 16) == batch.blocks[0]@,
        out.subrange(16, 32) == batch.blocks[1]@,
        out.subrange(32, 48) == batch.blocks[2]@,
        out.subrange(48, 64) == batch.blocks[3]@,
    ensures out == spec_refill4(t.spec_seed(), t.spec_block_pos(), t.spec_nonce(), n),
{
    assert forall|i: int| 0 <= i < 64 implies
        #[trigger] out[i] == spec_refill4(t.spec_seed(), t.spec_block_pos(), t.spec_nonce(), n)[i] by {
        let j = i / 16;
        assert(out.subrange(16 * j, 16 * j + 16) == batch.blocks[j]@);
        assert(out[i] == out.subrange(16 * j, 16 * j + 16)[i % 16]);
    };
    assert(out =~= spec_refill4(t.spec_seed(), t.spec_block_pos(), t.spec_nonce(), n));
}

pub(super) proof fn first_lane(d: Seq<u32>, t: ChaCha, lane: Seq<u32>)
    requires d.len() == 16, words(d) == counters(spec_vec4(t.d)), lane == d.subrange(0, 4),
    ensures lane == spec_vec4(t.d),
{
    ops::counters_refine_refill(spec_vec4(t.d), t.spec_seed(), 0, 0);
    assert(words(d)[0] == pair(d, 0) && words(d)[1] == pair(d, 2));
    split_pair(d, 0);
    split_pair(d, 2);
    split_pair(spec_vec4(t.d), 0);
    split_pair(spec_vec4(t.d), 2);
    assert(words(d)[0] == counters(spec_vec4(t.d))[0]);
    assert(words(d)[1] == counters(spec_vec4(t.d))[1]);
    assert(pair(d, 0) == pair(spec_vec4(t.d), 0));
    assert(pair(d, 2) == pair(spec_vec4(t.d), 2));
    assert(lane[0] == spec_vec4(t.d)[0] && lane[1] == spec_vec4(t.d)[1]);
    assert(lane[2] == spec_vec4(t.d)[2] && lane[3] == spec_vec4(t.d)[3]);
    assert(lane =~= spec_vec4(t.d));
}

pub(super) proof fn repeated<U: Copy, Q: MultiLane<[U; 4]>>(a: U, r: Q)
    requires w(r) == <Q as crate::external::LanesSpec<[U; 4]>>::lanes([a, a, a, a]),
        forall|b: [U; 4]| #[trigger] <Q as crate::external::LanesSpec<[U; 4]>>::lanes(b)
            == Seq::new(16, |i: int| spec_vec4(b[i / 4])[i % 4]),
    ensures w(r) == Seq::new(16, |i: int| spec_vec4(a)[i % 4]),
{
    assert(w(r) =~= Seq::new(16, |i: int| spec_vec4(a)[i % 4]));
}

}
