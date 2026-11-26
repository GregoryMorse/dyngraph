# Mathematical one-bucket resizing dependency

This card supports `LEX:thm:complexity`, `LEX:complexity:probability` and
`LEX:prop:verify`. Its target and exclusions are fixed in
[LINEAR_RESIZE_CARD.md](LINEAR_RESIZE_CARD.md). A draft or successful local
component does not establish the complete expected update-time theorem.

## Random experiment

Choose an odd multiplier and an independent uniform word offset once, and
retain both. The transformed key is the low word of `a*key+offset`. A hash
prefix consists of its high bits. The same transformed word supplies all
prefix lengths; it is not re-randomized on resizing. Costs are finite sums
over all pairs of seeds. Their denominator is
`2^(w-1)*2^w`, a positive integer. The stream and semantic counts are fixed
independently of the hidden seed; the mean is not conditioned on timing.

Two different laws are needed. The factor-two pair collision law bounds
lookup chains. The uniform offset gives an exact fixed-bucket occupancy law
for a bucket chosen from the numeric cursor. A selected split bucket must
not be treated as a fresh independent query key. Both laws must be derived
from the concrete family rather than supplied as structure fields.

## Cursor and direct-address heads

For `(b,p)`, let `Q=2^b`, `B=Q+p` and `0<=p<Q`. Unsplit prefixes use head
`Q+hash_b(key)`. Prefixes below `p` use head `2Q+hash_(b+1)(key)`. Thus the
live heads occupy exactly the interval `[B,2B)`. A split of head `B` creates
heads `2B,2B+1`. The reverse merge recreates their parent. Incrementing or
decrementing the stored cursor uses a test and fixed word operations, not a
logarithm or table scan. The local word domain is `b+2<=w`; a later global
encoding theorem must instantiate it for the actual finite paper execution.

`PaperLinearPolicy.local_word_ranges` also checks that the local old/new
counter and largest touched child-head address fit that word domain.
This does not instantiate all graph/history encodings.

Head access is direct addressing. A newly used head word is explicitly
cleared/written; a retired head is explicitly cleared and released in the
mathematical model. Extensional functions describe these shared words and
their frame laws, not allocation of a copied Lean closure. Physical host
allocation, contiguous-array reallocations and page behavior are excluded.

## Actual resize programs

`PaperLinearResize.partition` is a closed one-pass bucket partition using
the actual affine-prefix parity test. It returns two chains. The split pays
the full loop plus head creation, retirement and control. Merge uses the
actual charged chain append followed by three head edits. Only the selected
one/two chains are visited. Rows are permutations of the represented logical
records in each bucket, so merge need not preserve a global insertion order.
The mathematical representation derives the new routing; it does not
assume the desired output of the split or merge.

`PaperLinearPolicy.repair` compares the live counter with capacity and runs
at most one split or merge. With OLD capacity `max(1,old_count)` and a count
change of at most one, `choose_capacity` derives the new capacity and load.
The local repair's target uniform mean is at most 4096 word operations per
call, including the entire selected-chain scan. This is a per-resize mean,
not an amortized charge for a whole-table rebuild.

The policy input is a table representing the post-request records under the
OLD cursor and a matching new counter. These are this local procedure's
input invariant, not a theorem about the complete dictionary request.
The next composition must derive both from actual get/put/erase and its
seed-independent replies, then run this repair. That composition and the
full paper's encoded request stream remain open until checked.

## Local storage and remaining space

The numeric policy keeps capacity within the new entry count plus one.
Creating up to two child heads before retirement fits within `new_count+4`
head slots. The actual partition's two output-chain lengths sum to the
input-chain length. Old plus newly reconstructed split-chain records are
therefore at most twice the semantic entry count. Frame theorems identify
the three possibly changed head addresses for each resize.

These are local record/footprint facts. They do not prove the whole
algorithm's simultaneous storage, recursion workspace, handle reuse or
global finite-word/address convention. Those remain existing S01/S04 exits.
No Python, ABI, compiler or host allocator proof is a prerequisite.

Acceptance: [attempt 03](evidence/linearrows_03/result.json),
460 source-bound modules / 2,541 declarations;
61 declarations in this card. Exact exclusions remain in
[current_evidence.json](current_evidence.json); whole-paper flags are false.
