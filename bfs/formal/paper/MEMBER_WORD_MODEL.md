# Guarded member edits and finite loops in the word model

This is a necessary dependency of `LEX:thm:complexity`,
`LEX:complexity:probability` and `LEX:prop:verify`, with the exits in
[the bounded card](MEMBER_WORD_CARD.md). It composes the accepted indexed-list
clients with the actual `PaperRecordingCells` owner guards, edits, empty test,
transfer and seeding. It adds no Python, interpreter, compiler, ABI, packaging
or host-allocation verification requirement.

## Shared representation and frames

`PaperMemberWordModel.Rep` represents both member links and owner fields in
the SAME sparse word dictionary. Member next/previous fields use tags 4/5
and row 1; owners use tag 6 and row 0. The already proved concrete parity
codec distinguishes sentinels from members. Missing member pointers mean
self-links; missing owners mean no owner. Empty initialization derives both
representation and numeric closure, without scanning the address universe.

`PaperIndexedWordFrame.program_keeps` proves untouched-region preservation
for every indexed edit. `PaperMemberWordLinks.links_correct` uses those
frames to preserve owners through pointer changes. Conversely, owner writes
preserve the represented links. Member operations preserve the outer-list
pointer fields in row 0. This is an equality of semantic lookup results,
so dictionary resizing or changes to bucket layout do not invalidate it.

## Actual branches and source state

`PaperMemberWordProgram.program` reads the owner, follows the actual absent,
same-owner or active branch, then performs the source-order pointer and owner
writes. The four operations are move, erase, insert and prepend. Prepend
first reads the target sentinel's next pointer and uses that returned pivot.
Neither the next state nor a desired branch is supplied as an input contract.

`PaperMemberWordCorrect.program_correct` proves the resulting joint
representation, numeric closure, outer-field frame, and exact source scalar
and request meters. Inert branches are included. Every edit has at most
256 source scalar words and 11 dictionary requests. The complete word cost
also pays dictionary execution and request dispatch; a unit request count is
not being substituted for that cost.

`PaperMemberWordEmpty.meaning_correct` proves the encoded next-pointer test
returns exactly `PaperRecordingCells.emptyCell`'s Boolean. Logical dictionary
contents are unchanged; the dictionary cursor may advance.

## Finite transfer and seeding

`PaperMemberWordLoops.transfer_source` and `seeding_source` identify the
batch specification with the existing `PaperRecordingCells.transfer` and
`insertMany` definitions. `batch_correct` inducts on the actual finite input
list, passing each derived represented state and cursor to the next edit.
It proves exact final state and meters, numeric closure and outer frames.
The decreasing list length establishes termination; no terminating execution
is supplied as a premise. Repeated vertices and inert edits are covered.

For an input of length k, the derived source allowances are at most
`320*k+64` scalar words and `11*k` requests. The transfer/seeding input list
is the source algorithm's list; no execution history or request log is added
as runtime storage. The mathematical request syntax and its semantic meter
are proof observations, following the already accepted request model.

## Full word means and exact remaining boundary

`PaperMemberWordCost.edit_correct_mean`, `batch_correct_mean` and
`empty_correct_mean` apply the proved concrete dictionary law to the SAME
programs. Their complete unnormalized uniform means are bounded by
`4194304*samples width`, `4194304*(k+1)*samples width` and
`4194304*samples width`, respectively. Dividing by the positive sample count
gives constant, linear and constant expected word work. The loose constants
are proof allowances, not benchmark or latency measurements.

Inputs include an actually represented old dictionary for each retained
uniform affine seed, common logical contents/cursor, bounded member and
target codes, `1 < 2^bits`, `2*bits+3 <= width`, and the numeric record margin
`old_count + 11 < 2^(width-2)` for an edit,
`old_count + 11*k < 2^(width-2)` for a batch, or
`old_count + 1 < 2^(width-2)` for the empty test.
Next states, pointer closure, key/value word domains, loads, request counts
and means are derived. Successive layouts and costs may be correlated under
the ONE retained seed; no independence of call costs or resampling is assumed.
These are unconditioned means for clients that cannot inspect hidden layout
or seed-dependent timing.

Global finite-history instantiation of those numeric margins remains open.
Outer split/append must still compose the checked member loops and empty
test; remaining recording/search/tree/graph/registration/cache callers must
then instantiate the same request theorem. Full-paper expected time and
simultaneous modeled storage, corrected component accounting, ordinary BFS
S05-S07 and final S08 retain their existing exits. In particular, preservation
of outer fields does not yet prove the outer procedures or their cost.

Acceptance requires unchanged strict compilation, exact theorem types and
allowed axioms, source-bound cache reuse and fresh imported-kernel replay
including audit roots. No new whole-paper closure follows from this card.

Acceptance: [attempt 03](evidence/memberword_03/result.json), 493 source-bound modules / 2,699 declarations, including 40 new declarations. All local card exits passed; the six exact whole-claim closures are unchanged.
