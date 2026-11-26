# Finite child clients and retained-seed segments

This is a necessary mathematical dependency of `LEX:thm:complexity`,
`LEX:complexity:probability` and the shared `LEX:prop:verify` machinery.
[The card](WORD_CLIENT_CARD.md) gives the bounded exits. No Python,
compiler, interpreter, ABI, packaging or host-allocation proof is involved.

`PaperWordKeys` packs `(tag,owner,slot)` in mixed radix `2^bits`. It proves
injectivity on bounded coordinates and a range below `2^width` when
`2*bits+tagBits <= width`. The word-RAM operation is two bounded shifts and
adds, charged by the client; the natural-number formula is its mathematical
meaning. No unit-time arbitrary-precision arithmetic is claimed.

`PaperWordStore` proves exact lookup laws for the actual semantic record
edits. `PaperChildWordModel.Rep` relates three tagged fields to the source
`CircularIndex.State`: child-index entries, row heads and cached counts.
Counts use absent-key default zero. Row functions are represented by their
flat entries, not stored as word payloads. Other state fields are outside
this local surface relation; it is not a representation of the whole heap.

`PaperChildWordProgram` executes the accepted concrete dynamic dictionary.
Its actual read returns the result of `PaperChildIndex.readIndex`; its
actual indexed write derives the source update and frames the other surface
fields. One concrete request fits the source two/three-request allowances;
the proof does not invent redundant calls to equal a conservative budget.
The trace lists are structural proof observations, not allocated runtime logs.

Owner initialization executes two writes: erase the head and install count
zero. It leaves an already empty child row untouched. The representation
proof requires that old row to be empty; `empty_owner` derives this from the
existing ownership/no-child invariant. Clearing arbitrary nonempty rows in
constant time is not assumed. The old source operation's three-request
allowance covers these two concrete calls. Encoding/dispatch and complete
dictionary internal work receive explicit charges.

`PaperDictionarySegment.safe_margin` derives the history's numeric word-safety
predicate from `old_record_count + request_count < 2^(width-2)`. Each edit
increases count by at most one, proved from the semantic edit. The segment
starts from the actual prior dictionary state and resets only its ghost cost
accumulator. `initialized_segment` instantiates that state with the actual
initialized prefix result, carrying the SAME seed and derived common cursor.
The uniform segment mean is at most `131072*(segment_requests+1)`.
This is not obtained by subtracting two prefix upper bounds or by resampling.

`PaperChildWordCost` applies the same concrete step/segment laws to the client
programs: read/write mean at most 131072 words; empty-owner initialization
mean at most 1048576 words, including encoding/control. These deliberately
loose constants are not latency measurements. The seed family may contain
layouts produced by prior requests and correlated with the seed. Logical
contents and current actions are common across seeds, and the expectation is
the unconditioned uniform mean over the one retained affine seed. It is not
conditioned on timing or a revealed layout.

Remaining: instantiate all other logical fields and actual higher callers,
derive global word/address margins and seed-independent client/graph order,
then lift the full same initialized LexBFS/verifier execution and its exact
suffix/initialization/inert/registration bounds. Whole-algorithm simultaneous
space, corrected component accounting, ordinary BFS S05-S07 and final S08
remain separate mathematical exits. This local surface proof closes none
of those whole claims by itself.

Acceptance: [wordclients attempt 06](evidence/wordclients_06/result.json):
473 source-bound modules / 2,607 declarations,
including 30 declarations in six new modules.
No new whole-paper claim is closed by these dependencies.
