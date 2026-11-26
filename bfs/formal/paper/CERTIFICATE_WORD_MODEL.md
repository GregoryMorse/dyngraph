# Certificate records and cell maps in the word model

Necessary dependencies of `LEX:thm:complexity`,
`LEX:complexity:probability` and `LEX:prop:verify`; see
[the bounded card](CERTIFICATE_WORD_CARD.md). The source APIs are actual
`PaperRecordingStep.fork`, `replaceData`, `certificatePop` and the maintained
`CertificateCellMap`. Full machine/recording composition remains a later exit.

## Fixed records, not function-valued payloads

`PaperCertificateWord` represents every certificate node with seven optional
word fields, keyed by `(tag 7, handle, field)` using the checked bounded key
packing. No node, function or recursive tree is stored as one word.

| Field | Meaning |
| --- | --- |
| 0 | cell/done/root-branch/hit-branch/pop-branch discriminator |
| 1 | parent handle |
| 2 | birth time |
| 3 | cell slot or vertex payload; zero for a root branch |
| 4 | event time; zero for a cell |
| 5 | left child; zero for a leaf |
| 6 | right child; zero for a leaf |

Absent nodes have absent fields. `decode_columns` proves exact decoding for
all variants, including root branches. Bounds concern these actual scalar
fields. Empty initialization derives representation and numeric closure.
Actual node overwrites preserve closure from their supplied bounded scalar
data, rather than assuming a correct next heap. Erasing a node erases all
seven fields. This local fact is not a whole-algorithm reclamation theorem.

A read performs seven actual dictionary gets. An overwrite performs seven
actual puts/erases, in field order 6 down to 0. Intermediate partial records
are internal to the sequential procedure; callers receive the final derived
node representation. Logical heap/row functions and record lists are proof
specifications, not execution inputs or runtime logs. Record execution uses
only actual dictionary replies and bounded scalar parameters.

## Actual certificate edits and operation normalization

Fork reads the old node, follows its absent/present branch, and writes the
left, right and replacement parent nodes in the SAME source order.
Replacement preserves the old parent/birth fields and changes the data.
Certificate pop follows its actual empty/nonempty branch into replacement
or fork. The semantic results are exactly the existing source heap and
fresh counter, with numeric closure and disjoint-field preservation.
The counter is a scalar register. Its changed value and word bound are
derived from the numeric input margin; it is not a function-valued payload.
Raw refinement covers aliases and source overwrite ordering. The existing
certificate validity theorems retain their own freshness preconditions.

One abstract source node access expands to seven dictionary requests. Exact
observed field meters are `7 * source.requests` requests and
`source.words + 448 * source.requests` scalar words: each actual field request
receives 64 words for bounded encoding, decoding and field/control work.
This identifies the constant-factor primitive normalization explicitly.
At most four source node accesses give at most 28 field requests and 2,048
scalar words. The complete word execution separately pays dictionary internals
and dispatch through the already proved request theorem.

## Cell map and shared fields

`PaperCellMapWord` uses `(tag 7, cell slot, field 7)` for the optional node
handle. Thus it shares the SAME dictionary without colliding with the seven
node fields. Read/write implement actual lookup and `CertificateCellMap.put`;
hit writes source then fresh exactly as `hitMap`, and pop implements both
erase and replacement branches of `popMap`. Numeric closure and exact meters
are derived. Map edits preserve node and member/owner/outer representations;
node edits preserve map and existing partition fields. No represented next
state is supplied as a composition premise.

## Complete means and remaining boundary

The actual fork/replacement/certificate-pop and map read/write/hit/pop clients
instantiate the retained-seed dictionary law. Their complete unnormalized
uniform word means are bounded by `16777216 * samples width`, giving constant
expectation after division by the positive sample count. This loose allowance
is a proof bound, not a runtime or latency measurement. Layouts and successive
costs may be correlated under ONE retained uniform affine seed. The mean is
unconditioned, for clients that cannot inspect hidden layout or timing.

Inputs include common represented logical contents/cursor, `2*bits+3 <= width`,
seven bounded field slots, bounded handles/labels/times/data and the required
counter margin. The node domain uses `old_record_count+28 < 2^(width-2)`;
the cell-map domain uses `old_record_count+2 < 2^(width-2)`. Outputs, heap/map
closure, counters and complete cost bounds are derived. Global finite-history
instantiation of those numeric margins remains open.

Full machine pop/split, recording/replay, remaining search/tree/graph/cache/
registration callers, simultaneous modeled space, corrected component costs,
ordinary BFS S05-S07 and final S08 retain their existing exits. In particular,
cohabitation of these local fields is not a verified full-machine composition.
Python/interpreter/compiler/ABI/packaging/host allocation remain outside scope.

Acceptance: [attempt 04](evidence/certificateword_04/result.json), strict compilation, exact full types/allowed axioms and fresh imported-kernel replay of 504 source-bound modules / 2,791 declarations, including 46 new declarations. First/final code-only freezes and intermediate source recovery are preserved. The six exact whole-claim closures are unchanged.
