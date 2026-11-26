# Computed grouping, refinement and advancement

Necessary dependencies of `LEX:thm:complexity`,
`LEX:complexity:probability` and `LEX:prop:verify`, under the existing
[grouping card](GROUPING_WORD_CARD.md). The targets are the actual
`PaperRecordingGroups.collect` / `group` and
`PaperRecordingStep.refine` / `advance` source procedures. Their existing
mathematical outputs are retained; this is no new completion requirement.

## Scratch and the standard computational model

Owner collection reads actual member-owner entries and constructs the pair
list. Grouping executes a dictionary read/write for each bucket head. A head
is an optional bounded numeric index, never a function or a whole list stored
in a word. The tag-8 head fields are disjoint from existing machine fields.

Bucket members live in a local indexed RAM region. Each record consists of a
vertex word, an optional-next flag and a next-index word. Functional heaps
give the mathematical semantics of direct indexed field access, as in the
existing pointer model; they do not assert constant-time execution of Lean
functions. Each actual record construction, read, list cons and record release
receives a fixed scalar allowance. The new record is written at the next
local index. Its actual old head is its next pointer. Freshness and strict
pointer decrease are derived from those writes and preserved through them.

`Chain` connects executed head indices and local records to logical buckets.
Actual walks stop at the empty head and are bounded by the derived local
counter. Their output and exact scalar count follow from the constructed
chains; neither a desired bucket nor a visit bound is assumed. Stable group
order comes from reversing the computed key list once; each bucket is
traversed once. The existing grouping mass theorem charges the total bucket
length to the actual input pair count.

Before accumulation the program clears precisely the input's head keys,
allowing repeated keys and arbitrary old scratch contents. After emission it
clears those same keys again and explicitly releases each local record.
Both resets traverse the input and pay every erase. Release traverses the
computed local counter and pays every freed record. There is no hidden
whole-universe scratch initialization or unit-cost bulk cleanup.

## The composed source procedures

The grouping program derives the exact stable source group list and
preserves all non-scratch machine fields. Owner collection and the old
partition invariant derive the source-cell and vertex bounds of collected
pairs. Stable grouping then derives the bounds, number and hit mass of its
computed groups. Those actual groups instantiate the accepted machine loop.

`PaperRefineWord.refine` executes collection, grouping and that loop in order.
`advance` first executes machine pop and passes its returned registers into
the computed-group refinement. Intermediate and final joint representations,
numeric closure and exact source states/registers are derived. Old source
arguments retain their existing semantic caller obligations. No caller
supplies a correct next state, terminating execution or cheap request trace.

For n input pairs, or N input neighbors, conservative complete allowances are:

| Procedure | Scalar words | Dictionary requests |
| --- | --- | --- |
| grouping | `8192*(n+1)` | `8*(n+1)` |
| refinement | `65536*(N+1)` | `256*(N+1)` |
| pop plus refinement | `131072*(N+1)` | `512*(N+1)` |

These allowances include scratch work and are derived from executed loops.
They are deliberately loose bounds, not benchmark or latency measurements.
The SAME programs instantiate the checked retained-seed dictionary law.
Unnormalized uniform means are at most `4194304*(n+1)*samples width`,
`134217728*(N+1)*samples width`, and
`268435456*(N+1)*samples width`, respectively. Costs/layouts may be
correlated under one retained affine seed. No resampling, independent-call
premise or subtraction of prefix upper bounds is used.

## Explicit boundary

Tag 8 requires `2*bits+4 <= width`; previous machine clients require only
three tag bits and are reused under the resulting weaker inequality.
Source cells, vertices and time are bounded, `7 < 2^bits`, and the old joint
representation is supplied. Refinement's certificate margin is
`old_next+2*N+2 < 2^bits`; advancement uses `old_next+2*N+4 < 2^bits`.
The input slot margin covers `old_slot+N+1`. Grouping's local node count is
the input pair count, below `2^bits`. The expected bounds additionally use
the stated old-record/request margin below `2^(width-2)`, common represented
logical contents and a common cursor. Output invariants are derived.

Global finite-history word/address/record margins and whole-algorithm
simultaneous modeled storage remain open. Local record-count/release results
do not establish total peak space. Full recording/replay, remaining higher
callers, exact whole-client expectations, corrected component accounting,
ordinary BFS S05-S07 and final S08 retain their existing exits. Python,
interpreter, compiler, ABI, packaging and host allocation are outside scope.
