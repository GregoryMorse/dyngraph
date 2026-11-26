# Reply-driven client composition and deferred positions

Claim anchors: `LEX:thm:complexity`, `LEX:complexity:probability` and the
shared mathematical dictionary machinery for `LEX:prop:verify`.
[The bounded card](REQUEST_COMPOSITION_CARD.md) gives the exact exits.
This is pseudocode/word-RAM verification. Python, compiler, interpreter,
ABI, packaging and host-allocation proofs remain outside completion.

## Same program, actual replies and one retained seed

`PaperRequestProgram.Program` is well-founded proof syntax for a finite
word-key request client. A node specifies a get/put/erase, fixed scalar work
and its continuation as a function of the semantic response. This syntax,
the logical record lists and the cost meters are proof observations, not
runtime allocations. `meaning` computes final logical contents, answer,
cursor and scalar/request counts by following the logical responses.
Its record-list scans belong only to the specification.

`loop` has no logical-record argument. It invokes the actual verified
`PaperLinearDictionary.step`, passes its actual answer to the continuation,
and passes the actual new dictionary state and ghost meter in tail position.
It returns only the client result and final dictionary. No answer/state log
is retained. The fixed charge includes request dispatch and bounded encoding;
dictionary-internal hash/scalar/chain/resize work is counted in full.

`PaperRequestCorrect.loop_correct` proves the same execution has the computed
logical answer, final representation and cursor. Every reply-dependent
branch agrees across seeds representing the same logical state. Termination
follows from the well-founded request syntax, and concrete dictionary loops
reuse their previously checked termination.

`PaperRequestMean.loop_mean` derives

```
mean(actual complete word work)
  <= mean(old ghost meter)
     + samples * (computed scalar words + 262144 * (computed calls + 1)).
```

Here `mean` is the unnormalized uniform finite sum used by the accepted hash
development; dividing by the positive sample count gives the expectation.
The one uniform affine seed is retained, with no independence assumption on
successive costs or internal layouts. The logical starting records/program
and cursor are common to the seed family. The numeric domain is
`old_record_count + computed_calls < 2^(width-2)`, with `width>=2`.
Each subsequent count margin, cursor, load and model is derived. No desired
trace, next invariant, total expected-cost or scan-multiplicity premise is used.

`initialized_segment` supplies the starting family from the actual initialized
prefix and retains its seed and derived common cursor. Only the ghost meter
is reset. This is an unconditioned uniform mean, not a guarantee conditioned
on revealed timing or layout.

The generic result concerns its explicit operation semantics. An application
must justify its scalar annotations and correspondence to the source
pseudocode. It does not validate arbitrary uncharged computation in a client
callback. The concrete position instance below provides that justification
through exact refinement and equality with the existing source meters.

## Actual deferred position stage

`PaperPositionWordModel` represents the logical position map by bounded
tag-3 word keys and word-valued optional times. `edit_rep` proves exact
get/put/erase semantics and frames other addresses; no function is stored
as a word payload.

`PaperPositionWordProgram` executes suffix assignments in their source order
and then emitted-deletion clears. It derives the exact final field of
`PaperPositionOps.finish`, scalar words `16*suffix_length + 12*dead_length + 24`
and requests `suffix_length + dead_length`. Scalar annotations therefore
match the already checked source loops. The program also preserves every
bounded field with another tag. All encoding and concrete dictionary work
is charged by the same request execution and its retained-seed mean.

`PaperPositionWordGraph.actual_update_position` instantiates this program on
the actual `PaperLexCore.update` suffix and deletion stream. The old joint
invariant and derived new rooted order give bounded output membership and
valid position times. The existing exact source theorem gives both list
length/meter bounds in terms of the old remaining set. The SAME concrete
position stage therefore represents the actual graph update's position
field and has complete expected word work at most `1048576*(s+1)`.

The key domain, value width and record-count margin remain explicit numeric
hypotheses. They do not supply a cost bound or desired next graph. Their
global finite-history instantiation remains S01/S04 work. Other graph/tree/
recording/registration/cache callers and whole-algorithm space also remain
open; this theorem is one complete stage of the update.

## Audit provenance

The version-2 audit reuses an unchanged module only when the accepted parent
has matching source bytes, all three object hashes and an import-closed
unchanged dependency set. Its parent is the exact accepted `wordclients_06`
receipt, whose original source/type/axiom/kernel and earlier fresh-dependency
provenance are revalidated locally. The new driver is a separate frozen file;
the version-1 driver and all old receipts remain byte-identical.

Changed modules compile with the same strict flags and resource caps.
Every statement and axiom set is printed again, and fresh imported-kernel
replay includes the entire current closure and generated audit roots.
This is explicit cache reuse, not a claim that unchanged sources were all
recompiled in this attempt. First/final code-only source freezes and
intermediate changed sources preserve recoverability without object archives.

Acceptance: [attempt 04](evidence/requestcomposition_04/result.json), 479 modules / 2,624 declarations; 17 new declarations. All local card exits passed; no new whole-paper claim closure.
