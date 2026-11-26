# Completion boundary for both BFS papers

Author's scope clarification, 2026-11-16. The machine-readable decision is
[PAPER_TASK_BOUNDARY.json](../../PAPER_TASK_BOUNDARY.json); the original eight
rounds and 17 obligations remain in [the plan](../../COMPLETION_PLAN.md).

The object of verification is the corrected papers' mathematics and pseudocode:
concepts, correctness, maintained invariants, termination, and stated time and
space in an explicit standard computational model. Existing implementation
proofs are supporting results. Their existence creates no additional paper
obligation. A scope correction proves no theorem.

## Selected abstraction boundary

Use word-RAM pseudocode with bounded scalar and array/record-field operations,
linked lists with handles, indexed finite maps, and the explicit mathematical
dictionary probability/cost law. Distinguish its primitive operations from
variable-work procedures. A tree edit that scans children is a procedure whose
scan must be charged. It cannot be called an atomic constant-time tree edit.

The existing `PaperPointerModel`/`PaperPointerOps` results justify linked-list
operations. `PaperGraphRead`, `PaperFirstHit`, `PaperTreeHeads`,
`PaperBoundaryProgram`, `PaperActiveGraph` and `PaperAllEntry` provide costed
source procedures and same-result/client-volume results. Their statements
must be reconciled with the selected primitive semantics: a `Result.words`
annotation alone is not an execution-cost theorem. Every omitted traversal,
reset, copied list, initialization or record operation still needs payment.

The existing dictionary and request-mean results provide a proved instance of
the standard operation law, subject to their explicit domains. Use them where
they discharge the selected law. It is not necessary to encode every remaining
pseudocode field into that particular tagged dictionary/native layout. If a
different ADT presentation is selected, prove or instantiate the law for it;
do not merely assume the algorithm's desired total expected cost.

The required bridge is between the paper pseudocode and a charged trace of its
actual mathematical operations. Branches must follow the values those
operations return. The same execution must have the proved result, invariants,
termination and operation counts. Existing correctness beside an unrelated
cheap procedure does not establish this bridge.

## Requirements retained and details that do not create gates

| Paper requirement | Proof still required | Additional detail not required merely because it exists |
| --- | --- | --- |
| S01.model | Exact primitive semantics, word/address convention, justified dictionary law and paper correspondence | Encoding every field/tag/address into a second concrete store |
| S02.correct/termination | Correct output, all boundary cases and residue entrants, maintained invariants and terminating initialized histories | Python conformance, compiler/ABI execution or interpreter semantics |
| S03.cost/maintenance | Actual loop/scan multiplicities, indexed-list operations, grouping, scratch initialization/reset, mathematical reclamation and same-update trace | Re-proving every caller's full concrete table/cursor/native post-state when an adequate primitive law is available |
| S04.expectation | Same-trace expected bound, seed/client dependence, load/resizing and exact per-update/amortized quantifiers | Rebuilding an already justified hashing implementation or requiring fresh independent layouts |
| S04.space | Simultaneous live, detached, scratch and migration records covered by the chosen paper model; reclamation/reuse and finite addresses | CPython allocation, host garbage collection, ABI banks or compiler-generated stack layout |
| S05-S07 | Corrected ordinary BFS pseudocode, invariants, termination, actual corrected charge, space and queries | Python prototype or packaging verification |
| S08 | Every literal mathematical claim reconciled with checked statements; fresh required-source build/types/axioms/kernel acceptance | Proving excluded implementation layers or satisfying unrelated projects' gates |

## Mathematical packet specifications

Current status is in the task boundary and delivery queue; completed packets
must not be reopened. These refine existing D1-D4; they add no major obligation. Each has the existing
six-submission limit per unchanged approach and requires a substantive strategy
review after six failures. Freeze the exact target before starting a proof.

1. **D1: finish operation-trace coverage.** Start with the accepted source
   correctness/client-count chain. For first-hit suffix replay, execute sparse
   pivot marks, actual outgoing-row iteration and the accepted first-hit row.
   Derive row-entry invariants from rooted order/settled levels. Prove mark/hit
   support and perform a charged reset on the touched keys; no free full-prefix
   initialization. Reconcile head correction and boundary trim/fill with their
   existing costed procedures and exact iteration bounds. Output: same-result
   trace theorem with complete primitive counts and explicit remaining domains.
2. **D2: active-update expectation.** Compose cut/fringe, correction, resume,
   rank/position/tree/boundary/cache work on the same state. Substitute actual
   suffix and degree multiplicities into the justified dictionary law. Output:
   the literal active expected-time theorem under its stated quantifiers, not
   just a count of unit dictionary requests.
3. **D3: all entries and histories.** Reuse initialized growing correctness.
   Compose registration, inert/active cases and graph edits. Derive the
   claimed individual and sequence bounds with seed/conditioning assumptions
   explicit. Output: complete initialized-history time statements with no
   supplied desired next invariant or terminating run.
4. **D4: model domains and space.** Derive finite word/address domains and the
   simultaneous storage covered by the manuscript. Establish reclamation/reuse
   in the selected mathematical representation; do not count inaccessible but
   still retained records as free. Output: exact model-space and domain
   theorems, rather than a host allocator or every-backend-microstate theorem.

Corrected component discovery/registry/rebuilding accounting, ordinary BFS
S05-S07 and S08 keep their separate exits. The refuted original affected-set
and component-rebuilding assertions stay refuted; prove the corrected claims.

## Preserved evidence and drafts

Entry acceptance is `firsthitjoin_03`: 605 source-bound modules and 3,204
declarations, with seven separately registered whole-claim closures. No accepted
Lean source, theorem type, axiom/kernel receipt, original claim or closure is
changed by this decision. Whole-paper verification remains open.

At this decision's entry, `PaperFirstHitSuffixSource.lean`,
`PaperFirstHitSuffixState.lean` and `PaperFirstHitSuffixFlags.lean` were
unverified drafts. Their original bytes are retained in the first suffixmean
source freeze. They are now freshly verified supporting inputs of
`SUFFIX_MEAN_ACCEPTED.json`, which composes existing dictionary clients for
the full suffix and paid reset. Promotion is hash-checked in the task boundary.
This reuse creates no requirement to encode every other caller in that layout;
the full update's remaining expected-cost and domain exits stay explicit.

Before adding a lower representation layer, record: the named paper claim or
necessary dependency, the exact mathematical fact missing, the primitive law
available, and why it cannot discharge that fact. Prefer the shortest proof at
the selected boundary. Do not weaken algorithmic obligations to shorten it.

## Application to the active whole-call space proof

The author's 2026-11-17 correction applies to the active work card, not just
future tasks. The frozen whole-call conclusion remains required; the chosen
`PaperWholeSpaceOwned` field layout is a supporting realization. Its existence
does not require implementing every member/outer/fork operation a second time.
The strategy review's proposed field-by-field mutation work is optional unless
it is shown necessary for a named paper claim and the existing primitive laws
cannot establish the missing fact.

Use the existing list-operation and dictionary laws for field access and local
edits. Where those laws do not yet establish space, prove their mathematical
footprint: records created, retained and released, and temporary overlap. Then
derive the algorithm's actual occupied-key counts, recursive frames and scratch
lifetimes and compose them on the same initialized execution. This does not
permit assuming those counts, a next invariant or a total-space budget.

The next acceptance root still includes every initialization, registration,
inert and active phase covered by the certificate-space claim. A proof for
fringe alone is a dependency, not whole-call completion. No runtime allocation,
compiler, ABI or Python conformance theorem is part of this exit.
