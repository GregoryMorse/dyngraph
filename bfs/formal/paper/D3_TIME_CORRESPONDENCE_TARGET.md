# Completed D3 time-correspondence exit

Accepted in [timeclausesfinal 08](TIME_CLAUSES_ACCEPTED.json): 685 modules /
3,374 statements / 21 new results, with fresh source/types/allowed-axiom/
imported-kernel acceptance on Lean 4.35.0-rc3.
[Exact progress](TIME_CLAUSES_PROGRESS.md), [claim mapping](TIME_CLAUSES_EXIT_REVIEW.md).
D3 and S04.expectation are complete; [D4 space](D4_SPACE_TARGET.md) is next.
The specification below records the completed target, not an open exit.

Existing obligations: S01.model, S03.maintenance and S04.expectation.
Claim anchors: `LEX:thm:correct`, `LEX:thm:complexity`,
`LEX:complexity:probability`, `LEX:lem:noop`, registration and mixed sequences.
This is D3 deliverable 4, not a new major obligation or backend task.

Entry evidence includes the complete initialized numeric-domain composition.
No Safe, initializer margin, old phase expectation or primitive hashing law
needs to be rebuilt. Do not postpone this time exit merely because S04.space
remains open; keep the certificate-space clause separate.

1. **Exact pseudocode/API correspondence.** The manuscript now explicitly
   combines registration, pre-edit status, graph edit and maintenance; reuse
   `PaperGrowingStored.arc_same` and the accepted all-case guards. Resolve the
   remaining phase presentation: the manuscript sketches tree edits during
   replay, whereas the verified source computes the suffix and performs a
   deferred first-hit tree pass. Prove the needed mathematical phase/output
   correspondence using the accepted first-hit/core results, or correct the
   manuscript sketch to describe that verified phasing and reconcile its proof.
   Do not turn this into Python syntax, interpreter behavior or concrete allocation.
2. **Literal time clauses.** Freeze exact active, inert, registration-block and
   initialized-history target statements before proofs. Normalize the SAME
   source step budgets: active `s+edited outgoing/incoming degree mass`, with
   `s>=1` absorbing constants; inert constant; nonempty k-registration block
   linear in k; initialization/global bounds in n+m via actual row/degree
   identities. Expected costs remain unconditioned over the one retained seed.
   No desired cost bound, next invariant, visit count or fresh-layout assumption.
3. **Closure evidence.** Display the input/word/dictionary model and exact
   per-call versus history quantifiers next to those statements. Audit their
   required closure with the unchanged source/type/allowed-axiom/imported-kernel
   route. Close only obligations actually established; certificate/model space,
   corrected components, ordinary BFS and final S08 keep their own exits.

Use at most six submissions per unchanged approach, source-bound review before
seven, existing resource safeguards, verified diagnostic retirement and BFS-only
commits. No push, CI dispatch or new lower-level implementation gate.
