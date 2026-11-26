# Mathematical completion plan for both BFS papers

Updated 2026-11-09 to apply the author's explicit scope correction.
This plan and [PAPER_PROOF_SCOPE.json](PAPER_PROOF_SCOPE.json) govern completion.
The [task boundary](PAPER_TASK_BOUNDARY.json), clarified on 2026-11-16,
controls the active queue and the choice of proof detail. In particular,
finishing a concrete encoding of every pseudocode field is not an additional
exit. Existing lower-level results remain available supporting material.
This applies to active D4 space work too: use justified record/list/dictionary
footprint laws and prove the actual algorithm's occupancy and lifetime facts.
A particular owned-store implementation is supporting material, not a new exit.
The previous C01-C10/CPU-controller decomposition is historical supporting work,
not a prerequisite chain for the paper proofs. Its original bytes and evidence
remain recoverable from the frozen prior-ledger revision in the scope file.

The corrected ordinary BFS paper was prioritized and has a fresh
503-module, 1,243-statement kernel receipt under Lean 4.35.0-rc3.
The [ordinary BFS work ledger](formal/ordinary/WORK.md) records how its
claims map to that receipt.

The [LexBFS active-search task](formal/paper/WHOLE_SPACE_ACTIVE_SEARCH_TASK.json)
and [round review](formal/paper/WHOLE_SPACE_STRATEGY_REVIEW_161.md)
are historical proof checkpoints. The [complete fresh replay](formal/paper/evidence/fresh_replay_166/receipt.json)
and [claim map](formal/paper/LEXBFS_CLAIMS.md) record the accepted result.
The [completion ledger](COMPLETION_LEDGER.json) gives the current status of
all 17 mathematical obligations; publication gates remain separate.

The [LexBFS claim map](formal/paper/LEXBFS_CLAIMS.md) connects the stated
claims, definitions and algorithm phases to the fresh replay roots and
itemizes the remaining statement comparisons.

The [Palomar packaging gates](PALOMAR_PACKAGING.md) identify the source
layout and comparison requirements for the two paper artifacts.

The target is the mathematical concepts, corrected pseudocode, invariants,
termination and stated time/space bounds of `bfs_paper/dynlexbfs.tex` and
`bfs_paper/arxiv_2604_12370_revision/dynamicbfs.tex`. The published v1 affected-set
bound is refuted; proving the corrected claim does not prove that original.

Python syntax/interpreter behavior, ABI, compiler-generated code, host-language
packaging and concrete runtime allocation require separate authorization.
Existing proofs at those levels may be reused when useful; they do not create
new completion requirements. The pseudocode must still describe the paper's
algorithm. A correct but scanning reference cannot inherit an efficient bound.

## Computational model and genuine complexity obligations

S01 must state the exact costed graph/list/pointer pseudocode model, finite
word/address convention and operation laws. Standard bounded-word operations
and field access may have unit cost. Scans, grouping, copies, reindexing,
initialization, temporary-state cleanup and mathematical reclamation must pay
for their actual work. Prove representation invariants and any claimed constant
scan multiplicities. No unit-cost arbitrary-precision operations or hidden scans.

The standard dictionary model permitted by the manuscript may be used with its
operation-level law and mathematical justification explicit. State the random
choices, client/seed dependence, load/resizing policy and per-operation versus
amortized quantifiers. Prove the expected-time lift for the same pseudocode
trace. Counting unit dictionary calls alone does not prove expected time.
Do not impose a stronger adversary than the paper, silently narrow its claim,
or assume the desired suffix bound as a dictionary/representation contract.

Space counts the mathematical records/words covered by the actual paper claim,
including any modeled transient storage that claim covers. Prove certificate
size separately from broader workspace claims. The extra historical claim about
all ABI banks and concrete runtime microstates is not a manuscript prerequisite.

## Eight delivery rounds

These are finite acceptance packages, not promises of eight model turns. All
17 obligation IDs have explicit paper claim references and exits in the scope
JSON. The ledger retains all 112 original rows and their prior proof evidence;
correcting scope closes no mathematical assertion.

| Round | Deliverable | Depends on |
| --- | --- | --- |
| S01 | Paper concepts and explicit computational model | none |
| S02 | LexBFS pseudocode correctness, invariants and termination | S01 |
| S03 | Complete LexBFS operation accounting | S01, S02 |
| S04 | LexBFS expected time and model-level space | S03 |
| S05 | Corrected ordinary BFS state, initialization and insertion | S01 |
| S06 | Ordinary BFS deletion and mixed histories | S05 |
| S07 | Corrected ordinary BFS complexity, space and queries | S05, S06 |
| S08 | Exact claim reconciliation and final Lean acceptance | S02, S04, S06, S07 |

### S01: Paper concepts and explicit computational model

- **S01.model**: Define the mathematical state, pseudocode transitions, costed operations, word/pointer assumptions, dictionary law, space measure and exact paper-to-model correspondence. No CPU/interpreter/ABI bridge is required. Claim anchors: LEX:thm:correct, LEX:thm:complexity, BFS:revised:accounting.
- **S01.concepts**: Reconcile the paper definitions and semantic side results against their existing checked statements; instantiate all graph/root/order/coverage and output-interface hypotheses. Claim anchors: LEX:thm:replay, LEX:thm:instability, BFS:01.

### S02: LexBFS pseudocode correctness, invariants and termination

- **S02.correct**: Prove the pseudocode update returns precisely the paper order, certificate event history, reachable BFS tree, levels and boundaries. Cover all four boundary cases, residue entrants, registration, inert and non-inert cases. Claim anchors: LEX:thm:correct, LEX:lem:correction, LEX:lem:aux.
- **S02.termination**: Derive well-founded measures for every loop/recursion and preservation from initialization through arbitrary finite valid edit sequences; do not assume a terminating call or a correct next state. Claim anchors: LEX:thm:correct, LEX:extra:mixed_sequences.
- **S02.interfaces**: Prove the mathematical verifier, projection, component-update and output-interface clauses actually asserted in the manuscript, including their stated preconditions. Claim anchors: LEX:prop:verify, LEX:prop:proj, LEX:extra:component_updates.

### S03: Complete LexBFS operation accounting

- **S03.cost**: For the same costed pseudocode, prove all non-dictionary work and dictionary-request multiplicities are bounded by the exact suffix/degree expression. Compose reconstructed fringe with the actual resumed update; no scanning reference may inherit the efficient bound. Claim anchors: LEX:lem:fringe, LEX:lem:events, LEX:thm:complexity.
- **S03.maintenance**: Discharge mathematical list/handle/index operations, live-record allocation/reuse, reclamation, registration, cache walks, seeding, boundary correction and scratch reset. Prove any scans/copies/repeated visits are paid for; no host-runtime allocation proof. Claim anchors: LEX:extra:child_index, LEX:extra:cache, LEX:extra:reclamation, LEX:extra:registration, LEX:extra:setup.

### S04: LexBFS expected time and model-level space

- **S04.expectation**: Derive the expected active, inert, registration-block and global bounds from the same operation trace and the explicit standard dictionary model. State seed/client/conditioning, load and per-call versus amortized quantifiers; prove or instantiate the required mathematical law. A deterministic unit-dictionary count alone is not the expected-time theorem. Claim anchors: LEX:thm:complexity, LEX:complexity:probability.
- **S04.space**: Prove exactly the manuscript certificate/model-record space bound at all specified times, paying for modeled detached/recycled records and required scratch or migration storage. Do not turn this into a CPython allocator, ABI-bank or garbage-collector theorem. Claim anchors: LEX:lem:size, LEX:complexity:certificate_space.

### S05: Corrected ordinary BFS state, initialization and insertion

- **S05.state**: Formalize the corrected Appendix state and initializer: parent/children/distances, numbering/inverse, boundaries, parent-index tie policy and reachability. Derive the initial joint invariant. Claim anchors: BFS:14, BFS:18, BFS:19, BFS:20.
- **S05.insertion**: Prove the insertion pseudocode is defined, terminates and preserves the full invariant and claimed unaffected state, including new/unreachable endpoints and the corrected level access. Claim anchors: BFS:11, BFS:21, BFS:22, BFS:23, BFS:24, BFS:25, BFS:revised:level_access.

### S06: Ordinary BFS deletion and mixed histories

- **S06.deletion**: Prove deletion guards, candidate completeness, prescan, ordered/layered repair, reattachment, stopping and reverse cleanup. Handle replacements inside the old subtree and remove precisely newly unreachable vertices; supply a termination measure. Claim anchors: BFS:12, BFS:13, BFS:26, BFS:27, BFS:28, BFS:29, BFS:30.
- **S06.histories**: Compose insertion/deletion from actual mathematical initialization through arbitrary valid mixed histories, retaining the complete invariant, earliest-parent rule and stated locality. Claim anchors: BFS:18, BFS:19, BFS:20, BFS:37.

### S07: Corrected ordinary BFS complexity, space and queries

- **S07.cost**. Derive the static O(n+m) traversal charge and the corrected O(1+P+C+Q+X+L+B+H) update charge from actual pseudocode multiplicities. Cover constant work per skipped block and explicit depth assignment, including the numbering witness for unchanged-parent vertices. Preserve the v1 counterexample. The historical stronger statements BFS:15, BFS:32 and BFS:33 are recorded separately. Current anchors are BFS:08, BFS:16, BFS:revised:accounting and BFS:revised:numbering_witness.
- **S07.space_queries**: Prove the stated mathematical storage and query/path-output bounds and remaining examples/witnesses. These concern the pseudocode state and graph interface, not Python prototype conformance. Claim anchors: BFS:14, BFS:17, BFS:34, BFS:35, BFS:revised:numbering_witness.

### S08: Exact claim reconciliation and final Lean acceptance

- **S08.reconcile**: Every asserted mathematical claim must match a checked declaration, exact model, hypotheses and quantifiers; definitions have explicit interpretations. Keep conjectures unproved and refuted originals separate from corrected claims. A helper or removed implementation requirement does not close a claim. Claim anchors: LEX:thm:correct, LEX:thm:complexity, BFS:revised:accounting.
- **S08.kernel**: Freshly build the required mathematical source/dependency closure under leanprover/lean4:v4.35.0-rc3; check all statement types, allowed axioms and kernel evidence with unchanged resource and source-size safeguards. No Python/compiler/ABI proof prerequisite; release/CI/referee logistics are a separate track. Claim anchors: LEX:thm:correct, LEX:thm:complexity, BFS:revised:accounting.

## Instructions for each major proof task

Before helpers, record the named paper claims or necessary dependency, selected
pseudocode definition, precise target statement, model and hypotheses, invariant,
termination measure, cost/space measure, exact missing proof and acceptance test.
Do not substitute an abstract procedure with its correctness or complexity in
its premises. Use the least implementation detail needed to establish that task.
No compiler/interpreter/ABI requirement follows from an existing lower layer.

Apply a minimality check before extending a representation: name the mathematical
fact still missing, the existing standard primitive law, and why proving the
pseudocode against that law would not suffice. Prefer a costed ADT trace with
proved output, invariants, termination and actual operation multiplicities.
Its primitive laws must be explicit and justified, and its composed bound must
be proved. Neither a second concrete dictionary implementation nor a second
encoding of pointer/record fields is required just to obtain this trace.
Finite-word and mathematical storage arguments still apply to the selected
model. An extensional map is a specification of stored data, not permission to
evaluate a chain of closures or scan a list at unit cost.

Select directly useful existing semantic, indexed-list, certificate, cost and
probability results. Model selection must compare the paper pseudocode with the
actual definitions and distinguish scanning specifications from charged programs.
Do not count a neighboring cheap component as an efficient composed update.

Allow at most six submissions on an unchanged approach. On the sixth failure,
record the exact endpoint and cause, then change the proof strategy. Do not add
general implementation layers, weaken statements, tune away resource limits or
repeat an unchanged card. Commit accepted BFS-only work and precise evidence.

Compile changed sources and necessary dependencies while developing; obtain fresh
source/type/axiom/kernel evidence for the final mathematical closure. Keep Lean
4.35.0-rc3, source-size limits and the guarded runner. Existing receipts keep
original meanings and hashes. A scope change is not a theorem or a fresh pass.

## Completion and publication are distinct

Mathematical completion requires coverage of every asserted proved mathematical
claim in both corrected papers and S08's exact source/statement/axiom/kernel
acceptance. Definitions must match; open conjectures remain unproved. Prior
complete flags and component counts are evidence to reconcile, not percentages.

Manuscript editing, experiments when executable performance changes, reproducible
CI, public artifact pins, human referee review and submission logistics remain a
separate publication track. They do not authorize Python or compiler verification
or redefine the mathematical proof target. Scope maintenance starts no solver,
resumes no remote research agent and changes no existing pause state.
