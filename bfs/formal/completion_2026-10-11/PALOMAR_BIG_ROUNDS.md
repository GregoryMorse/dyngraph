# Dynamic BFS and LexBFS: six remaining completion rounds

User authorization: 2026-10-13. New active goal: complete both corrected papers
for Palomar submission with all of their mathematical claims Lean verified.
This schedule groups the existing gates; it does not reset proof attempts,
replace the claim ledger, or weaken an unclosed obligation.

## Entry evidence

The saved PLANNING_HANDOFF.json reports checkpoint 6791, 2228 modules,
R01–R04 passed, R05 in progress, and 112 itemized scope rows. These are
inventory and saved status, not a fresh whole-source verification. The last
fresh whole-source audit is checkpoint 6103. Whole-paper verification,
physical Python refinement, simultaneous peak space, and expected whole-update
time are explicitly false. Inspect current sources and job state before work.
The local WordHashEraseState compilation and prepared checkpoint-6808 audit
are candidates, not registered remote evidence or a completed R05 gate.

## Six large rounds

| Round | Existing gates | Required result and exit evidence |
|---|---|---|
| B1: Complete the actual dictionary | R05–R07 | Same-bank erase and dense slot reuse, arbitrary mixed histories, capacity migration and its accounting, actual hash computation and valid probabilistic assumptions. Derive preservation from old reachable states; no assumed future validity. Register checked source/type/axiom/kernel receipts for every gate. |
| B2: Compose the efficient updater | R08–R09 | Instantiate every reachable maintainer operation with concrete banks, including structured payloads and None writes; connect the actual controller, efficient fringe reconstruction and stored state to the verified functional update. Complete execution trace semantics. No scanning-reference/cheap-helper gap or unsupported-call admission remains. |
| B3: Close work, space and expectation | R10–R12 | Account for the entire execution, including setup, field access, loops, allocation, packing, resizing, cleanup and retirement. Bound simultaneous RAM at every microstate, including migration buffers and frames. Lift actual work to the expected bound with an explicit dynamic-history probability argument. Match manuscript quantifiers and representation assumptions. |
| B4: Close the LexBFS paper | R13–R14 | Exact theorem bridges close all LexBFS correctness, complexity, verifier, component and projection claims. Dependency tracing shows that correctness and cost apply to the same efficient algorithm. Reconcile every owned LexBFS mathematical claim with its exact printed Lean type. |
| B5: Close the corrected dynamic BFS paper | R15–R17 | Close insertion, deletion, mixed histories, query guarantees, cost and space for the algorithm actually specified in the corrected manuscript. First test the economical verified-LexBFS projection route; disclose changed tie/stability/storage behavior. Any retained legacy algorithm requires its own proof. Prove the general numbering-cost family; finite examples alone do not close it. |
| B6: Reconcile and reproduce both submissions | R18–R20 | Final theorem-by-theorem manuscript reconciliation; regenerate all affected runtime tables if implementation changes; revise interpretation accordingly. Fresh whole-source build and axiom/kernel audit on Lean 4.35.0-rc3, followed by clean exact-final-commit GitHub reproduction. Produce pinned source/proof artifacts and reviewable Palomar submission packages. |

Dependencies: B1 → B2 → B3 → B4; B5 uses B2–B4 and the checked BFS bridge.
B6 requires B4 and B5. Independent ready work may proceed without claiming
that an earlier gate passed. Six rounds are an execution structure, not a
promise that unresolved mathematics will fit a fixed amount of compute.

## Instructions for each execution turn

1. Read this schedule, the short current handoff, the active original gate
   card, and only its relevant claim rows. Existing gate cards and exact claim
   targets remain authoritative. Resolve conflicting stale status against
   registered receipts, preserving history.
2. State the single endpoint theorem, exact assumptions, source algorithm,
   and manuscript clause being closed. Locate checked results discharging
   each premise. An invariant in a structure field is not an instantiation.
3. Prefer composition and reuse over new interpreters. Edit the smallest
   necessary source/proof and run targeted guarded compilation. Continue
   substantive work across turns; do not end a big round at a helper milestone.
4. Preserve the existing focused-attempt counts. R05 currently has four
   attempts used and an explicit architecture review allowing six total.
   Other original cards retain their recorded review thresholds. At a
   threshold, record the smallest obstruction and perform a focused
   architecture review; do not silently reset attempts or automatically pause
   the goal. Ordinary elaboration repairs are recorded honestly.
5. Retrieve remote progressed sources, logs and hashes before handoff.
   Register only terminal passed audits with source identity, full printed
   types and preserved admission/axiom checks. Incremental audits do not
   replace B6's fresh whole-source audit.
6. Update the original JSON/CSV claim and round ledgers, plus the short
   handoff. For each turn record: big round/original gate, claims closed,
   exact endpoint type, evidence paths and hashes, remaining premises,
   obstruction, and next endpoint. State unchanged claims explicitly when
   only a dependency was checked. Never use declaration count as coverage.

## Resource and scope rules

Use leanprover/lean4:v4.35.0-rc3. Local verification always uses
lnf/formal/tools/memory_exec.py, one job at a time, without bypassing limits.
Move intensive work to the authorized .78/.111 servers with enforced aggregate
Lean memory at most 8 GB, isolated workspaces and frequent retrieval. Never
research on .79/.80. The local 2 GB preference is not a completion criterion;
do not spend proof rounds tuning it. Preserve unrelated repository work.

No extra agents are authorized by this schedule. Model/reasoning settings are
not changed by this file. The economic execution preference remains medium
for established cards and focused higher-effort review for genuine obstructions.

## Completion and submission language

Both corrected manuscripts must have an exhaustive claim-to-type ledger.
All owned mathematical claims must have checked proofs and exact statement
bridges, with representation and probability assumptions stated honestly.
No sorry, unchecked axiom, circular correctness contract, omitted operation,
or uninstantiated output invariant may stand in for a required proof.

Runtime measurements, novelty, citations, open conjectures and human referee
judgments have separate evidence categories; do not invent Lean proofs of
those facts. A paper's RAM algorithm proof does not verify CPython or machine
latency. If either manuscript claims the shipped implementation is formally
verified, discharge its refinement obligation or correct that claim explicitly.

Keep whole_paper_verified false until all required mathematical rows and final
verification gates pass. Prepare submission artifacts, but this goal does not
authorize sending messages to editors or making the actual submission.
Palomar-specific format requirements must be checked against the venue's
identified current instructions before final packaging; do not assume a venue
identity from the name alone.

## First endpoint

Resume B1 at R05 without resetting attempts: inspect the locally compiled
WordHashEraseState candidate and prepared remote audit, register it only if
its fresh remote checks pass, then finish actual dense compaction preserving
the SAME bank representation and map erasure. This candidate closes a
dependency, not the complete compaction or full-paper claim.
