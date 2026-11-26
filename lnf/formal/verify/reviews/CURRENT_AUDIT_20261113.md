# Independent LNF closure audit — 2026-11-13

**Verdict:** substantial mathematical development is present and the principal targets checked in
this review pass. I would not yet sign off either manuscript as a fully verified, finished package.
There are reproducible audit failures, a clipped algorithm in the irreducible PDF, incomplete new
experiment packaging, and two proof-composition questions to close explicitly. These findings do
not justify restarting DFS or declaring the whole mathematics blocked.

This review concerns the current **working tree**, including the local Opus/Sonnet work, at Git
HEAD `2c995c3814a27d1e9f0bd4614e271b9ff9283591`. There were 133 pre-existing dirty LNF-related
paths in the initial status inventory. None was reset, overwritten, staged or committed by this
audit. No server agent was resumed, no checkpoint/source/cache was fetched, and no full remote
proof job was launched. No additional source merge is needed for the tree reviewed here.

The approved scope is mathematical concepts, cleaned pseudocode correctness, invariants,
termination, and time/space bounds under the stated computational model. Python/interpreter/ABI
refinement remains outside that formal-verification scope. The code and experiments were
separately reviewed and tested as empirical artifacts. The standalone dominator project was not
reopened; the LNF-specific dominance dependencies remain appropriate.

## Current state and successful checks

| Paper | Mathematical rows marked verified | Evidence checked | Authorized runtime exclusions |
|---|---:|---:|---:|
| Reducible | 66 | 7 | 3 |
| Irreducible | 100 | 8 | 2 |

The inventory has 186 rows. Removal of the old irreducible deletion collector row is explained by
the manuscript restructuring, not an unexplained disappearance of an outstanding claim.
`verify/inventory.py --check --require-complete all` passes; this is a disposition/inventory
check, **not a fresh kernel completion certificate**.

- The current dependency scan finds **1,956 Lean sources** and **13,092 parsed audit selectors**.
  No checked source exceeds 10,000 physical lines; the largest has 6,597. The admission scan finds
  no executable `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`
  or `debug.skipKernelTC` in that closure.
  All 10,902 root names of the previous full report remain registered; fresh axiom-set equality
  for that whole set remains part of the final audit.
- The exact pin and compiler were observed: Lean **4.35.0-rc3**, commit
  `470d5ce1400764999581fd26d5d72b00d990b0f4`.
- The guarded serial verifier passed the five principal targets `DfsSystem`,
  `MaintenanceTheorems`, `CollapseMain`, `DriverFinal`, and `Phase1Cost`: **449 modules**, all
  through exact source/dependency/artifact cache identity checks. This was cache validation,
  not 449 fresh compilations. The two new evidence modules also passed the guarded target route.
- A **fresh elaborated axiom audit of 19 selected roots** passed. The fifteen mathematical roots
  use only `propext`, `Classical.choice`, `Quot.sound`; the four arithmetic evidence roots use
  no axioms. The roots include both reachable DFS backend contracts, reducible insertion/deletion
  correctness, `collapse_main`, both irreducible driver invariant theorems and both paper bounds.
- A further 144-module target closure for SGL conversion, Steensgaard recursion, reduced-Havlak
  cost and refined Havlak passed (143 cached, one compiled). Its six principal axiom roots passed
  freshly, including `sgl_conversion_main`, `steen_sound`/`steen_complete`/`steen_entries`,
  `reduced_havlak_total` and `refined_reducible`. The direct SGL and converter are proved against
  a shared specification, with existence of the converter run constructed; this is substantive
  progress beyond the old stalled simulation approach. The independent SGL semantic probe also
  passed 100 seeded reachable graphs (seed 13). These remain focused checks, not the full audit.
- I inspected the main theorem hypotheses and program definitions, the finite-carrier tie,
  instrumented costs, state-word count, manuscript algorithms and complexity statements. The
  former arbitrary `scan` and DFS-clock assumptions have been substantially addressed. There is
  genuine composed mathematics here, rather than just growth in helper/root counts.
- Fresh current-code tests passed: all four default seeded ordered/interleaved suites for the
  reducible/irreducible variants; every fixed-vertex digraph at n=2 and n=3 (46 and 1,952 replays,
  both variants); all 16 model-boundary regressions; all 10 seeded corruptions detected.
- A fresh independent marking-collapse/Wei cross-check passed **1,030 graphs**: all labeled
  graphs through n=3 and 100 seeded graphs for each n=4..8. This is additional evidence, not a
  rerun of the archived 266,066-graph certificate or a formal equivalence proof.
- Corpus-independent isolated copies of **both declared artifact manifests** imported and
  replayed n=2 successfully. The irreducible manifest also passed the negative checks. No missing
  core dominator import was found after the project separation. Real-CFG corpora and the multi-hour
  exhaustive tiers were not rerun.
- Existing PDFs were read, text-extracted and sampled visually: 35 reducible pages, 52
  irreducible pages. The ten visually reviewed pages were reducible 1/12/13 and irreducible
  1/14/15/16/36/46/47. The irreducible PDF also received an all-page text-boundary scan.

All local verification used the existing guarded runner, sequentially. The largest observed
guarded process-tree commitment was about **0.70 GB**, during the selected axiom audit. No local
full-root rebuild or memory-limit bypass was attempted. Lean source hashes stayed unchanged
between the initial and final source inspections.

## Findings and required closure

### A1 — High: the current full verification route cannot pass as written

1. `LNF/AuditPart02.lean:6553`, `:6554`, `:6556` contain multiple names on one `#print axioms`
   command. For example:

   ```lean
   #print axioms LNF.Evidence.ordered_suite_operations interleaved_suite_operations fuzz_battery self_loop_free_classes
   ```

   Lean prints the first name, then exits 1 with `unexpected identifier; expected command`.
   This was reproduced freshly in an isolated import of `IrreducibleSuites`; it is not a RAM
   failure. The layout regex silently excludes those malformed lines from its selector count.
2. Six claim rows cite unregistered/malformed roots. `LNF.Irreducible.CandSet` is unregistered
   in three rows; three evidence rows store whole space-separated name lists as single roots.
   See `audit_20261113/snapshot_summary.json`. Split the lists into qualified names, register
   `CandSet`, and validate root syntax at registration time.
3. `tools/test_audit_layout.py` fails: its fixed expectation is 12,340 roots, current parsed
   count 13,092. Replace the stale constant with checked receipt/preservation assertions; retain
   missing/duplicate/custom-axiom rejection and add malformed-selector rejection.
4. The full checker's theorem-name scanner pops a namespace on every `end`, including section
   ends. Its current static extraction yields **734 unmatched names**. An independent,
   section-aware diagnostic still identifies **485 candidate registration gaps** among 11,269
   plain theorem declarations. These are registration/parser issues, not 485 unproved theorems.
   The complete name/path/line list is retained. Examples include `clg_succ_succ` and
   `msortCmp_succ_succ` in `ItemizedCost.lean` and helpers in `DfsInsertionAdequacy.lean`.
   Validate actual Lean-qualified names, fix section/namespace tracking, and register every
   required theorem without discarding existing selectors or coverage requirements.
5. The serial full-build route's recursive scan includes the frozen baseline's module-header audit
   wrappers, whose imports are incompatible with the active legacy library. This is already
   identified in `MODULE_MIGRATION_PLAN.md`. Resolve the active-build versus frozen-evidence
   policy explicitly; preserve historical source bytes, hashes and root evidence. Do not delete
   frozen evidence or silently skip active theorem roots to make the build pass.

The latest full receipt is still **2026-10-22, 1,686 sources / 10,902 roots**.
`LNF/AUDIT_SPLIT.json` truthfully has `compiled_after_split: false`. This receipt cannot certify
the current tree. A green repository source-line-limit check or enumeration CI is not an LNF
kernel audit; no dedicated LNF kernel workflow was found in the current workflow directory.

### A2 — High: the irreducible PDF loses the deletion-side Phase 4

In `irreducibleloopnestingforest.pdf`, Algorithm 4 on **PDF page 15** extends below the physical
page. Its insertion-side text reaches the footer, and the deletion-side lines **40–47** are
outside the page. Page 16 starts Section 4, not a continuation of the algorithm.

This was visually confirmed and measured: the page is 612×792 points; line 40 starts near
y=818, and the final guard extends to y=967. The editable TeX contains the steps. Split the
algorithm into properly linked continued parts, or use a breakable presentation, then rebuild
and visually inspect the complete listing. A successful LaTeX exit is insufficient.
`audit_20261113/pdf_clipping.json` retains the text and bounding boxes. The temporary page image
used for visual inspection is removed after review; the PDF hash is retained in `pdf_results.json`.

### A3 — High proof-coverage question: close the structural cost-bound instantiation

The conditional, instrumented cost theorems themselves passed the selected axiom audit.
The remaining question is the claimed **closed form for every actual update**, not the validity
of those conditional Lean theorems.

- `RecordSize.recSize_le` bounds records of the **canonical static collapse** `KK C verts O`.
  `ScanFreeDriver.exists_bound` only proves a finite observation list has some upper bound.
  `IncCostI`/`DecCostI` use bounds on records observed in **intermediate mutable states**.
  I did not find a registered theorem connecting these transient observations to the manuscript's
  `R_max <= n*m`. Applying the static space theorem alone does not establish that link.
- `Phase1Cost.inc_paper_bound_n:135` and `dec_paper_bound_n:147` require `1 <= Rm` plus the
  pre/post record-size bounds. The manuscript's `prop:worst` does not give that restriction for
  every general-path update; it also says delegation is optional. Supply the zero-record
  general-path case or define a positive bound convention and handle m=0 explicitly.
- The Phase-1 proof paragraph charges two O(n) walks for each symptomatic record but calls the
  result O(n²+R_max). The direct estimate is O(n²+n*R_max). The existing overall bound can absorb
  it when R_max>=1, so this is a charging-text correction, not a counterexample to the final formula.

Opus should first identify any existing theorem that discharges these points. Otherwise prove
the reachable-record/edge-support invariant, derive a structural observation bound (with an
explicit pre/post edge-count convention), and compose an unconditional update corollary. Do
not replace the requested polynomial bound with an arbitrary existential parameter or hide
these premises behind a verified status. No counterexample to the underlying algorithm was
constructed by this audit.

### A4 — Medium proof-coverage question: expose the concrete-backend composition root

`DriverFinal.inc_driver_invariantsI:31` / `dec_driver_invariantsI:44` assume `P3Set` and
`IncBackend` / `DecBackend` over `NConf Nat`. The DFS system establishes backend laws over a
finite `Jungle` carrier; `ConfigTie` supplies a static finite-carrier representation, and
`BackendReexec`/`BackendReexecStack` prove substantive execution facts. These are appropriate
ingredients, but I did not locate a composed root constructing the irreducible driver's
post-configuration and backend premise from the actual DFS output on that carrier.

Provide the registered composition theorem, or add the representation/transport wrapper and
compose it with driver correctness. This does not call for redoing DFS, checking CPython, or
expanding the approved scope. It makes the concrete-backend instantiation claimed by the
manuscript and ledger explicit rather than relying on parallel interfaces with matching names.

### A5 — Medium: new experiment evidence is missing from the declared artifact

The irreducible README/log provenance cites three new transcripts, but
`make_lnf_artifact_irred.py` does not package them:

- `audit/logs/check_wei_collapse.log`;
- `audit/logs/count_irred_suites.log`;
- `audit/logs/bench_dense_churn.log`.

`check_wei_collapse.py` is packaged; `count_irred_suites.py` is not. The one-command runner also
does not invoke the new Wei/counting/dense-churn reproductions, despite its “every number” claim.
Add the missing transcripts, driver and reproduction commands, preserving full/quick tier
distinctions. Existing isolated-manifest smoke tests passed; this finding is incomplete evidence
coverage, not a failed LNF correctness replay.

The paper explicitly discloses that the Python driver retains the older tail while the formal
development proves the cleaned pseudocode. That is an authorized, real scope distinction. It
does **not** formally verify Python or empirically benchmark the new driver. Keep historical
measurements honestly scoped; if claiming experiments on the cleaned algorithm, implement/test
that version and record fresh provenance. Formal interpreter verification is not required.

### A6 — Medium for publication, low for mathematics: finish the release state

- `MODULE_MIGRATION_PLAN.md` remains planned/unstarted. Legacy proofs are temporarily allowed,
  but the standing rule forbids publication/Palomar readiness until the checked migration passes.
  This is separate from mathematical correctness; do not bulk-add headers or relabel old receipts.
- `STATUS.md` / `PROGRESS.md` still describe October. `FIXES.md` says I1/I4/I13–I16 are unapplied
  even though the current TeX and `STATEMENT_REVIEW_M14b.md` show the rewrite. Update the current
  index, retaining dated historical notes. Do not repeat already applied manuscript changes.
- Several current prose commands still use the former `lnf_audit/` location; current scripts are
  in `lnf/audit/`. Correct live instructions while retaining frozen historical logs/manifests.
- The final report's command list places bare `run_audit_parts.py` and `verify/check.py` commands
  after one guarded command. These tools launch Lean; local invocations must each be under
  `memory_exec.py`. A Linux server/CI route needs its own checked aggregate cap and platform-
  compatible adapter. Do not copy the unwrapped local commands as a safe execution recipe.
- Preserve and commit the local proof/manuscript decisions coherently; do not infer that a Git
  HEAD alone captures the uncommitted work audited here. Manuscripts remain in the paper folder.

## Acceptance and handoff

Follow `OPUS_CLOSURE_HANDOFF_20261113.md`. The next work is audit/closure repair and explicit
composition, not an open-ended restart of the formalization. Final acceptance needs current
source/claim/manuscript hashes, all required selectors elaborated exactly once with permitted
axioms, correct dispositions, and passing original completion gates. Run full verification on
appropriately bounded authorized resources when the user starts that final job; never run the
known oversized root repeatedly under the local guard or resume the paused research Goal.

The companion evidence directory contains the source-hash snapshot, checks/diagnostics, selected
axiom output, code-suite output, manifest hashes and clipping evidence. It is a **review receipt**,
not a replacement `verification_report.json`. Temporary manifest copies, scratch audit commands
and other renderings created only for this review are removed after evidence preservation;
the retained findings/hashes/log summaries remain self-contained.
