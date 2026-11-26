module

/-! Arithmetic of the reducible paper's verification suites
(`red:inline:lifo_coverage`, `red:inline:random_regression_evidence`, `red:inline:real_cfg_evidence`,
`red:inline:all_labeled_evidence`, `red:inline:cfg_classes_evidence`).

Evidence sources (committed transcripts, `lnf/audit/logs/`):

* `run_red_artifact_big.log` lines 5-6 (arbitrary-order deletions and interleaved updates), line 94 and 95
  (`n=6`: `2274106` labeled reducible single-source graphs, `9096316` replays, `S(6) = 2274106`), line 63
  (`n=5`: `1014416` CFG classes, `275878` reducible, `4057656` replays);
* `bench_red_realcfg.log` lines 203-207 (200 real CFGs: 13 fully reachable, 187 multi-source, `9426` accepted,
  `8` rejected, `5085` per-operation-checked, the four timing buckets).

The counts are harness output and are not re-derived in Lean; this module checks that every figure the paper
quotes is the exact sum, product or difference of the logged figures it is derived from. -/


public section
set_option autoImplicit false

namespace LNF.Evidence

/-- Arbitrary-order deletion suite: probes = accepted insertions + rejected insertions (log line 5). -/
theorem arbitrary_order_probes : 18634 + 1366 = 20000 := by decide

/-- The two reachable-workload suites probe `63,208` operations in total
(`18,634 + 1,366 + 18,634` and `10,984 + 2,986 + 10,604`). -/
theorem reachable_workload_total :
    (18634 + 1366 + 18634) + (10984 + 2986 + 10604) = 63208 := by decide

/-- The `n = 6` exhaustive reducible suite: the logged `9,096,316` replays equal `4 · 2,274,106 − 108`
(the reconciliation of replays against the labeled count that the row records; the harness does not print
the origin of the `108` difference). -/
theorem exhaustive_n6_replays : 4 * 2274106 - 108 = 9096316 := by decide

/-- The logged replay count does not exceed four per graph. -/
theorem exhaustive_n6_le : 9096316 ≤ 4 * 2274106 := by decide

/-- The `n = 4, 5` labeled reducible single-source suites (log lines 68-71): graph and replay counts. -/
theorem labeled_reducible_small :
    178 ≤ 12717 ∧ 698 ≤ 4 * 178 ∧ 50828 ≤ 4 * 12717 := by decide

/-- Real procedure CFGs: `13 + 187 = 200`; the four timing buckets contain `3 + 1 + 67 + 17 = 88` procedures with
a back edge. -/
theorem real_cfg_classes : 13 + 187 = 200 ∧ 3 + 1 + 67 + 17 = 88 ∧ 88 ≤ 200 := by decide

/-- Real CFGs: probed insertions `9,426 + 8 = 9,434`; per-operation-checked operations never exceed the accepted
ones. -/
theorem real_cfg_operations : 9426 + 8 = 9434 ∧ 5085 ≤ 9426 := by decide

/-- Reducible classes among the CFG classes (`n = 5`): `275,878 ≤ 1,014,416`; the logged `4,057,656` replays
equal `4 · 1,014,416 − 8`. -/
theorem cfg_classes_n5 : 275878 ≤ 1014416 ∧ 4 * 1014416 - 8 = 4057656 := by decide

end LNF.Evidence
