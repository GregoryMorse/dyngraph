module

/-! Arithmetic of the irreducible paper's random suites and cost-family tables
(`irred:inline:real_random_evidence`, `irred:inline:replay_evidence`, `irred:inline:cost_family_evidence`,
`irred:inline:view_evidence`).

Evidence sources (committed transcripts, `lnf/audit/logs/`):

* `count_irred_suites.log` (new, `lnf/audit/count_irred_suites.py`): the operation counts of the two random
  suites, `20000 + 20000 = 40000` (arbitrary-order deletions) and `13502 + 11408 = 24910` (interleaved);
* `run_irred_artifact_big.log` lines 18, 100-121 (cost families), 125 (views), 130 (dominators), 154-160
  (multi-source fuzz), 267 (real CFGs); `run_irred_artifact_quick_check.log` lines 22, 101, 232.

The counts are harness output; this module checks the closed forms of the deterministic columns of the two cost
families and the sums the paper quotes.  Timings (`ms`) are machine-dependent measurements and are not
Lean-checked. -/


public section
set_option autoImplicit false

namespace LNF.Evidence

/-- Arbitrary-order deletion suite: `20,000` insertions and `20,000` deletions. -/
theorem ordered_suite_operations : 20000 + 20000 = 40000 := by decide

/-- Interleaved suite: `13,502` insertions and `11,408` deletions. -/
theorem interleaved_suite_operations : 13502 + 11408 = 24910 := by decide

/-- Multi-source fuzz battery: four kinds of `8/8` suites make `32/32`, and `2 · 2 · 8 = 32`. -/
theorem fuzz_battery : 8 + 8 + 8 + 8 = 32 ∧ 2 * 2 * 8 = 32 := by decide

/-- Self-loop-free CFG classes at `n = 5` are a subset of all `1,014,416` classes. -/
theorem self_loop_free_classes : 32404 ≤ 1014416 ∧ 8773 ≤ 32404 := by decide

/-- Real CFGs (frozen 80-file sample): per-operation-checked operations are among the `4,196` insertions. -/
theorem real_cfg_sample : 1685 ≤ 4196 := by decide

/-- Record-churn family (`k, n, m, R before, R after`; log lines 102-109, paper table): `n = 3k + 1`,
`m = k² + 4k + 1`, `R before = k³`, `R after = 2k`. -/
def churnRows : List (Nat × Nat × Nat × Nat × Nat) :=
  [(10, 31, 141, 1000, 20), (20, 61, 481, 8000, 40), (30, 91, 1021, 27000, 60),
   (40, 121, 1761, 64000, 80), (60, 181, 3841, 216000, 120)]

theorem churn_family_closed_form :
    churnRows.all (fun r => r.2.1 == 3 * r.1 + 1 && r.2.2.1 == r.1 * r.1 + 4 * r.1 + 1 &&
      r.2.2.2.1 == r.1 * r.1 * r.1 && r.2.2.2.2 == 2 * r.1) = true := by decide

/-- Rescan family (`p = q, n, m, R before, R after, examinations`; log lines 111-116, paper table):
`n = 2p + 5`, `m = 4p + 6`, `R before = p`, `R after = 2p`, `examinations = p · p`. -/
def rescanRows : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(20, 45, 86, 20, 40, 400), (40, 85, 166, 40, 80, 1600), (80, 165, 326, 80, 160, 6400),
   (160, 325, 646, 160, 320, 25600), (320, 645, 1286, 320, 640, 102400)]

theorem rescan_family_closed_form :
    rescanRows.all (fun r => r.2.1 == 2 * r.1 + 5 && r.2.2.1 == 4 * r.1 + 6 && r.2.2.2.1 == r.1 &&
      r.2.2.2.2.1 == 2 * r.1 && r.2.2.2.2.2 == r.1 * r.1) = true := by decide

/-- Default-tier view figures: `5,250` states, `3,079` irreducible-bearing, `1,523` DFS-dependent. -/
theorem default_tier_views : 1523 ≤ 3079 ∧ 3079 ≤ 5250 := by decide

/-- Candidate-scan ablation (`run_irred_artifact_big.log` lines 164-167, paper Section 5 table): means in tenths of a
microsecond, `(n, hints off, hints on)`; the paper's ratio column is the rounded quotient. -/
def ablationRows : List (Nat × Nat × Nat × Nat) :=
  [(400, 3057, 231, 13), (1600, 12635, 210, 60), (6400, 48714, 341, 143), (25600, 227509, 191, 1191)]

theorem ablation_ratio_column :
    ablationRows.all (fun r => (2 * r.2.1 + r.2.2.1) / (2 * r.2.2.1) == r.2.2.2) = true := by decide

/-- The ratio grows with `n` and exceeds three orders of magnitude at `n = 25,600`. -/
theorem ablation_ratio_grows : 13 < 60 ∧ 60 < 143 ∧ 143 < 1191 ∧ 1000 ≤ 1191 := by decide

/-- Record-churn timings (`log` lines 102-109; hundredths of a millisecond, `(k, update, recompute)`):
the update exceeds recomputation at every `k` and the quotient (rounded down) grows with `k`, as the paper's
text states. -/
def churnTimes : List (Nat × Nat × Nat) :=
  [(10, 60, 10), (20, 270, 20), (30, 800, 40), (40, 1810, 80), (60, 7050, 160)]

theorem churn_update_slower : churnTimes.all (fun r => r.2.2 < r.2.1) = true := by decide

theorem churn_gap_grows : churnTimes.map (fun r => r.2.1 / r.2.2) = [6, 13, 20, 22, 44] := by decide

/-- Rescan timings `(p, examinations, update in hundredths of a millisecond)` (`log` lines 111-116):
examinations are exactly `p · p` and the update time increases with `p`. -/
def rescanTimes : List (Nat × Nat × Nat) :=
  [(20, 400, 12), (40, 1600, 29), (80, 6400, 87), (160, 25600, 314), (320, 102400, 1131)]

theorem rescan_examinations_pq : rescanTimes.all (fun r => r.2.1 == r.1 * r.1) = true := by decide

theorem rescan_time_increasing : rescanTimes.map (fun r => r.2.2) = [12, 29, 87, 314, 1131] ∧
    12 < 29 ∧ 29 < 87 ∧ 87 < 314 ∧ 314 < 1131 := by decide

/-- Dense random churn (`bench_dense_churn.log`, `n = 400`, `m = 3n`, three seeds; tenths of a microsecond):
mean insertion `33815`, deletion `42734`, recomputation `28660`.  Both update kinds are slower than recomputation,
and the paper's rounded figures are `3.4`, `4.3` and `2.9` ms. -/
theorem dense_churn_loses :
    28660 < 33815 ∧ 28660 < 42734 ∧ (33815 + 500) / 10000 = 3 ∧ (33815 + 500) / 1000 % 10 = 4 ∧
      (42734 + 500) / 1000 = 43 ∧ (28660 + 500) / 1000 = 29 := by decide

/-- Ramalingam's quadratic family (`run_irred_artifact_big.log` lines 173-176; milliseconds): total insertion times
`400`, `2929`, `25706`, `205286`, quoted as `0.40/2.9/25.7/205` s. -/
theorem ramalingam_totals_rounded :
    (2929 + 50) / 100 = 29 ∧ (25706 + 50) / 100 = 257 ∧ (205286 + 500) / 1000 = 205 ∧ 400 / 10 = 40 := by decide

/-- Oracle cross-check (`check_wei_collapse.log`): every labeled digraph on `n ≤ 4` vertices, `2^(n²)` per `n`, and
`50,000` seeded digraphs for each `n = 5, …, 8`. -/
theorem wei_crosscheck_counts :
    2 ^ 1 + 2 ^ 4 + 2 ^ 9 + 2 ^ 16 = 66066 ∧ 66066 + 4 * 50000 = 266066 := by decide

end LNF.Evidence
