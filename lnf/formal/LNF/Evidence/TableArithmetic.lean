module

/-! Arithmetic of the correctness-suite table (`irred:inline:replay_evidence`,
`irred:inline:dominator_procedure`, `red:inline:all_labeled_evidence`,
`red:inline:cfg_classes_evidence`).

Evidence source: `lnf_audit/logs/run_irred_artifact_big.log` (the transcript printed by
`lnf_audit/exhaustive_small.py`, `exhaustive_noniso.py`, `verify_driver.py`).  The per-`n` counts are
harness output (not re-derived in Lean); this module checks that the paper's table totals are the
exact sums of the logged per-`n` figures and that the labeled universes have the claimed sizes.

* labeled digraphs `n = 2,3,4`: `2^(n²)` = 16, 512, 65,536 (log lines 11-13), total 66,064;
* labeled replays 46 + 1,952 + 261,560 = 263,558;
* CFG classes 8 + 136 + 6,752 + 1,014,416 = 1,021,312 (log lines 19-42);
* CFG replays 24 + 530 + 26,986 + 4,057,656 = 4,085,196;
* dominator operations 4,811 insertions + 3,823 deletions = 8,634 (log line 130);
* reducible classes 8, 116, 3,896, 275,878 appear as the log's parenthesized counts. -/


public section
set_option autoImplicit false

namespace LNF.Evidence

theorem labeled_universe : 2 ^ (2 * 2) = 16 ∧ 2 ^ (3 * 3) = 512 ∧ 2 ^ (4 * 4) = 65536 ∧
    16 + 512 + 65536 = 66064 := by decide

theorem labeled_replays : 46 + 1952 + 261560 = 263558 := by decide

theorem cfg_classes : 8 + 136 + 6752 + 1014416 = 1021312 := by decide

theorem cfg_replays : 24 + 530 + 26986 + 4057656 = 4085196 := by decide

theorem dominator_ops : 4811 + 3823 = 8634 := by decide

theorem reducible_le_classes : 8 ≤ 8 ∧ 116 ≤ 136 ∧ 3896 ≤ 6752 ∧ 275878 ≤ 1014416 := by decide

end LNF.Evidence
