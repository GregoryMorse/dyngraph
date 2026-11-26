# Regenerated runtime campaign and numerical revision

All timing workers completed on the authorized .111 server: 442 worker records,
443 raw files, 120 family runs and twelve configurations. Ten seeds and 400
updates were used for each workload; dedicated memory workers used three seeds.
The adversarial experiment repeats one deterministic 40-update sequence in ten
fresh processes. The measured nine-file source manifest matches the current
implementation, including the ordinary-BFS new-head repair.

Measurements used CPython 3.9.25, Linux 5.14 and an AMD EPYC 7513 server, with an
8 GB aggregate cgroup and no swap. The original driver failed only after every
timing worker finished: Python 3.9 does not support the analysis writer's
`Path.write_text(newline=...)` argument. Nothing was patched in the measured
program. The complete records were retrieved, hash checked and independently
analyzed under CPython 3.14.5 on Windows in a separate staging copy. All five
tables, raw summaries, adversarial records and independently reconstructed
workload reachability passed, then passed again after installation.

The complete previous campaign, its corresponding measured sources, manuscript
and tables are preserved in `R18_runtime_audit/previous_campaign.zip`. The new
original server records and source files are in `server_results.zip`. Derived
JSON, tables, logs, CPU metadata and scoped review receipts also travel with
the committed evidence. `restore_runtime_raw.py` restores missing raw files from
that local archive, verifies every hash, and refuses to overwrite different
records. It performs no network access or background retrieval.

## What the new measurements say

For the seven displayed non-path configurations, whole-workload core medians
range from 2.28 to 4.52 times the equivalent-state rebuild. Non-inert per-operation
median ratios range from 1.25 to 2.08; 23 of 24 stored confidence intervals lie
wholly above parity. These are different statistics over the stated workloads.
Path workload drift remains substantial: median reachable size 9.5 out of 300.
All 400 adversarial updates move exactly 1997 positions; median core time is
16.42 ms. Different hardware and Python versions prevent a controlled speedup
claim relative to the previous Windows campaign. The corrected ordinary-BFS
branch is outside the measured certificate path, whose AST is unchanged.

Every numerical paragraph and the experimental environment were rewritten
from `R18_new_performance_findings.json`. The categorical asymptotic
non-output-sensitivity inference was removed from the finite-measurement
paragraph; the measured unchanged-output replay work and the unchanged
reconvergence counterexample remain. No new asymptotic or optimality result
is inferred from the timings or selected-operation proxy.

The proposed manuscript compiled to 31 pages with no overfull or underfull
warnings. All seven changed pages 24–30 and the cover were visually reviewed.
Pages 1–23 and 31 are pixel-identical to the prior PDF. This is a scoped revision
review, not the final whole-PDF shipping, citation or submission audit.

The primary table checker now normalizes only CRLF versus LF when comparing
generated TeX. All other content remains exact. The real verifier is tested
on LF input tables against the native Windows emitter and on a deliberately
wrong numeric cell. This postprocessing-only change is outside the measured
source manifest and does not change or retime any observation. Actual Linux
CI and the final extracted-artifact audit remain outstanding.

## Boundaries

R18 is not closed. Large exhaustive-correctness receipts need current-source
reconciliation; source-shape equivalence of the unchanged certificate functions
is not a formal Python refinement. The primitive-tracer/source coverage,
mathematical closure, expected runtime and simultaneous RAM proofs, final
whole-source kernel check, CI, public pin, human referee and submission gates
remain open. Main inventory 7370 and the 112 original ledger rows are preserved.
