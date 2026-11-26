# Measured Python fringe counts / (16s+8e)

Selected primitive operations traced in the ORIGINAL Python lex_cert.fringe_at.

16*s+8*e, the bound for the separate normalized Lean fringe charge.

Descriptive cross-model normalization, not theorem tightness or expected runtime.

Unweighted median of per-call ratios; even samples use the mean of the central pair.

The numerator counts selected Python primitives only. Container allocations are reported separately and excluded from it; these ratios are not latency measurements.

| Configuration | Calls | Min | Median | Max |
|---|---:|---:|---:|---:|
| ALL | 21,704 | 0.375000 | 0.663434 | 0.791361 |
| er-sparse-n100 | 1,549 | 0.375000 | 0.677861 | 0.766949 |
| er-sparse-n300 | 1,701 | 0.375000 | 0.682237 | 0.757644 |
| er-sparse-n1000 | 1,656 | 0.377647 | 0.685973 | 0.750436 |
| er-dense-n100 | 1,997 | 0.437500 | 0.570740 | 0.718379 |
| er-dense-n300 | 2,020 | 0.446429 | 0.580893 | 0.718196 |
| er-dense-n1000 | 2,045 | 0.443396 | 0.582653 | 0.717713 |
| path-n300 | 372 | 0.375000 | 0.557605 | 0.789527 |
| star-n300 | 2,662 | 0.376488 | 0.736915 | 0.790597 |
| layers-n300 | 2,424 | 0.546233 | 0.714262 | 0.754808 |
| ktree-init-n300 | 2,020 | 0.437500 | 0.682186 | 0.768100 |
| interval-init-n300 | 2,013 | 0.437500 | 0.638886 | 0.663370 |
| disc-n300 | 1,205 | 0.375000 | 0.686968 | 0.758000 |
| adversarial-path-n2000 | 40 | 0.791319 | 0.791340 | 0.791361 |

The source records, counter formulas and compressed per-configuration records were
checked before computing these summaries. No production code, original timing
record, or runtime table was changed. All 21,704 denominators are positive.

The 40 adversarial-path-n2000 calls alternate one fixed shortcut on one deterministic path. fam_path ignores its seed argument, so additional ordinary seeds would repeat the same workload; these are not 40 independent graph samples.
