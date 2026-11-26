# Relabelled adversarial path: untimed fringe counters

n = 2000; 40 shortcut toggles per representation.

Selected Python primitives only; allocations are separately reported and excluded. No latency measurement or asymptotic proof. Relabelings are isomorphic representations of one deterministic graph family, not independent graph samples. The 40 identity calls repeat existing evidence; only the relabelled calls are additional.

Root 1 fixed; Python Random(seed) shuffles labels 2..n. Vertex dictionary is in numerical order. The structural shortcut from the second to the last path vertex alternates add/delete. Each run starts fresh.

The denominator is the separate Lean normalized charge 16s+8e; its
units differ from the selected Python numerator. Ratios do not measure
tightness of the Lean coefficients for Python.

| Representation | Calls | Min | Median | Max |
|---|---:|---:|---:|---:|
| identity | 40 | 0.791319 | 0.791340 | 0.791361 |
| relabel-seed-0 | 40 | 0.791319 | 0.791340 | 0.791361 |
| relabel-seed-1 | 40 | 0.791319 | 0.791340 | 0.791361 |
| relabel-seed-2 | 40 | 0.791319 | 0.791340 | 0.791361 |
| relabel-seed-3 | 40 | 0.791319 | 0.791340 | 0.791361 |
| relabel-seed-4 | 40 | 0.791319 | 0.791340 | 0.791361 |
| relabel-seed-5 | 40 | 0.791319 | 0.791340 | 0.791361 |
| relabel-seed-6 | 40 | 0.791319 | 0.791340 | 0.791361 |
| relabel-seed-7 | 40 | 0.791319 | 0.791340 | 0.791361 |
| relabel-seed-8 | 40 | 0.791319 | 0.791340 | 0.791361 |
| relabel-seed-9 | 40 | 0.791319 | 0.791340 | 0.791361 |

Every update passed the existing full state validator and moved n-3 or
n-2 positions. Every call satisfied visits <= s+2e and the selected
Python primitive envelope <= 12s+10e. The identity run reproduced all
previously recorded counter fields. Complete path labelings and per-call
records accompany this table. The original 21,704-call campaign and
all original runtime tables remain unchanged.

All tested relabelings produced the same counter vector at each update
as the identity run. This supports label robustness on this family; it
adds no new structural workload or independent latency evidence.
