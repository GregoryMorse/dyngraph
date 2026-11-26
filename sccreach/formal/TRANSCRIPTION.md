# Transcription of Algorithm 1 (`AddEdgeReachSCC`, printed lines 1-17) into `SccReach/Defs.lean`

Semantics: relational (`AddRun`, `PropRun`) because "remove some v from P" is a choice. All runs = upper bounds,
some run = lower bounds. No fuel parameter: termination/adequacy is a theorem about the relation (R21), not part of the
definition. Costs are accumulated in the relation (`Cost`: visits, scan, finds, union, diff, closure); frozen in R32.

| printed line | Lean |
|---|---|
| 1-3 loop (x = y) | `AddRun.loopNoRoot`, `AddRun.loopRoot` |
| 4-5 same SCC | `AddRun.same` |
| 6 no merge | `AddRun.noMerge` (starts `PropRun` with R = reach[yc] ∪ {yc}, P = {xc}, V = ∅) |
| 7-8 init C, R | `mergePhase` initial accumulator |
| 9-11 per candidate root | `mergeStep`, `mergeCands` (loop in increasing vertex order) |
| 12 store scc/reach | `State.setScc`, `State.setReach` in `mergePhase` |
| 13-14 P, V init | arguments `{xc}`, `∅` of `PropRun` |
| 15 remove some v from P | `PropRun.step` premise `v ∈ P` |
| 16 reach[v] ∪= R | `State.setReach v (reach v ∪ R)` |
| 17 add predecessors | `newPreds`; `Variant.literal` tests `z ∉ V` (as printed), `Variant.fixed` tests `find z ∉ V` (E04) |

Deviation recorded: the card's "fuel + adequacy" is replaced by the relational form; the Appendix A `add (5,3)`
comparison with the R03 output is deferred to R21 (where all runs are characterised, which subsumes a single
evaluation). `Variant.literal` has no root-visited test, so revisits are possible (E04); R22 proves the fixed variant
visits each root at most once.

# Transcription of Algorithm 2 (`RemoveEdgeReachSCC`, printed lines 1-25, p. 95)

`RemoveRun rv G O x y st st' c` (G = the graph after the removal; `O` = the oracle for `nuutilaReachSCC (subGraph S)`).
"Stuck" (no candidate at line 13 or 22) is the absence of any derivation. `RVariant`: `literal` (as printed), `min` (line 13
over `Q` with `subreach`, E01 only), `seedNew` (additionally `P` seeded with the new roots, E03), `fixed` (E01-E04).

| printed line | Lean |
|---|---|
| 1-3 self-loop | `RemoveRun.loopTrivial` (x root, `scc[x] = {x}`: `reach[x] \ {y}`), `RemoveRun.loopOther` |
| 4 `x_c, y_c` | `st.find x`, `st.find y` |
| 5 `x_c = y_c` | constructors `intact`, `split` (hypothesis `st.find x = st.find y`); `nosplit` is the else branch (18) |
| 6 `S <- scc[x_c]` | `sccOfX` |
| 7 `nuutilaReachSCC (subGraph S)` | `subRes O G st x` |
| 8 `|subscc| = 1: return` | `intact` (`roots.card = 1`) |
| 9 `R <- reach[x_c] + x_c` | `st.reach (st.find x) ∪ {st.find x}` in `split` |
| 10 unmerge, deletes | `unmerged` (`State.unmerge`, `State.deleteRoot`) |
| 11 `Q, P` | `Q = roots`; `P = ∅` as printed (`splitSeed`, `RVariant.literal`) |
| 12 while `Q != {}` | `RebuildRun` (`done`: `Q` empty) |
| 13 choose `v` | `rebuildCand` (literal: from `P = ∅`; repaired: from `Q`) |
| 14-16 | `rebuildStep` (`setScc`, `unionComp`, `setReach` with `extReach`, `c notin S` tested against the current `S`) |
| 17 `S, Q` | arguments `S \ comp v`, `Q \ {v}` of the next `RebuildRun` (the printed mutation of `S`) |
| 18-19 `P <- {x_c}; R <- reach[y_c] + y_c` | `nosplit` |
| 20 `V <- {}` | `∅` argument of `SubRun` |
| 21-22 | `SubRun` (`done`, `step` with the selection rule on the current `reach`) |
| 23 subtraction | `st.setReach v (st.reach v \ (R \ succReach G st v))` |
| 24 predecessors | `predsRem` (`literal`: vertex test `z notin V`; `fixed`: `lp.find(z) notin V`) |
| 25 `V` | `V ∪ {v}` |

Costs are accounted in the step relation with the same six counters; they are provisional until R32.

## Corrected Algorithm 2 (R26)

`RemoveRunFix = RemoveRun RVariant.fixed`; the corrections are exactly the differences between the `literal` and `fixed`
branches of `rebuildCand` (F1), `splitSeed` (F2/F3: `S0 = sccOfX st x` is read from the pre-state, the seed uses the external
predecessors of `S0`), `predsRem` (F4). F5 (line 22 by DFS reverse postorder) is the existence of a run that follows the
selection rule (`SubRun.step` premise): R28 proves that the selection rule always has a candidate and that the DFS order of
R18 realises it. Both adjacency lists are used (E11): `pred` in `predsRem`/`splitSeed`/`scanCount`, `succ` in `extReach`,
`succReach`, `scanSucc`.

Deviation from the card: the totality of `removeEdgeFix` is a theorem (run existence, R29) rather than a Lean function,
since the semantics is relational; the Appendix A evaluation and the comparison with the offline state are done in R39-R41
(APA-7), where the example is formalised in full.

- R31: the union-find structure (parent array, link, compress, reset, CState) lives in Proof/UnionFind.lean, not in Defs.lean; the abstract State.union/unmerge are untouched and related by abs_* simulation lemmas.

- R32: the `Cost` charges of Defs.lean were frozen against ref/cost.py (doc/COST_MODEL.md); helper definitions `sumOver`, `predFinds`,
  `mergeUnion`, `extComps`, `succUnion`, `closureCost`, `seedCost`, `Cost.total` were added, `oracleCost` removed. No relation was changed except in its cost.
