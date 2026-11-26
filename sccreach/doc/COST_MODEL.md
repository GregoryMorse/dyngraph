# Cost model (frozen in R32)

Every algorithm relation of `formal/SccReach/Defs.lean` carries a `Cost` (a record of six counters); the complexity
theorems of R33-R38 are statements about these counters. The instrumented reference `ref/cost.py` (R05) counts the same
quantities; `ref/crosscheck.py` and `formal/SccReach/Test/CostCheck.lean` compare the two on small instances.

## Units

| Counter | What is charged | Paper's phrase |
|---|---|---|
| `visits` | one per component visited by a propagation loop (Alg. 1 lines 14-17, Alg. 2 lines 21-25) and per rebuild step | "visited a maximum of one time", "two visits" (Sect. 4) |
| `scan` | adjacency entries read: `pred` lists of the members of the visited component, `succ` lists at lines 16 and 23, the `pred` lists of the old SCC in the seed of `P` | "visiting all predecessor nodes", O(m+n) traversals |
| `finds` | `lp.find` calls: one per scanned entry (only the entries passing the printed test `z not in scc[v] and z not in V` in printed Alg. 1), 2 per update (`find x`, `find y`), `|reach[y_c]|+1` for the merge candidates | "O(1) queries", "O(m alpha(n))" |
| `union` | elements touched by `A <- A u B`: `|B|` | "set union operations" |
| `diff` | elements touched by `reach[v] <- reach[v] \ (R \ U)`: `|R| + |reach[v]|` | "set subtraction operations" |
| `closure` | elements touched by building `subreach` bottom-up over the component DAG of the split SCC (`closureCost`): `|S|` plus `|reach[z]|+1` per sub-graph edge `w->z` leaving the component of `w` | "the time complexity of Nuutila's algorithm" |

Three further counters (X12-X13) are reported separately and are not part of `total`: `ufu` (union-find unions `lp.union` performed: one per merged root and per rebuilt component member), `unm` (elements reset by `lp.unmerge`) and `rops` (assignments to `reach` and deletions of roots, the number of reverse-index repairs, X13). The true union-find cost of a run is then not one unit per `find` but the nodes visited by the `finds + ufu` operations of the union-find with union by rank and path compression, at most `(3 alpha(n) + 5)` per operation amortized (`RUF.Run.total_cost`); `dynamic_uf_time` adds it to the unit bound. `dynamic_time_tau` states the bound when a set element costs `tau` instead of 1.

`Cost.total = scan + finds + union + diff + closure`; `visits` is reported separately (it is the quantity bounded by the
"one visit per root" lemma of the corrected algorithms and is exponential for the printed Algorithm 1, A1-5/COR-6).

## Where each unit is charged

* Algorithm 1: `AddRun.loopRoot` (union 1), `same` (finds 2), `noMerge` (finds 2, union `|reach[y_c] u {y_c}|`), `merge`
  (finds `2+|reach[y_c]|+1`, union `|reach[x_c] u {x_c}|` + `mergeUnion` (the unions of lines 10-11, per merged root
  `|scc|+|reach|+1`) + `|reach'[x_c] u {x_c}|` for the post-merge `R`), `PropRun.step` (visits 1, scan `scanCount`, finds
  `predFinds`, union `|R|`).
* Algorithm 2: `loopTrivial` (diff 1), `intact` (finds 2, closure), `split` (finds 2, closure, union `|reach[x_c] u {x_c}|`,
  `RebuildRun`, the seed scan `seedCost`, `SubRun`), `nosplit` (finds 2, union `|R|`), `RebuildRun.step` (visits 1, scan and
  finds `scanSucc`, union `|subreach[v]|` + `|reach[c]|+1` per distinct external component), `SubRun.step` (visits 1, scan
  and finds `scanCount + scanSucc`, union `succUnion` (one `|reach[c]|+1` per successor entry), diff `|R|+|reach[v]|`).

Unit costs are *elements touched*, not operations: with hash sets an operation on a set of size s costs about s, which is how the
paper's "n^2/4 set union operations" (COR-19) is read.

## What is abstracted

* Hashing and word size: a set operation costs the number of elements it touches; membership tests and single insertions are free.
* `lp.find` is one unit per call. The number of parent-pointer steps is not charged here: path compression is modelled by
  `UnionFind.compress` (R31) and the amortised bound enters only through the cited bound for union-find (E07, R36).
* `lp.union`, `lp.unmerge`, `scc.delete`, `reach.delete`, `setReach` and array writes cost nothing besides the elements charged above.
* Nuutila's algorithm is an oracle (`Oracle.Good`); its cost is `closureCost`, an explicit function of the sub-graph, not
  a bound on a particular implementation (R36 revisits the order of emission).
* Nondeterministic choices (`remove some v from P`) lead to different derivations; the theorems bound the cost of every one.
* The printed variants share the unit table; where a charge depends on the variant (`predFinds`, `seedCost`) the definition says so.

**Caveat on the oracle cost.** `closureCost` is the cost stipulated for Nuutila's algorithm on the split component, as the paper's analysis does; the machine of X07 is proved correct and halting, not bounded by it. The released loop is quadratic in the number of successor components of a hub (D11).

## Cross-check (R32)

`ref/crosscheck.py` runs the instrumented reference on two instances; `Test/CostCheck.lean` proves that every derivation of
the Lean relation on the same instance has exactly this cost (`insert01_cost` for both variants of Alg. 1, `delete01_cost`
for Alg. 2 with any variant and any oracle):

| Instance | visits | scan | finds | union | diff | closure |
|---|---|---|---|---|---|---|
| insert `0->1` into the empty graph, n = 2 | 1 | 0 | 2 | 2 | 0 | 0 |
| delete `0->1` afterwards | 1 | 0 | 2 | 1 | 2 | 0 |

(`evidence/R32/crosscheck.json`.) Changes of R32 against the earlier provisional charges: the merge branch now charges the
unions of lines 10-11 and the post-merge `R`; the printed Alg. 1 charges `find` only for the scanned entries that pass its test;
Algorithm 2 charges `closureCost` (also on the intact branch), `|reach[x_c] u {x_c}|` on the split branch, the seed scan, `|R|` on
the non-split branch, and per successor entry in `SubRun`; the provisional `oracleCost` (cubic) is removed.

## Theorems stated in this model

* R33 (`Complexity/Query.lean`): self-loops cost at most 1 and visit nothing; a query costs 2 with a root array.
* R34 (`Complexity/InsertUpper.lean`): every derivation of the corrected Algorithm 1 has `total <= 8 (m + n^2 + n)` and makes
  at most `m + n + 3` calls of `find` (`m` = edges after the update); with a cost of `F` per `find` the bound is
  `8 (m + n^2 + n) + F (m + n + 3)` (`addEdgeFix_cost_le_uf`).

## Selection at lines 13/22 (R36)

The choice of the vertex `v` (DFS order of the rebuild loop, sink-first selection of the subtraction loop) is free in the
model; `removeEdgeFix_cost_le` holds for every admissible choice. Bound: total <= 16 (n m + n^2 + n), `m` = edges after the
deletion; component visits <= 2n; with one root the call costs <= n + 2 (`removeEdgeFix_intact_cost_le`).

## Oracle and batch work (X18)

* `Nuutila.nuutilaC` counts the work of the repaired `nuutila_reach_scc` (E29): discovering a vertex 1, closing a root `2 |comp|`, a
  merge `pops + |l|^2 + |l|` sort/test charge plus the unions `|reach x| + |sccs x|` of the non-skipped entries. `nuutila_work_le`:
  at most `3 |S| + (3n+2) sum_{u in S} |adj u|`, so `3n + (3n+2) m`. The released loop (nested in the `while`) is `mergeLoopC_quadratic`:
  `r(r+1)/2` tests for `r` successor components. `Complexity.nuutilaOn` is this work on `G.subGraph S`.
* `MemoDFS.RunN` counts the memoised search `reachFrom`: one unit per loop iteration, the pushed neighbours on allocation, the
  size of the copied set. `RunN.cost_init`: at most `|lr| + n + (n+3) sum_x |nb x|`.
* `DecRunBC` (`Complexity/BatchCost.lean`): first loop `n + 3` per edge, rebuild block `nuutilaOn` + unmerge `1 + |scc z|` per rebuilt
  root + `1 + |comp| + |lw| + |rs| + |subreach|` per new root + `2n`, then the three loops (`Loops3C`: visited loop, `RunN`, subtraction
  pass `lv * (lr + n)`). Total `b(n+3) + 11n + 6n^2 + (4n+6) m`, `m` = edges after the removal; duplicates in the batch cost `n` each,
  so for distinct existing edges (`b <= m`) the bound is `O(nm + n^2)`.
* `IncRunBC` (`Complexity/IncBatchCost1..6.lean`): the repaired `do_inc_batch_reach_scc` (E28). First loop `n + 3` per edge; the
  condensation dict `condC` (edges of the condensation `<= m`, `incGin_edgeCount_le`); `nuutilaOn` on it; the merge loop `incMergeC`
  (one unit per iteration, `1 + |sccs[w]|` per absorbed member, `|subreach[v]|`, `1 + |sccs[z]|` per alive `z` in `subreach[v]`; the alive
  components are disjoint, `IM.scc_disj`, so one iteration is `<= 1 + 6n`); for `fullrebuild=False` the seeds/`subgnodes` and the three
  closing loops (`IncLoops3C`, `3n + (n+4)m + 2n^2`, as for the decremental batch). The single-pair shortcut is `IncRunC` (`2m + 2n^2 + 9n + 6`).
  `IncRunBC.cost_le`: `b(3n+7) + 8n^2 + 10n + 7 + (4n+10) m`, `m` = edges after the batch, for every iteration order of the sets.
  The released merge loop also did `reach[v] |= reach[z]` (cubic on a path, redundant); it is dropped in the repaired code.
* Offline reference (`Complexity/OfflineCost.lean`): recomputing the state from scratch with the repaired Nuutila machine,
  `offline_cost_le`: `nuutilaOn (G) + (n+1) <= 4n + 1 + (3n+2) m`, state valid by `offlineOf_inv`.
