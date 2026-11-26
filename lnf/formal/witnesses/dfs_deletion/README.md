# dfs.py deletion: empirical probes (2026-10-23, scratch evidence, not proofs)

- `recursive_vs_iterative_diff.py N`: runs `delHybridDFSRecursive` and `delHybridDFS` on N random graphs
  (n <= 14, one random tree-edge deletion each): 18,051 cases, both yield a valid DFS numbering
  (dense stamps, nested tree intervals, tree edges are graph edges, no forward-cross edge) and
  identical `dfs_int` and tree. The two texts differ in shape (see `DfsDeletionSemantics.lean`
  header: the iterative frame tests `pending_child == trigger` also in graph frames).
- `clear_loop_skip_probe.py`: `for x in dfs_tree.succ[u]: dfs_tree.remove_edge(u, x)` mutates the list it
  iterates, so it removes only every other child. 717 of 717 graph frames with >= 2 tree children left
  stale children behind (they are re-hung or detached later; the final tree has none).
- `gen_conformance.py K OUT.lean`: emits Lean `#eval` checks of `delInit`/`delRun` (the Lean model)
  against the actual python result (`dfs_int`, tree `pred`) for K random cases; graph successors are
  given in python set-iteration order (order is observable in the numbering). 985 cases checked, all
  `true` (a 1,500-case run stopped at 585 checked cases on the guarded runner's memory cap).

## Proof evidence for DFS_DELETION_PROOF.md (2026-10-25)

- `oracle_walk.py`: the oracle walk `W` (old tour with `C = T(y)` re-inserted as blocks at group points)
  and `ref_dfs`, the equivalent canonical DFS of `G'` (old preorder outside `C`, adjacency order inside).
- `oracle_walk_invariants.py SEEDS NMIN NMAX DENSITY STEPS`: instruments the shipped iterative code and
  checks every invariant of `DFS_DELETION_PROOF.md` (GI1-GI11, ST, LI, CS, KEY candidate classes and `lev`
  values, anchor, insertion at the cursor, vacuous graph-frame pending test, W2-W4, final equality) at every
  entry, cursor read, exit and `locateNext`. Runs `3000 2 12 5 8`, `300 10 30 5 6` and `1500 3 10 9 8`
  checked 7,933 tree deletions with no `VIOL_` counter.
- `canonical_run_check.py SEEDS NMIN NMAX DENSITY STEPS`: final `dfs_int`, parents and child lists equal both
  `W` and the canonical DFS: 5,252/5,252 (`n <= 14`) and 355/355 (`20 <= n <= 60`).
- `gen_walk_conformance.py CASES OUT.lean`: emits Lean `#eval` checks that the Lean walk `walkEv`/`wTime`
  (`LNF/Reducible/DfsDeletionWalk.lean`), the Lean model `delInit`/`delRun` and the python program agree
  (event list, stamps, parents). 250/250 `true` (cases include prior random insertions); the generated
  module was compiled through the guarded runner and then removed from the source tree.
