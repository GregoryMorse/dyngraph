# Shared dynamic DFS backend: status and plan (2026-10-23)

Scope: `dfs.py` insertion (`insHybridDFS`, Yang et al. Alg. 6-7), deletion (Alg. 8-10),
recursive-to-iterative refinement, contract instantiation. Local only; server paused.

## Verified so far (pure recursive snapshot-children insertion model)

`LNF/Reducible/DfsInsertionSemantics.lean` (no `sorry`, Lean 4.35.0-rc3, guarded runner):

| Result | Statement |
| --- | --- |
| `enterStep_inv`, `exitStep_inv` | stamp invariant `InsInv` (unique stamps in `[c0,ts)`, `ts=c0+|log|`, pre-stamped => visited) preserved by entry/exit |
| `visit_rel` | whole `visit` preserves `Good` (invariant + finished => visited); only grows `vis`/`log`; new events are for vertices unvisited at entry; `chi` monotone; unstamped vertices keep `pre`/`post` |
| `visit_win` | every entered vertex overlaps the final window `[c0,chi]` on its entry stamps (needs root overlap) |
| `visit_ev` | pre-stamp only if old `pre >= c0`; post-stamp only if old `post <= chi` (needs `c0 <= pre t`) |
| `visit_stamped_window`, `visit_outside`, `visit_early_pre` | stamped => old stamp in window; outside-window and early-pre frame (FrameworkFacts `outside_pre/post`, `early_pre` inputs) |
| `visit_fuel` | `cnt` (#unvisited) fuel suffices; more fuel changes nothing (termination of the model) |
| `visit_te` | every parent edge stays a graph edge (`Configuration.ofFramework` `tree` input) |

`LNF/Reducible/DfsInsertionSetup.lean`: caller setup over `Option V` (virtual root `none`):
initial state from the old jungle with `y` re-hung under `x`; proves `Good`, `TE`, root
overlap and `c0 <= pre t` from `post x < pre y`.

Modelling notes: snapshot children (the shipped iterative form); the virtual root's graph
successors are the list of all real vertices (the python `revint` scan abstracted); `isAncestor`
orientation = t is an ancestor of u (`ancWalk` walks from u seeking t, bounded fuel).

## Empirical validation of the model (scratch replica, 18,480 random cases, n<=8)

A Python replica of the pure model (recursive, snapshot children, `isAncestor` = t ancestor of u)
on random DFS forests with a random forward-cross insertion gave 0 invalid results and
`ts_final = chi_final + 1` in every case, **provided**: (i) old stamps are consecutive, and
(ii) tree-search children are iterated in old DFS order (ascending `pre`; python child lists are
kept in discovery order, `y` appended last under `x`). With arbitrary tree-child order the result
is INVALID (~18% of cases); graph-search successor order is irrelevant (0 invalid with shuffling).
The Lean `kidsOf` therefore sorts by `pre` (`sortPre`). The legal BEFORE invariant must include
density of old stamps (needed for `ts_final = chi+1`) and child lists in discovery order.

## Not yet proved (honest list; none of this is complete backend correctness)

Target: final state yields `IntervalTreeData` (`LNF/JungleIntervals.lean`) / `Jungle`, plus
`FrameworkFacts`. Open obligations, in dependency order:

1. `same_window` / coverage: every vertex with an old event in the final window is entered and
   re-stamped, so `ts_final = chi + 1` (new stamps exactly refill the window). Needs: cleared
   children are re-hung (tree edge y->w is a graph edge and overlaps), visited-set blocks cycles,
   tree-search branch only needs old DFS validity (no old forward-cross edge, Lemma 10).
2. Jungle arithmetic for the final data: `parent_inside`, `parent_cover`, laminarity,
   injectivity/distinctness (injectivity of NEW stamps is done; disjointness from unstamped
   old stamps follows from 1).
3. `inside`, `late_target` (Yang Lemma 5/8/10: no forward-cross edge from the window).
4. Stack refinement: iterative frame stack (`children` snapshot, `idx`, `in_graph_search`)
   simulates `visit`; compare with live-list recursion (removal during iteration can skip);
   reuse `SourceDfsHybrid*`/`SourceDfsSnapshotInsertion*` modules.
5. Deletion + `locateNextTrigger` (Alg. 8-10): `vc`, `trigger`, `r`, `pending_child`; same
   treatment (pure model, rel/win/ev, fuel, TE, coverage).
6. Concrete change summaries, unchanged branches, instantiate the reducible contract, then
   reuse for the irreducible contract; costs.

No counterexample to the recursive insertion model has been found. Nothing was weakened or
assumed on the output side.

## Progress 2026-10-23 (insertion model, all proved, no sorry, Lean 4.35.0-rc3)

Committed: DfsInsertionDescentS (`call_y_S`, `fold_rel`, `fold_desc_S`, `descentS`: log stays
empty in the pristine descent, `y` gets stamp `c0`, `StampS` along the chain), DfsInsertionRunS
(`run_stamps`: every entered z is pre-stamped iff `c0 <= a z`, post-stamped iff `b z <= chi_final`;
`count_ts`: event counting; `run_ts`: `ts_final = chi_final + 1`, given density of old stamps).

Still open for insertion (NOT done): derive `ancx`, `te0`, `htot`, density from the old Jungle;
new parent function + new numbering distinctness/laminarity/ancestry => `Jungle`/`FrameworkFacts`;
dispatch adequacy (python `isAncestor` vs `gs`); explicit-stack simulation; deletion and
`locateNextTrigger`; contract instantiation; costs. Nothing here is complete backend correctness.

## Progress 2026-10-23 (later): setup derivation and numbering; roadmap for the parent fields

Committed and proved (no sorry): `DfsInsertionOrd` (OrdS/visit_ord), `DfsInsertionPar` (PI3),
`DfsInsertionOld` (`optOld`, `optAncx`, `optCtx`, `optEnv`, `opt_run_numbering`): for the caller's
concrete setup every hypothesis of the run theorems (htot, Env, Pr, PV, AncVis, ancx, te0, nofwd,
OldFacts) is DERIVED from the old Configuration, and the final numbering has injective pre/post,
distinct events and valid intervals (`Jungle` fields pre_injective, post_injective, events_distinct,
interval_valid). Finding: `Jungle` has no compactness; validity needs only `ts <= chi+1`
(`count_le`), exact `ts = chi+1` holds for dense numberings only (`count_ts`).

Roadmap for parent_strict / parent_inside / root_inside / sibling_disjoint (NOT done):
1. G1: every called (unvisited, overlapping) vertex in phase 2 has `c0 <= a v` (chain vertices are
   all visited: AV + chain_anc), so every phase-2 entry is pre-stamped with `pre = ts`.
2. Phase-2 invariant Ind2 = Env + AV + PreInv + (unstamped visited have pre < c0) + PSI
   (visited v with par v = some w => w visited and pre w < pre v) + RootLow + par root = none.
   Entry of a stamped vertex gets `pre = ts > pre w` for every visited w; clearKids re-hangs to the
   root (RootLow); pulls set par to the visited frame.
3. Needs: `visit_par_unvisited` (an unvisited vertex's par after a call is its old par or the root),
   a chain-only invariant at the moment `y` is called (third descent induction, mirrors descentS),
   and the unvisited case via coverage (`a v` outside the window) for the final parent_strict.
4. parent_inside / sibling_disjoint: stamped events of a call lie in [ts_start, ts_end) (Rel ranges);
   mixed unstamped ends via the three callee facts (pre-stamped parent => pre-stamped child,
   post-stamped parent => post-stamped child via chi := max chi post, unstamped chain nest by old order).
Then StructuredTree.toJungle gives laminarity/ancestry, then FrameworkFacts, stack refinement,
deletion/locateNextTrigger, contract instantiation, costs.

## Progress 2026-10-23 (parent fields): parent_strict DONE for the concrete run

Proved (no sorry): `DfsInsertionParRel` (visit_prel), `DfsInsertionPsi` (called_stamped, D2, visit_psi,
psi_y), `DfsInsertionDescentP` (descentP: D2 along the chain), `DfsInsertionRunP`
(run_parent_strict), `DfsInsertionOld.opt_run_parent_strict`, `visit_ptot`.
Jungle fields now closed for the concrete run: interval_valid, pre_injective, post_injective,
events_distinct, parent_strict. OPEN: parent_inside (post side), root_inside, sibling_disjoint.

Design for the remaining nesting fields (post side / siblings):
* For visited v the call parent equals the final parent (par of a visited vertex never changes after
  its entry; tree kids keep par = caller, pulled kids get par = puller); provenance invariant PE:
  par v = some w -> par0 v = some w or w = root or (v pre-/post-stamped, pulled).
* Stamped-stamped nesting (PS2): child's post stamp < parent's post stamp, because the parent is
  open (no (w,true) in the log) while the child's call runs; stamped siblings are ordered by the
  timestamp range of sequential calls. Needs a parent-open premise added to CallOk and the same
  fold_psi/step_psi/visit_psi/psi_y/descentP skeleton (extend D2 rather than add a new induction).
* Unstamped ends are static geometry: unvisited vertices lie wholly outside the window (coverage),
  pre-unstamped visited vertices are chain vertices (a < c0), post-unstamped visited vertices have
  b > chi_final (nest by the old order or contain the window).

## Progress 2026-10-23 (nesting machinery)

Proved (no sorry): `DfsInsertionNest` (PFix, Ent/Nst/FN/CN, fn_step, cn_of_fn), `OldFacts.sib`
(+ `jungle_sib`), `DfsInsertionNestV` (step_nest, fold_nest, visit_nest, nest_fin: phase-2 calls give
CN + par/pre/closed facts), `DfsInsertionNestD` (`ChainOut`, `nest_y`: the y call of the chain).
`fold_desc_N`/`descentN` (chain descent: ChainOut for every chain vertex) also proved. OPEN: run-level CN,
QI invariant, parent_inside / root_inside / sibling_disjoint for the concrete run, then Jungle assembly.

## Progress 2026-10-23 (structured tree + Yang Lemma 10 `inside`)

Proved (no sorry): `DfsInsertionQI/GsG/QR/RunN/RunSib/OptRun` (the concrete run yields a `StructuredTree`),
`DfsInsertionFw` (`RunHyps`, `FinalFacts`, `fw_gen`, `opt_run_framework`: every `FrameworkFacts` field except
`inside`), and the `inside` development: `DfsInsertionXI` (`XI` exit-time cover, `PRl`, bundle `XP`,
graph frames `visit_xp`), `DfsInsertionXC` (`CLx`/`PF`, `exit_cover`: visited ancestors + closure + prefix
cover give every window vertex not after `u`), `DfsInsertionXT` (`fold_xt`/`visit_xt`: phase-2 tree frames),
`DfsInsertionXY` (`chain_vis`, `pf_chain`, `xp_exit`, `call_y_xp`), `DfsInsertionXZ` (`fold_desc_X`,
`descentX`: pristine chain), `DfsInsertionIn` (`run_xp`, `run_inside_gen`, `opt_run_facts`: the structured
tree T with ALL `FrameworkFacts E J T.toJungle c0 chi`, premise-free).
`opt_run_config`: the run yields a `Configuration` (tree-edge field from TE, done).
OPEN next: dispatch adequacy (python isAncestor vs
gs), explicit-stack refinement, deletion/locateNextTrigger (Algs 8-10), backend contract instantiation,
change summaries/cost, ledger rows (claims.json, Audit.lean, inventory.py --render/--check).

## Progress 2026-10-23 (explicit-stack simulation, deletion model)

`DfsInsertionStack` (no sorry): `Task` machine (enter / loop cursor / exit), `enter_sim`: every
recursive `visit c n u p` is reproduced by `MRun` from `enter n u :: S` to `S` for every
continuation `S`; `stack_run` for the root call. This is at the `PState` level only (still open:
connect to python `InsFrame`, children snapshot, Tree-operation accounting).

`DfsDeletionSemantics` + `DfsDeletionStack` (no sorry, Lean 4.35.0-rc3): python-faithful pure model of
`do_dec_remove_edge_dfs` (Tree ops with pool-free `succ`/`rsucc`, LIVE child-list iteration by index,
`locateNextTrigger` with `lev`/`potPar`/`cand`, the driver loop) and the iterative machine with
the separate `post` task for `pending_child`; `enter_sim`/`stack_run` proved. Findings (witnesses/dfs_deletion):
1. the graph-frame clearing loop skips every other child (list mutated while iterated); stale
   children are cleaned later; the model keeps this (`clearLoop`);
2. the iterative text tests `pending_child == trigger` after graph-frame children too, the
   recursive text does not: `dvisit` is the iterative reading; equality with the recursive text
   needs the invariant "trigger is visited inside a graph chain" (OPEN);
3. conformance: the Lean model's `delRun` equals the python result on 985 random cases.
Open: the above invariant, fuel/termination of `dvisit`/`delRun`, `trigger` invariants,
coverage/validity of the final numbering (deletion analogue of `opt_run_config`), dispatch adequacy.

### Finding (2026-10-23): the source paper has no deletion correctness lemma
Yang et al. (PVLDB 13, p142), Sect. 6.2 (Alg. 8-10, Defs 4-6) justifies deletion only by informal
rationale and examples; the only theorem is Thm 6 (running time). Lemmas 7-10 cover insertion only.
So deletion correctness (final numbering is a DFS of G - (x,y): same window, `inside`, `late_target`)
is original proof work, not a transcription. Paper's Alg. 10 graph frames do NOT test the trigger
(matches `delHybridDFSRecursive`; the shipped iterative text does) - see the open invariant above.
Empirical support for the BEFORE-state invariant (children lists in pre order, no stale entries,
root_succ membership): witnesses/dfs_deletion/fuzz_insert_delete_sequences.py, 157,062 mixed
insert/delete operations (n <= 24), 0 failures. Suggested proof order: (1) tree-list
disjointness + "unvisited tail" cursor invariant (gives no re-entry, fuel and loop-budget
sufficiency), (2) stamp bookkeeping (analogue of `InsInv`), (3) trigger = key-minimal vc vertex
and insertion position > cursor, (4) coverage/`inside`, (5) `FrameworkFacts` for window [pre y, ci1].

## Progress 2026-10-23 (later): deletion tree well-formedness; probed invariants; insertion quirk

Proved (no sorry): `DfsDeletionTree` (`TWF` = nodup/disjoint/pred-consistent/total/listed child lists,
preserved by `remove_edge`, the three `add_edge*`, remove-by-pred, `clearLoop`, relocation, `pullD`)
and `DfsDeletionWF` (`dvisit_inv`: `TWF` and `root ∉ vc` preserved through the whole traversal incl.
`locateNext_wf`).

Probed on 15,285 python deletions (`witnesses/dfs_deletion/invariant_probe.py`), all hold, none
proved yet (they need the stamp geometry of the min-key trigger):
S1 a tree frame never enters a visited child (so `dvisit` never re-enters; fuel = #unvisited);
S2 every `vc` child met by a tree frame is the current trigger;
S3 the pending-child test fires only in tree frames (never in graph frames: the iterative and
   recursive texts agree), and a `locateNextTrigger` insertion into an ACTIVE frame's list lands
   exactly at that frame's cursor (25/25 cases), never before it.

INSERTION has the same list-mutation quirk: `for x in dfs_tree.succ[u]: dfs_tree.remove_edge(u, x)`
leaves every other child behind, whereas the Lean insertion model (`clearKids`) detaches ALL
children. Outputs agree on 6,128 random forward-cross insertions (identical stamps and tree, no stale
child at the end; `insertion_clear_loop_diff.py`). OPEN obligation: prove that the skipped (stale)
children are always re-pulled before the end (or model the quirk) -- until then the insertion
correctness theorem is for the total-clear model, not literally for `dfs.py`.

## Insertion clearing-loop: no user decision needed (2026-10-23)
`witnesses/dfs_deletion/insertion_clear_loop_diff.py 600 9`: 207 valid insertion cases, 0 differences
between Python (skip-alternate clearing) and the clear-all variant, 0 stale parent pointers at the end.
So the clear-all Lean model is output-equivalent on the oracle; the remaining obligation is a PROOF
that every kid skipped by Python's alternating loop is re-parented before the run ends (or is not a
child of the cleared frame at the end), i.e. a final-tree equivalence lemma between the two clearing
operations.  It is a genuine proof obligation, not a representation mistake in the model's result.
