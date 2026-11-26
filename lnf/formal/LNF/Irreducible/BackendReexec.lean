module

public import LNF.Reducible.DfsDeletionInit
import LNF.Reducible.DfsDeletionMin
import LNF.Reducible.DfsDeletionVcMono
import LNF.Reducible.DfsDeletionPredStable
import LNF.Reducible.DfsDeletionWF
public import LNF.Reducible.DfsInsertionSemantics

public section

/-! L10 (paper claims: `irred:lem:reexec`, `irred:inline:backend_window`): the re-execution
semantics E1--E4 of the shipped hybrid backend, read off the verified models of the two routines.

The recursive models `LNF.Reducible.DfsDel.dvisit`/`delRun` (deletion, `delHybridDFS` and
`locateNextTrigger`) and `LNF.Reducible.DfsIns.visit` (insertion, `insHybridDFS`) are the formalization
of the named routines (the explicit stack is read as recursion; the iterative refinement is
`DfsDeletionStack`/`DfsIterative`).  Each clause is stated here as a theorem about those definitions:

* E1 (tree search keeps structure and refreshes times; an installed attachment is realized when the
  frame of its parent iterates it), `e1_*`;
* E2 (adoption guard of the insertion graph search), `e2_*`;
* E3 (orphan set initialized to the pre-deletion `T(y)`; a placed orphan is graph-searched at once and
  adopts not-yet-placed orphan successors), `e3_*`;
* E4 (`locateNextTrigger` chooses the minimum `(re-attach time, parent key, old discovery time)` over
  orphans and their non-orphan potential parents; the re-attach time is a function of the parent alone),
  `e4_*`;
* the window frame (outside the window nothing changes), `window_*`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF.Reducible

universe u

/-! ### E3 and E4: deletion (`delHybridDFS`, `locateNextTrigger`) -/

section Deletion
open LNF.Reducible.DfsDel

variable {W : Type u} [DecidableEq W]

/-- **E3, initialization.**  The orphan set after the deletion set-up is the pre-deletion subtree
`T(y)`. -/
theorem e3_orphans_init (c : Cfg W) (s s1 : DS W) (O : OldD c s.tr s.pre s.post)
    (hx : s.tr.pred c.y = some c.x) (hy : c.y ≠ c.root) (hb : sz s.pre s.post c.y ≤ c.wbud)
    (h : delInit c s = some s1) : ∀ w, w ∈ s1.vc ↔ Desc s.pre s.post c.y w :=
  (delInit_facts c s s1 O hx hy hb h).2.2.1

/-- **E3, switch to graph search.**  A vertex is graph-searched at its visit exactly when it is a
remaining orphan. -/
theorem e3_graph_search_iff (c : Cfg W) (u : W) (s : DS W) :
    (dEnter c u s).1 = true ↔ u ∈ s.vc := by
  unfold dEnter
  dsimp only
  by_cases h1 : s.ci0 ≤ s.pre u ∨ u ∈ s.vc
  · rw [if_pos h1]
    by_cases h2 : u ∈ s.vc <;> simp [h2]
  · rw [if_neg h1]
    have h2 : u ∉ s.vc := fun h => h1 (Or.inr h)
    simp [h2]

/-- **E3, a placed orphan leaves the orphan set at once**; no other vertex changes status. -/
theorem e3_orphan_placed (c : Cfg W) (u : W) (s : DS W) (hu : u ∈ s.vc) :
    u ∉ (dEnter c u s).2.vc ∧ ∀ w, w ≠ u → (w ∈ (dEnter c u s).2.vc ↔ w ∈ s.vc) := by
  have e : (dEnter c u s).2.vc = s.vc.filter (fun w => decide (w ≠ u)) := by
    unfold dEnter
    dsimp only
    rw [if_pos (Or.inr hu)]
    simp [hu]
  rw [e]
  refine ⟨by simp, fun w hw => by simp [hw]⟩

/-- **E3, adoption guard.**  A graph frame iterates the graph successors and enters exactly the
orphans not yet placed. -/
theorem e3_adopt_guard (c : Cfg W) (u : W) (s : DS W) (v : W) :
    frameKids c true u s = c.gsucc u ∧ (childOK s true v = true ↔ v ∈ s.vc ∧ v ∉ s.vis) := by
  simp [frameKids, childOK]

/-- **E3, adoption.**  The adopted orphan is a child of the graph frame's vertex. -/
theorem e3_adopt_hangs (c : Cfg W) (u v : W) (s : DS W) :
    v ∈ kidsOf c (childPre c true u v s).tr u ∧ (childPre c true u v s).vc = s.vc := by
  refine ⟨?_, childPre_vc_eq c true u v s⟩
  simp only [childPre, pullD, if_true]
  cases s.tr.pred v with
  | none =>
    by_cases hu : u = c.root <;> simp [DfsDel.addEdge, kidsOf, hu, upd]
  | some q =>
    by_cases hu : u = c.root <;> simp [DfsDel.addEdge, DfsDel.removeEdge, kidsOf, hu, upd]
    all_goals (by_cases hq : q = c.root <;> simp [hq, upd, hu])

/-- **E4, the candidates.**  Every candidate is an orphan together with a potential parent: a
non-orphan graph predecessor or the virtual root; its re-attach time is the parent's alone
(`lev`), independent of the orphan; its last key is the orphan's old discovery time. -/
theorem e4_candidates (c : Cfg W) (s : DS W) : ∀ a ∈ cand c s,
    a.2.2.2 ∈ s.vc ∧ a.2.1 ∈ c.root :: c.gpred a.2.2.2 ∧ a.2.1 ∉ s.vc ∧
      a.1 = lev c s a.2.1 ∧ a.2.2.1 = s.pre a.2.2.2 := by
  intro a ha
  unfold cand at ha
  obtain ⟨v, hv, e⟩ := List.mem_filterMap.mp ha
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp e
  have hm := (minPair_min c _ e' he').1
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
  exact ⟨hv, hp1, by simpa using hp2, rfl, rfl⟩

/-- **E4, the parent of an orphan** is a potential parent of minimum `(re-attach time, parent key)`. -/
theorem e4_parent_min (c : Cfg W) (s : DS W) (v : W) (e : Nat × W) (h : potPar c s v = some e) :
    ∀ p ∈ c.root :: c.gpred v, p ∉ s.vc → keyLt c (lev c s p, p) e = false := by
  intro p hp hn
  unfold potPar at h
  have := (minPair_min c _ e h).2 (lev c s p, p)
    (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using hn⟩, rfl⟩)
  exact this

/-- **E4, the choice.**  With no candidates the trigger is unchanged; otherwise the chosen
`(re-attach time, parent, old discovery time, orphan)` is a candidate that no candidate precedes in
the lexicographic order (re-attach time, parent key, old discovery time, orphan key); the orphan becomes
the trigger and is spliced beneath the parent at the slot after the vertex of stamp `ev - 1`. -/
theorem e4_choice (c : Cfg W) (hinj : ∀ x y : W, c.lab x = c.lab y → x = y) (s : DS W) :
    (cand c s = [] → locateNext c s = s) ∧
    ∀ ev p k t, minCand c (cand c s) = some (ev, p, k, t) →
      (ev, p, k, t) ∈ cand c s ∧ (∀ a ∈ cand c s, candLt c a (ev, p, k, t) = false) ∧
      (locateNext c s).trig = some t ∧ (locateNext c s).vc = s.vc ∧
      (locateNext c s).tr =
        (if s.rev (ev - 1) = p then
          DfsDel.addEdgeFirst c (match s.tr.pred t with | none => s.tr | some q => DfsDel.removeEdge c s.tr q t) p t
        else
          DfsDel.addEdgeAfter c (match s.tr.pred t with | none => s.tr | some q => DfsDel.removeEdge c s.tr q t)
            p t (s.rev (ev - 1))) := by
  refine ⟨fun h => by simp [locateNext, h, minCand], fun ev p k t hm => ?_⟩
  obtain ⟨hmem, hmin⟩ := minCand_min c hinj _ _ hm
  refine ⟨hmem, hmin, ?_, ?_, ?_⟩
  · simp [locateNext, hm]
  · simp [locateNext, hm]
  · simp only [locateNext, hm]
    split <;> rfl

/-- **E1 (deletion side), realization.**  A tree frame iterates the live children of its vertex without
changing the tree, and an entered child's parent in a well-formed tree is the frame's vertex -- the
currently visited, deepest open vertex. -/
theorem e1_tree_frame_realize (c : Cfg W) (T : TreeS W) (h : TWF c T) (u v : W)
    (m : v ∈ kidsOf c T u) (s : DS W) :
    T.pred v = some u ∧ childPre c false u v s = s ∧ frameKids c false u s = kidsOf c s.tr u := by
  exact ⟨h.pred u v m, by simp [childPre], by simp [frameKids]⟩

end Deletion

/-! ### E1 and E2: insertion (`insHybridDFS`) -/

section Insertion
open LNF.Reducible.DfsIns

variable {V : Type u} [DecidableEq V]

/-- **E1 (insertion side), tree search.**  A tree frame enters a child exactly when its interval
overlaps the window and it is unvisited, without changing the parents. -/
theorem e1_tree_search (c : Cfg V) (rec : V → PState V → PState V) (u v : V) (p : PState V) :
    childStep c rec false u v p =
      (if overlap c p.s v && decide (v ∉ p.s.vis) = true then rec v p else p) := by
  simp [childStep]

/-- **E1, times refreshed.**  Entering a vertex whose old discovery time is not before the target's
refreshes its discovery time to the clock. -/
theorem e1_time_refresh (t u : V) (s : IState V) (h : s.pre t ≤ s.pre u) :
    (enterStep t u s).pre u = s.ts := by
  simp [enterStep, h, upd]

/-- **E2, the adoption guard.**  A graph-search frame adopts a successor exactly when its interval
overlaps the window, it is not contained in the clearing interval, and it is still unvisited; the
adopted vertex is re-hung under the frame's vertex and joins the graph search. -/
theorem e2_graph_adopt (c : Cfg V) (rec : V → PState V → PState V) (u v : V) (p : PState V) :
    childStep c rec true u v p =
      (if overlap c p.s v && !subsetCi c p.s v && decide (v ∉ p.s.vis) = true then
        rec v ⟨{ p.s with chi := max p.s.chi (p.s.post v), gs := v :: p.s.gs }, setPar p.par v u⟩
      else p) := by
  simp [childStep]

theorem e2_adopted_parent (par : V → Option V) (u v : V) : setPar par v u v = some u := by
  simp [setPar]

/-- **Window frame.**  Outside the final window the stamps of every vertex are unchanged
(`visit_outside`); a vertex whose old discovery time precedes the window keeps it
(`visit_early_pre`). -/
theorem window_outside (c : Cfg V) (n : Nat) (u : V) (p : PState V) (hp : Good c.c0 p)
    (hu : u ∉ p.s.vis) (hchk : Chk c p u) (t0 : c.c0 ≤ p.s.pre c.t) (v : V)
    (out : ¬ ((c.c0 ≤ p.s.pre v ∧ p.s.pre v ≤ (visit c n u p).s.chi) ∨
              (c.c0 ≤ p.s.post v ∧ p.s.post v ≤ (visit c n u p).s.chi))) :
    (visit c n u p).s.pre v = p.s.pre v ∧ (visit c n u p).s.post v = p.s.post v :=
  visit_outside c n u p hp hu hchk t0 v out

theorem window_early (c : Cfg V) (n : Nat) (u : V) (p : PState V) (hp : Good c.c0 p)
    (hu : u ∉ p.s.vis) (t0 : c.c0 ≤ p.s.pre c.t) (v : V) (early : p.s.pre v < c.c0) :
    (visit c n u p).s.pre v = p.s.pre v :=
  visit_early_pre c n u p hp hu t0 v early

end Insertion

end LNF.Irreducible
