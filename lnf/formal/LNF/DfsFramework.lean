module

public import LNF.Jungle

public section

/-! Validity of a repaired DFS jungle from a candidate time interval (the framework
theorem of Yang et al., "Fully Dynamic Depth-First Search in Directed Graphs", Thm 1),
over the repository's `Jungle`/`Configuration` structures. A repaired jungle `J'` of the
graph `E` is valid when it has no forward-cross edge; the case analysis below shows this
follows from facts about the window `[c0,c1]` that a constrained DFS establishes. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- The vertices visited (entered or finished) during the candidate window. -/
@[expose] def Jungle.inWindow (J : Jungle V) (c0 c1 : Nat) (v : V) : Prop :=
  (c0 ≤ J.pre (some v) ∧ J.pre (some v) ≤ c1) ∨ (c0 ≤ J.post (some v) ∧ J.post (some v) ≤ c1)

/-- A forward-cross edge: the source finishes before the target is entered. -/
@[expose] def Jungle.ForwardCross (J : Jungle V) (u v : V) : Prop :=
  J.post (some u) < J.pre (some v)

/-- A jungle is a valid DFS jungle of the real graph exactly when no edge is forward-cross. -/
theorem jungle_edge_valid_of_not_forwardCross (J : Jungle V) {u v : V}
    (h : ¬ J.ForwardCross u v) :
    Reach (parentEdge J.parent) (some u) (some v) ∨
    Reach (parentEdge J.parent) (some v) (some u) ∨ J.post (some v) < J.pre (some u) := by
  unfold Jungle.ForwardCross at h
  rcases J.interval_laminar (some u) (some v) with first | second | third | fourth
  · exact Or.inl ((J.ancestry_intervals _ _).mpr first)
  · exact Or.inr (Or.inl ((J.ancestry_intervals _ _).mpr second))
  · exact absurd third h
  · exact Or.inr (Or.inr fourth)

theorem not_forwardCross_of_edge_valid (J : Jungle V) {u v : V}
    (h : Reach (parentEdge J.parent) (some u) (some v) ∨
      Reach (parentEdge J.parent) (some v) (some u) ∨ J.post (some v) < J.pre (some u)) :
    ¬ J.ForwardCross u v := by
  unfold Jungle.ForwardCross
  rcases h with up | down | disjoint
  · have := ((J.ancestry_intervals _ _).mp up)
    have := J.interval_valid (some v)
    omega
  · have := ((J.ancestry_intervals _ _).mp down)
    have := J.interval_valid (some u)
    omega
  · have := J.interval_valid (some u)
    have := J.interval_valid (some v)
    omega

/-- Facts the constrained DFS establishes about the repaired jungle `J'` of an old jungle
`J` with window `[c0,c1]`, together with the two edge conditions of the framework theorem. -/
structure FrameworkFacts (E : V → V → Prop) (J J' : Jungle V) (c0 c1 : Nat) : Prop where
  /-- Vertices not visited in the window keep both timestamps. -/
  outside_pre : ∀ v, ¬ J.inWindow c0 c1 v → J'.pre (some v) = J.pre (some v)
  outside_post : ∀ v, ¬ J.inWindow c0 c1 v → J'.post (some v) = J.post (some v)
  /-- The same vertices are visited in the window before and after (Lemma 4). -/
  same_window : ∀ v, J'.inWindow c0 c1 v ↔ J.inWindow c0 c1 v
  /-- Entries before the window are unchanged. -/
  early_pre : ∀ v, J.pre (some v) < c0 → J'.pre (some v) = J.pre (some v)
  /-- Case (i): no forward-cross edge inside the window; the constrained DFS discovers
  every windowed out-neighbour of a windowed vertex. -/
  inside : ∀ u v, E u v → J.inWindow c0 c1 u → J.inWindow c0 c1 v → ¬ J'.ForwardCross u v
  /-- Theorem condition (i): no old forward-cross edge leaves the outside. -/
  old_outside : ∀ u v, E u v → ¬ J.inWindow c0 c1 u → ¬ J.ForwardCross u v
  /-- Theorem condition (ii): no new forward-cross edge from the window to a later entry. -/
  late_target : ∀ u v, E u v → J.inWindow c0 c1 u → c1 < J'.pre (some v) → ¬ J'.ForwardCross u v

/-- Framework theorem: the repaired jungle has no forward-cross edge. -/
theorem framework_no_forwardCross {E : V → V → Prop} {J J' : Jungle V} {c0 c1 : Nat}
    (facts : FrameworkFacts E J J' c0 c1) {u v : V} (edge : E u v) :
    ¬ J'.ForwardCross u v := by
  by_cases hu : J.inWindow c0 c1 u <;> by_cases hv : J.inWindow c0 c1 v
  · exact facts.inside u v edge hu hv
  · -- case (ii): source in the window, target outside
    intro fc
    unfold Jungle.ForwardCross at fc
    have uvalid := J'.interval_valid (some u)
    have vvalid := J'.interval_valid (some v)
    have vv := J.interval_valid (some v)
    have uwin := (facts.same_window u).mpr hu
    unfold Jungle.inWindow at uwin
    by_cases late : c1 < J'.pre (some v)
    · exact facts.late_target u v edge hu late fc
    · have vpre := facts.outside_pre v hv
      have vpost := facts.outside_post v hv
      unfold Jungle.inWindow at hv
      omega
  · -- case (iii): source outside the window, target inside
    intro fc
    unfold Jungle.ForwardCross at fc
    have upre := facts.outside_pre u hu
    have upost := facts.outside_post u hu
    have uvalid := J.interval_valid (some u)
    have vvalid := J'.interval_valid (some v)
    have vwin := (facts.same_window v).mpr hv
    have old := facts.old_outside u v edge hu
    unfold Jungle.ForwardCross at old
    have earlyKeep := facts.early_pre v
    have hu' := hu
    unfold Jungle.inWindow at vwin hu'
    by_cases before : J.post (some u) < c0
    · by_cases early : J.pre (some v) < c0
      · have keep := earlyKeep early
        omega
      · omega
    · omega
  · intro fc
    have old := facts.old_outside u v edge hu
    unfold Jungle.ForwardCross at old fc
    rw [facts.outside_post u hu, facts.outside_pre v hv] at fc
    exact old fc

/-- A repaired jungle with the framework facts is a configuration of the updated graph,
provided every tree edge of the repaired jungle is an edge of that graph. -/
@[expose] def Configuration.ofFramework {E : V → V → Prop} {J J' : Jungle V} {c0 c1 : Nat}
    (facts : FrameworkFacts E J J' c0 c1)
    (tree : ∀ a b, J'.realTreeEdge a b → E a b) : Configuration V where
  edge := E
  jungle := J'
  real_tree_edges := tree
  dfs_valid := by
    intro a b aug
    rcases aug with ⟨u, v, rfl, rfl, edge⟩ | ⟨rfl, y, rfl, _⟩
    · exact jungle_edge_valid_of_not_forwardCross J' (framework_no_forwardCross facts edge)
    · exact Or.inl (J'.spans y)

end LNF
