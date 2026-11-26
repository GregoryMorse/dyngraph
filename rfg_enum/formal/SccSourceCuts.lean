module
public import GgfGraphCuts
public import SourceHeaderElections

@[expose] public section

/-! Exact source-SCC cuts of unrestricted digraphs. Selected internal
graphs are disjoint unions of their nonempty actual strong components. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SccDiscrete (E : V → V → Prop) : Prop := ∀ a b, E a b → SameSCC E a b

def SccSourceCut (E : V → V → Prop) (selected : V → Prop) : Prop :=
  SccDiscrete (inducedRelation E selected) ∧
    ∀ a b, ¬ selected a → selected b → ¬ E a b

def SccSourceUnion (E : V → V → Prop) (selected : V → Prop) : Prop :=
  (∀ a b, SameSCC E a b → (selected a ↔ selected b)) ∧
    ∀ v, selected v → Source (Condensation E) (componentOf E v)

theorem scc_source_cut_backward_edge {E : V → V → Prop} {selected : V → Prop}
    (noEntry : ∀ a b, ¬ selected a → selected b → ¬ E a b)
    {a b : V} (edge : E a b) (inside : selected b) : selected a := by
  classical
  exact Classical.byContradiction (fun outside => noEntry a b outside inside edge)

theorem scc_source_cut_backward_reach {E : V → V → Prop} {selected : V → Prop}
    (noEntry : ∀ a b, ¬ selected a → selected b → ¬ E a b)
    {a b : V} (path : Reach E a b) (inside : selected b) : selected a := by
  induction path with
  | refl => exact inside
  | tail _ edge ih => exact ih (scc_source_cut_backward_edge noEntry edge inside)

theorem scc_source_cut_induced_reach {E : V → V → Prop} {selected : V → Prop}
    (noEntry : ∀ a b, ¬ selected a → selected b → ¬ E a b)
    {a b : V} (path : Reach E a b) (first : selected a) (last : selected b) :
    Reach (inducedRelation E selected) ⟨a, first⟩ ⟨b, last⟩ := by
  induction path with
  | refl => exact Reach.refl
  | @tail previous next path edge ih =>
    have member := scc_source_cut_backward_edge noEntry edge last
    exact Reach.tail (ih member) edge

theorem scc_source_cut_induced_scc_iff {E : V → V → Prop} {selected : V → Prop}
    (noEntry : ∀ a b, ¬ selected a → selected b → ¬ E a b) (a b : {v // selected v}) :
    SameSCC (inducedRelation E selected) a b ↔ SameSCC E a.val b.val := by
  constructor
  · intro same
    exact ⟨reach_map Subtype.val (fun _ _ edge => edge) same.1,
      reach_map Subtype.val (fun _ _ edge => edge) same.2⟩
  · intro same
    exact ⟨scc_source_cut_induced_reach noEntry same.1 a.property b.property,
      scc_source_cut_induced_reach noEntry same.2 b.property a.property⟩

theorem scc_source_cut_union_iff (E : V → V → Prop) (selected : V → Prop) :
    SccSourceCut E selected ↔ SccSourceUnion E selected := by
  constructor
  · intro cut
    refine ⟨fun a b same => ⟨fun inside => scc_source_cut_backward_reach cut.2 same.2 inside,
      fun inside => scc_source_cut_backward_reach cut.2 same.1 inside⟩, ?_⟩
    intro v member
    apply (source_component_no_entry E (componentOf E v)).mpr
    intro a b same outside edge
    have memberB := scc_source_cut_backward_reach cut.2 (component_eq_iff.mp same).1 member
    have memberA := scc_source_cut_backward_edge cut.2 edge memberB
    have internal := cut.1 ⟨a, memberA⟩ ⟨b, memberB⟩ edge
    have full := (scc_source_cut_induced_scc_iff cut.2 _ _).mp internal
    exact outside ((component_eq_iff.mpr full).trans same)
  · intro union
    have noEntry : ∀ a b, ¬ selected a → selected b → ¬ E a b := by
      intro a b outside inside edge
      have different : componentOf E a ≠ componentOf E b := by
        intro same
        exact outside ((union.1 a b (component_eq_iff.mp same)).mpr inside)
      exact (source_component_no_entry E (componentOf E b)).mp (union.2 b inside) a b rfl different edge
    refine ⟨?_, noEntry⟩
    intro a b edge
    have same : SameSCC E a.val b.val := by
      apply component_eq_iff.mp
      classical
      exact Classical.byContradiction (fun different =>
        (source_component_no_entry E (componentOf E b.val)).mp (union.2 b.val b.property)
          a.val b.val rfl different edge)
    exact (scc_source_cut_induced_scc_iff noEntry a b).mpr same

theorem scc_discrete_condensation_empty (E : V → V → Prop) (discrete : SccDiscrete E) :
    ∀ C D, ¬ Condensation E C D := by
  intro C D edge
  obtain ⟨a, b, first, last, arc⟩ := edge.2
  exact edge.1 (first.symm.trans ((component_eq_iff.mpr (discrete a b arc)).trans last))

end ReducibleFlow.Formal

