module

public import LNF.Reducible.NaturalLoop
public import LNF.Reducible.BackAcceptance
import LNF.DominanceUpdate

public section

/-! Exact transitive loop-family change under a back insertion. Families
other than the target grow only by inheriting the target's new family,
and only when they already contained that target in the old forest. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

theorem withBackEdge_insert_real (I : CollapseInputs V) (source head : V) :
    (fun a b => (withBackEdge I source head true).edge a b = true) =
      insertEdge (fun a b => I.edge a b = true) source head := by
  funext a b
  apply propext
  by_cases changed : a = source ∧ b = head <;> simp [withBackEdge, insertEdge, changed]

omit [DecidableEq V] in
/-- An h-avoiding real walk to an h-dominated target stays inside T(h). -/
theorem dominated_avoiding_walk_inside (I : CollapseInputs V) (valid : ValidInput I)
    (head : V) {a b : V}
    (walk : Reach (deleteVertex (fun a b => I.edge a b = true) head) a b)
    (dom : Dominates (collapseGraph I) none (some head) (some b)) :
    I.jungle.Anc head a ∧ Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc head)) a b := by
  induction walk with
  | refl => exact ⟨augmented_dominator_ancestor I valid head a dom, Reach.refl⟩
  | @tail p q _ edge ih =>
    have previousDom := dominated_real_predecessor I head q p edge.2.1 dom edge.2.2
    have previous := ih previousDom
    have sourceBelow := augmented_dominator_ancestor I valid head p previousDom
    have targetBelow := augmented_dominator_ancestor I valid head q dom
    exact ⟨previous.1, Reach.tail previous.2 ⟨sourceBelow, targetBelow, edge.2.2⟩⟩

theorem natural_members_insert_mono (I : CollapseInputs V) (source head candidate v : V)
    (member : NaturalMembers I candidate v) : NaturalMembers (withBackEdge I source head true) candidate v := by
  exact ⟨member.1, member.2.1, reach_mono (fun a b edge =>
    ⟨edge.1, edge.2.1, withBackEdge_insert_mono I source head a b edge.2.2⟩) member.2.2⟩

/-- Every other loop changes only by inheriting the target's new family,
provided that loop already contained the target. -/
theorem natural_members_back_other (I : CollapseInputs V) (valid : ValidInput I)
    (source head : V) (back : staticBack I source head = true)
    (returns : Dominates (collapseGraph I) none (some head) (some source))
    (candidate v : V) (different : candidate ≠ head) :
    NaturalMembers (withBackEdge I source head true) candidate v ↔
      NaturalMembers I candidate v ∨
        (NaturalMembers I candidate head ∧ NaturalMembers (withBackEdge I source head true) head v) := by
  let current := withBackEdge I source head true
  let E := fun a b => I.edge a b = true
  have sourceBelow := ((staticBack_iff I source head).mp back).2
  constructor
  · intro member
    have walk := member.2.2
    change Reach (inside (fun a b => current.edge a b = true) (I.jungle.Anc candidate)) v candidate at walk
    by_cases contains : I.jungle.Anc candidate head
    · have sourceInside := ancestor_trans contains sourceBelow
      rw [withBackEdge_insert_real, inside_insert_eq E (I.jungle.Anc candidate) source head sourceInside contains] at walk
      rcases reach_insert_decomposition.mp walk with old | ⟨before, after⟩
      · exact Or.inl ⟨member.1, member.2.1, old⟩
      · have oldHead : NaturalMembers I candidate head := ⟨Ne.symm different, contains, after⟩
        by_cases hitsHead : Reach (inside E (I.jungle.Anc candidate)) v head
        · exact Or.inl ⟨member.1, member.2.1, reach_trans hitsHead after⟩
        · have avoided := reach_avoid_if_no_prefix (inside E (I.jungle.Anc candidate)) v head source before hitsHead
          have realAvoided : Reach (deleteVertex E head) v source :=
            reach_mono (fun _ _ edge => ⟨edge.1, edge.2.1, edge.2.2.2.2⟩) avoided
          have confined := dominated_avoiding_walk_inside I valid head realAvoided returns
          have newPath : Reach (inside (fun a b => current.edge a b = true) (I.jungle.Anc head)) v source :=
            reach_mono (fun a b edge =>
              ⟨edge.1, edge.2.1, withBackEdge_insert_mono I source head a b edge.2.2⟩) confined.2
          have notHead : v ≠ head := by
            intro same
            subst v
            exact hitsHead Reach.refl
          exact Or.inr ⟨oldHead, notHead, confined.1,
            Reach.tail newPath ⟨sourceBelow, ancestor_refl I.jungle head, by simp [withBackEdge]⟩⟩
    · have frame : inside (fun a b => current.edge a b = true) (I.jungle.Anc candidate) =
          inside E (I.jungle.Anc candidate) := by
        rw [withBackEdge_insert_real]
        exact inside_insert_off_target E (I.jungle.Anc candidate) source head contains
      rw [frame] at walk
      exact Or.inl ⟨member.1, member.2.1, walk⟩
  · rintro (old | ⟨oldHead, inner⟩)
    · exact natural_members_insert_mono I source head candidate v old
    · have below := ancestor_trans oldHead.2.1 inner.2.1
      have notCandidate : v ≠ candidate := by
        intro same
        subst v
        exact different (ancestor_antisymm oldHead.2.1 inner.2.1)
      have innerPath : Reach (inside (fun a b => current.edge a b = true) (I.jungle.Anc candidate)) v head :=
        reach_mono (fun a b edge =>
          ⟨ancestor_trans oldHead.2.1 edge.1, ancestor_trans oldHead.2.1 edge.2.1, edge.2.2⟩) inner.2.2
      have outerPath : Reach (inside (fun a b => current.edge a b = true) (I.jungle.Anc candidate)) head candidate :=
        reach_mono (fun a b edge =>
          ⟨edge.1, edge.2.1, withBackEdge_insert_mono I source head a b edge.2.2⟩) oldHead.2.2
      exact ⟨notCandidate, below, reach_trans innerPath outerPath⟩

theorem collapse_members_insert_mono (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (source head : V) (back : staticBack I source head = true)
    (oldFinal newFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (newRun : collapse (withBackEdge I source head true) = some newFinal)
    {candidate v : V} (member : TransitiveMembers oldFinal.headers candidate v) :
    TransitiveMembers newFinal.headers candidate v := by
  apply (collapse_members_iff_natural (withBackEdge I source head true)
    (withBackEdge_insert_valid I valid source head back) registered unique newRun candidate v).mpr
  exact natural_members_insert_mono I source head candidate v
    ((collapse_members_iff_natural I valid registered unique oldRun candidate v).mp member)

/-- The family-change formula is bound to both actual successful static runs. -/
theorem collapse_members_back_other (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (source head : V) (back : staticBack I source head = true)
    (oldFinal newFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (newRun : collapse (withBackEdge I source head true) = some newFinal)
    (candidate v : V) (different : candidate ≠ head) :
    TransitiveMembers newFinal.headers candidate v ↔
      TransitiveMembers oldFinal.headers candidate v ∨
        (TransitiveMembers oldFinal.headers candidate head ∧ TransitiveMembers newFinal.headers head v) := by
  let current := withBackEdge I source head true
  have currentValid := withBackEdge_insert_valid I valid source head back
  have newDom := collapse_success_back_dominated current registered unique newRun source head
    (by simp [current, withBackEdge]) back
  have oldDom : Dominates (collapseGraph I) none (some head) (some source) := by
    apply dominates_edges_subset (F := collapseGraph current) ?_ newDom
    intro a b edge
    rw [withBackEdge_insert_graph]
    exact Or.inl edge
  rw [collapse_members_iff_natural current currentValid registered unique newRun candidate v,
    collapse_members_iff_natural I valid registered unique oldRun candidate v,
    collapse_members_iff_natural I valid registered unique oldRun candidate head,
    collapse_members_iff_natural current currentValid registered unique newRun head v]
  exact natural_members_back_other I valid source head back oldDom candidate v different

end LNF.Reducible

