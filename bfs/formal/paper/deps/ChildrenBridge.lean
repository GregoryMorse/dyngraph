module
public import ChildrenInit

@[expose] public section

/-! The child links are interpreted using the maintained parent fields.
The order of each parent and child, including the empty list needed when
detaching in reverse order, follows from the computed search invariant. -/
namespace DynamicLexBFS.ChildrenBridge
open Completion Relabel
variable {α : Type} [DecidableEq α]

theorem parent_field (E : α → α → Bool) (r : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) (v : α) (hv : v ∈ order) :
    state.values.parent v = ParentState.first E r order v := by
  obtain ⟨d,_,hf⟩ := hm.values
  simpa only [ite_eq_left hv] using hf.1 v

theorem parent_outside (E : α → α → Bool) (r : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) (v : α) (hv : v ∉ order) :
    state.values.parent v = none := by
  obtain ⟨d,_,hf⟩ := hm.values
  simpa only [ite_eq_right hv] using hf.1 v

theorem parent_before (E : α → α → Bool) (r : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) (j : Nat) (hj : j < order.length) (p : α)
    (hp : state.values.parent (position order r j) = some p) : p ∈ order.take j := by
  have hf : ParentState.first E r order (position order r j) = some p := by
    rw [← parent_field E r V order state hm _ (position_mem order r j hj)]
    exact hp
  have hj0 : 0 < j := by
    by_cases he : j = 0
    · subst j
      rw [Metric.root_position E r V order hm.core.core.rooted] at hf
      simp [ParentState.first] at hf
    · omega
  obtain ⟨q,hq,hqf,_⟩ := ParentState.first_parent_before E r V order hm.core.core.rooted j hj0 hj
  have he : q = p := Option.some.inj (hqf.symm.trans hf)
  simpa only [he] using hq

theorem last_childless (E : α → α → Bool) (r v : α) (V pre tail : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V (pre ++ v :: tail) state) :
    ChildrenLists.cells state.values.parent (pre ++ [v]) v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨hwActive,hwParent⟩ := (ChildrenLists.cells_member state.values.parent (pre ++ [v]) v w).mp hw
  obtain ⟨j,hj,hjw⟩ := position_exists (pre ++ [v]) r w hwActive
  have hjle : j ≤ pre.length := by simp only [List.length_append,List.length_singleton] at hj; omega
  have hjfull : j < (pre ++ v :: tail).length := by simp only [List.length_append,List.length_cons]; omega
  have hjpos : position (pre ++ v :: tail) r j = w := by
    have hh := PrefixLevels.position_append_left (pre ++ [v]) tail r j hj
    simpa only [List.append_assoc,List.singleton_append] using hh.trans hjw
  have hp : v ∈ (pre ++ v :: tail).take j := parent_before E r V _ state hm j hjfull v
    (by rw [hjpos]; exact hwParent)
  have hnot := position_not_in_take (pre ++ v :: tail) r pre.length j hm.core.core.rooted.2.1
    (by simp only [List.length_append,List.length_cons]; omega) hjle
  rw [AuxStep.position_pivot pre tail r v] at hnot
  exact hnot hp

theorem retained_parents (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldTail newTail : List α) (old new : AuxCore.State α)
    (hold : AuxCore.Model E r V (pre ++ oldTail) old)
    (hnew : AuxCore.Model (Dynamic.update ins E x y) r V (pre ++ newTail) new) (hy : y ∉ pre) :
    ∀ v ∈ pre, old.values.parent v = new.values.parent v := by
  intro v hv
  rw [parent_field E r V _ old hold v (List.mem_append_left _ hv),
    parent_field (Dynamic.update ins E x y) r V _ new hnew v (List.mem_append_left _ hv)]
  exact PrefixLevels.update_prefix_parents ins E r x y V pre oldTail newTail hy
    hold.core.core.rooted hnew.core.core.rooted v hv

end DynamicLexBFS.ChildrenBridge
