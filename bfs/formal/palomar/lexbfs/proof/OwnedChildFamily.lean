module
public import OwnedChildOwners

@[expose] public section

/-! Joint link and owner invariants after completed child-list edits.
Existential sibling rows are recovered from the actual heap invariant, so
the caller need not provide a runtime list decomposition or fresh target. -/
namespace DynamicLexBFS.OwnedChildFamily
open OwnedChildLists OwnedChildMove OwnedChildOwners
variable {α : Type} [DecidableEq α]

def Model (heap : Heap α) (parents : α → Option α) : Prop :=
  ∃ rows : α → List α, OwnedChildLists.Model heap rows ∧ Owners rows parents

omit [DecidableEq α] in
theorem empty_model : Model (OwnedChildLists.empty : Heap α) (fun _ => none) :=
  ⟨fun _ => [],OwnedChildLists.empty_model,empty_owners⟩

theorem remove_correct_cost (heap : Heap α) (parents : α → Option α) (p v : α)
    (hm : Model heap parents) (hp : parents v = some p) :
    Model (OwnedChildRelease.remove heap p v).1 (writeParent parents v none) ∧ (OwnedChildRelease.remove heap p v).2 = 6 := by
  obtain ⟨rows,hrows,ho⟩ := hm
  obtain ⟨pre,post,hr⟩ := List.mem_iff_append.mp ((ho p v).mpr hp)
  have hc := OwnedChildRelease.correct_cost heap rows p v pre post hrows hr
  exact ⟨⟨writeRow rows p (pre ++ post),hc.1,
    remove_owners rows parents p v pre post ho hr (row_nodup heap rows hrows p)⟩,hc.2⟩

theorem append_correct_cost (heap : Heap α) (parents : α → Option α) (p v : α)
    (hm : Model heap parents) (hv : parents v = none) :
    Model (append heap p v).1 (writeParent parents v (some p)) ∧ (append heap p v).2 = 5 := by
  obtain ⟨rows,hrows,ho⟩ := hm
  have hfresh : v ∉ rows p := by
    intro hmem
    have hh := (ho p v).mp hmem
    rw [hv] at hh
    cases hh
  have hc := OwnedChildLists.append_correct_cost heap rows p v hrows hfresh
  exact ⟨⟨writeRow rows p (rows p ++ [v]),hc.1,append_owners rows parents p v ho hv⟩,hc.2⟩

theorem append_remove_correct_cost (heap : Heap α) (parents : α → Option α) (p q v : α)
    (hm : Model heap parents) (hp : parents v = some p) (hpq : p ≠ q) :
    Model (appendRemove heap p q v).1 (writeParent parents v (some q)) ∧
      (appendRemove heap p q v).2 = 11 := by
  obtain ⟨rows,hrows,ho⟩ := hm
  obtain ⟨pre,post,hr⟩ := List.mem_iff_append.mp ((ho p v).mpr hp)
  have hfresh : v ∉ rows q := fun hmem => hpq (Option.some.inj (hp.symm.trans ((ho q v).mp hmem)))
  have hc := OwnedChildMove.append_remove_correct_cost heap rows p q v pre post hrows hpq hr hfresh
  exact ⟨⟨writeRow (writeRow rows q (rows q ++ [v])) p (pre ++ post),hc.1,
    move_owners_reversed rows parents p q v pre post ho hr (row_nodup heap rows hrows p) hpq⟩,hc.2⟩

theorem remove_append_correct_cost (heap : Heap α) (parents : α → Option α) (p q v : α)
    (hm : Model heap parents) (hp : parents v = some p) (hpq : p ≠ q) :
    Model (removeAppend heap p q v).1 (writeParent parents v (some q)) ∧
      (removeAppend heap p q v).2 = 11 := by
  obtain ⟨rows,hrows,ho⟩ := hm
  obtain ⟨pre,post,hr⟩ := List.mem_iff_append.mp ((ho p v).mpr hp)
  have hfresh : v ∉ rows q := fun hmem => hpq (Option.some.inj (hp.symm.trans ((ho q v).mp hmem)))
  have hc := OwnedChildMove.remove_append_correct_cost heap rows p q v pre post hrows hpq hr hfresh
  exact ⟨⟨writeRow (writeRow rows p (pre ++ post)) q (rows q ++ [v]),hc.1,
    move_owners rows parents p q v pre post ho hr (row_nodup heap rows hrows p) hpq⟩,hc.2⟩

def initNode (heap : Heap α) (v : α) : Heap α × Nat :=
  let result := IndexedLinks.run (IndexedLinks.initList (sentinel v)) heap
  (result.2.1,result.2.2)

theorem initialize_correct_cost (heap : Heap α) (parents : α → Option α) (v : α)
    (hm : Model heap parents) (hv : ∀ w, parents w ≠ some v) :
    Model (initNode heap v).1 parents ∧ (initNode heap v).2 = 2 := by
  obtain ⟨rows,hrows,ho⟩ := hm
  have hrow : rows v = [] := by
    cases hr : rows v with
    | nil => rfl
    | cons w ws => exact False.elim (hv w ((ho v w).mp (by rw [hr]; simp)))
  refine ⟨⟨rows,?_,ho⟩,(IndexedLinks.initialize_correct_cost heap (sentinel v)).2⟩
  intro p
  by_cases hp : p = v
  · subst p
    simpa only [initNode,hrow,List.map_nil] using (IndexedLinks.initialize_correct_cost heap (sentinel v)).1
  · have hf : sentinel v ∉ sentinel p :: (rows p).map (member p) := by
      intro hmem
      have hh := address_owner p (rows p) (sentinel v) hmem
      exact hp hh.symm
    exact IndexedLinks.initialize_frame heap (sentinel v) (sentinel p) ((rows p).map (member p)) (hrows p) hf

end DynamicLexBFS.OwnedChildFamily
