module
public import VirtualOrderedEdges

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. The actual prepare/attach/level sequence deletes the
old real occurrence, if present, and appends to the destination sibling
row. Temporary dummy attachments never appear in the real row map. -/
namespace DynamicLexBFS.VirtualOrderedReparent
open VirtualTree VirtualOrderedEdges OwnedChildOrder
variable {α : Type} [DecidableEq α]

def removePrevious (rows : α → List α) (previous : Option α) (v : α) : α → List α :=
  match previous with
  | none => rows
  | some p => eraseAt rows p v

theorem prepare_rows (r : α) (s : State α) (rows : Rows α) (v : α)
    (model : Model r s) (rep : Represented s rows) (different : v ≠ r) :
    ∃ prepared, Represented (VirtualPrepare.prepare r s v).1 prepared ∧
      prepared.real r = removePrevious (rows.real r) (parent r s v) v := by
  cases raw : s.parent v with
  | none =>
    have absent : s.present v = false := by
      cases seen : s.present v with
      | false => rfl
      | true =>
        obtain ⟨p, edge⟩ := model.present_parent v different seen
        rw [raw] at edge
        cases edge
    refine ⟨rows.birth r v,?_,?_⟩
    · simpa only [VirtualPrepare.prepare,raw] using add_node r s rows v model rep absent
    · simpa only [parent,raw,removePrevious] using birth_real r rows v
  | some p =>
    by_cases real : p ≠ r ∨ s.rootEdge v = true
    · have edge : parent r s v = some p := by
        by_cases root : p = r
        · subst p
          exact (raw_root r s model v).mpr (real.resolve_left (by simp))
        · exact (raw_nonroot r s v p root).mpr raw
      refine ⟨rows.detach r p v,?_,?_⟩
      · simpa only [VirtualPrepare.prepare,raw,ite_eq_left real] using remove_edge r s rows p v model rep edge
      · simpa only [edge,removePrevious] using detach_real r rows p v
    · have root : p = r := by
        by_cases same : p = r
        · exact same
        · exact False.elim (real (Or.inl same))
      subst p
      have flag : s.rootEdge v = false := by
        cases hf : s.rootEdge v with
        | false => rfl
        | true => exact False.elim (real (Or.inr hf))
      exact ⟨rows,by simpa only [VirtualPrepare.prepare,raw,ite_eq_right real] using rep,
        by rw [dummy r s v raw flag]; rfl⟩

theorem reparent_rows (r : α) (s : State α) (rows : Rows α) (p v : α)
    (model : Model r s) (rep : Represented s rows) (different : v ≠ r) :
    ∃ final, Represented (VirtualReparent.reparent r s p v).1 final ∧
      final.real r = appendAt (removePrevious (rows.real r) (parent r s v) v) p v := by
  let prep := VirtualPrepare.prepare r s v
  obtain ⟨prepared, valid, projected⟩ := prepare_rows r s rows v model rep different
  have prepValid := (VirtualPrepare.correct_cost r s v model different).1
  have attached := add_edge r prep.1 prepared p v prepValid.valid valid prepValid.raw prepValid.dummy
  refine ⟨prepared.attach r p v,?_,?_⟩
  · exact ⟨attached.direct,attached.rootIndex⟩
  · rw [attach_real,projected]

end DynamicLexBFS.VirtualOrderedReparent
