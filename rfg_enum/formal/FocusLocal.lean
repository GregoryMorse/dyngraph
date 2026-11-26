module
public import FlatCycles

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- An actual, uniquely targeted escape from a proper dominator cone.
Existence is part of the relation, so a vacuous escape condition is excluded. -/
def ConeFocus (E : V → V → Prop) (h x e : V) : Prop :=
  x ≠ h ∧ ¬ DominatorCone E h x e ∧
    (∃ a, DominatorCone E h x a ∧ E a e) ∧
      ∀ a d, DominatorCone E h x a → ¬ DominatorCone E h x d → E a d → d = e

theorem cone_focus_unique {E : V → V → Prop} {h x e f : V}
    (first : ConeFocus E h x e) (second : ConeFocus E h x f) : e = f := by
  obtain ⟨a, member, edge⟩ := first.2.2.1
  exact second.2.2.2 a e member first.2.1 edge

theorem cone_focus_root_scc {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e) :
    DeletedSCC E x h e := by
  obtain ⟨a, member, edge⟩ := focus.2.2.1
  exact flat_escape_target_scc strong flat focus.1 member focus.2.1 edge

theorem cone_focus_common_entry {E : V → V → Prop} {h x e : V}
    (focus : ConeFocus E h x e) :
    ∀ a d, ¬ DeletedSCC E x h a → DeletedSCC E x h d → E a d → d = e := by
  intro a d outside member edge
  exact focus.2.2.2 a d (root_scc_entry_sender_in_cone outside member edge)
    (root_scc_outside_cone focus.1 member) edge

theorem valid_header_has_valid_focus {E : V → V → Prop} {h x : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (different : x ≠ h) (valid : T1T2Collapse E x) :
    ∃ e, ConeFocus E h x e ∧ T1T2Collapse E e := by
  obtain ⟨e, member, _, entry, _⟩ := reducible_scc_header vertices complete
    (strong x) valid (Ne.symm different)
  have outside : ¬ DominatorCone E h x e := root_scc_outside_cone different member
  have allEscapes : ∀ a d, DominatorCone E h x a → ¬ DominatorCone E h x d → E a d → d = e := by
    intro a d cone notCone edge
    have target := flat_escape_target_scc strong flat different cone notCone edge
    have sender : ¬ DeletedSCC E x h a := fun hit => (root_scc_outside_cone different hit) cone
    exact entry a d sender target edge
  obtain ⟨a, d, cone, notCone, edge⟩ := cone_exit_exists strong different
  have same := allEscapes a d cone notCone edge
  have localValid := hu_region_restriction (collapse_hu valid) entry
    (fun hit => hit.1 rfl) (strong x e)
  have oldRoot : DeletedSCC E x h h := ⟨Ne.symm different, sameSCC_refl _ h⟩
  have newValid := common_entry_flat_header_hu flat oldRoot entry localValid
  exact ⟨e, ⟨different, outside, ⟨a, cone, same ▸ edge⟩, allEscapes⟩,
    (finite_collapse_iff_hu vertices complete (strong e)).mpr newValid⟩

theorem valid_focus_header {E : V → V → Prop} {h x e : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (focus : ConeFocus E h x e) (valid : T1T2Collapse E e) : T1T2Collapse E x := by
  have localValid := hu_under_deletion
    (fun _ _ (edge : inside E (DeletedSCC E x h) _ _) => edge.2.2) (collapse_hu valid)
  have headerValid := flat_root_scc_entry_hu flat focus.1 (cone_focus_common_entry focus) localValid
  exact (finite_collapse_iff_hu vertices complete (strong x)).mpr headerValid

theorem flat_focus_header_iff {E : V → V → Prop} {h x : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h) :
    T1T2Collapse E x ↔ ∃ e, ConeFocus E h x e ∧ (e = h ∨ T1T2Collapse E e) := by
  constructor
  · intro valid
    obtain ⟨e, focus, nextValid⟩ := valid_header_has_valid_focus vertices complete strong flat different valid
    exact ⟨e, focus, Or.inr nextValid⟩
  · rintro ⟨e, focus, atRoot | nextValid⟩
    · subst e
      exact valid_focus_header vertices complete strong flat focus
        (flat_root_reducible vertices complete (strong h) flat)
    · exact valid_focus_header vertices complete strong flat focus nextValid

/-- A non-root focus strictly advances through the root-deleted DAG;
the explicit witness retains the escape edge at the end of the path. -/
theorem flat_focus_strict_forward {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (focus : ConeFocus E h x e) (different : e ≠ h) :
    StrictReach (deleteVertex E h) x e := by
  obtain ⟨a, member, edge⟩ := focus.2.2.1
  have toSender := cone_reachable_avoiding_root focus.1 (strong h a) member
  have sourceNe : a ≠ h := fun same => dominator_cone_excludes_root focus.1 (same ▸ member)
  have lastEdge : deleteVertex E h a e := ⟨sourceNe, different, edge⟩
  exact ⟨.tail toSender lastEdge,
    fun back => flat a e lastEdge (reach_trans back toSender)⟩

end ReducibleFlow.Formal

