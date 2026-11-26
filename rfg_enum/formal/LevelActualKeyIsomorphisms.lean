module
public import LevelAllocationGraftGraphIso

@[expose] public section

/-! Actual graph degree, physical-return and complete child-histogram
keys are invariant under genuine graph isomorphisms and literal return maps. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w} {E : V → V → Prop} {F : W → W → Prop}
variable (source : FiniteListing V) (target : FiniteListing W) (iso : GraphIso E F)

theorem level_actual_full_degree_iso (a : V) :
    bipartiteOutDegree target F (iso.forward a) = bipartiteOutDegree source E a := by
  let labels : LabelIso V W := ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
  exact (selection_size_marked_relabel source target labels (E a) (F (iso.forward a))
    (fun b => (iso.edge_iff a b).symm)).symm

theorem level_actual_nonreturn_degree_iso (ret : Option V) (a : V) :
    levelActualNonReturnDegree target F (ret.map iso.forward) (iso.forward a) =
      levelActualNonReturnDegree source E ret a := by
  let labels : LabelIso V W := ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
  unfold levelActualNonReturnDegree
  apply Eq.symm
  apply selection_size_marked_relabel source target labels
  intro b
  have returned : ret.map iso.forward = some (iso.forward b) ↔ ret = some b := by
    rw [label_iso_option_some labels]
    change ret = some (iso.backward (iso.forward b)) ↔ ret = some b
    rw [iso.left_inverse]
  exact and_congr (not_congr returned) (iso.edge_iff a b).symm

theorem level_actual_return_shot_iso (ret : Option V) (a : V) :
    levelActualReturnShot F (ret.map iso.forward) (iso.forward a) = levelActualReturnShot E ret a := by
  cases ret with
  | none => rfl
  | some r =>
      apply Bool.eq_iff_iff.mpr
      simp only [levelActualReturnShot, Option.map_some, decide_eq_true_eq, Option.some.injEq]
      constructor
      · rintro ⟨chosen, same, edge⟩
        exact ⟨r, rfl, (iso.edge_iff a r).mpr (same.symm ▸ edge)⟩
      · rintro ⟨chosen, same, edge⟩
        exact ⟨iso.forward r, rfl, (iso.edge_iff a r).mp (same.symm ▸ edge)⟩

theorem level_actual_return_indegree_iso (ret : Option V) :
    levelActualReturnInDegree target F (ret.map iso.forward) = levelActualReturnInDegree source E ret := by
  rw [level_actual_return_in_degree_selection, level_actual_return_in_degree_selection]
  let labels : LabelIso V W := ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
  exact (selection_size_marked_relabel source target labels _ _ (fun a => by
    rw [level_actual_return_shot_iso iso ret a])).symm

theorem level_actual_child_histogram_iso (ret : Option V) (sourceChildren : V → Prop) (targetChildren : W → Prop)
    (children : ∀ a, targetChildren (iso.forward a) ↔ sourceChildren a) (tag : Nat × Bool) :
    levelActualChildKeyHistogram target F (ret.map iso.forward) targetChildren tag =
      levelActualChildKeyHistogram source E ret sourceChildren tag := by
  unfold levelActualChildKeyHistogram
  let labels : LabelIso V W := ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
  apply Eq.symm
  apply selection_size_marked_relabel source target labels
  intro a
  change (targetChildren (iso.forward a) ∧
    (levelActualNonReturnDegree target F (ret.map iso.forward) (iso.forward a),
      levelActualReturnShot F (ret.map iso.forward) (iso.forward a)) = tag) ↔ _
  rw [level_actual_nonreturn_degree_iso source target iso ret a, level_actual_return_shot_iso iso ret a, children]

end ReducibleFlow.Formal

