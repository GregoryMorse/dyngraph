module
public import LevelAllocationCarrierLabels

@[expose] public section

/-! Actual optional content/free return labels commute with the
anchored owner-preserving maps, including both return positions. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w} {h : V} {j : W}

open Classical

variable (source : LevelPartialPartition V h) (target : LevelPartialPartition W j) (labels : LabelIso V W)
  (owners : ∀ v, target.owner (labels.forward v) = Option.map labels.forward (source.owner v))

theorem level_partial_content_return_transport (ret : Option V)
    (first : LevelPartialRoot source) (second : LevelPartialRoot target) (matched : labels.forward first.val = second.val) :
    Option.map (levelPartialFiberTransportLabels source target labels owners first second matched).forward
      (levelPartialContentReturn source ret first) = levelPartialContentReturn target (ret.map labels.forward) second := by
  cases ret with
  | none => rfl
  | some r =>
      have members : target.owner (labels.forward r) = some second.val ↔ source.owner r = some first.val := by
        rw [owners, label_iso_option_some]
        have backwards : labels.backward second.val = first.val :=
          ((labels.left_inverse first.val).symm.trans (congrArg labels.backward matched)).symm
        rw [backwards]
      by_cases member : source.owner r = some first.val
      · have mapped := members.mpr member
        rw [levelPartialContentReturn, Option.bind_some, dite_eq_left member, Option.map_some,
          levelPartialContentReturn, Option.map_some, Option.bind_some, dite_eq_left mapped]
        rfl
      · have absent : ¬ target.owner (labels.forward r) = some second.val := fun picked => member (members.mp picked)
        rw [levelPartialContentReturn, Option.bind_some, dite_eq_right member, Option.map_none,
          levelPartialContentReturn, Option.map_some, Option.bind_some, dite_eq_right absent]

include owners in
theorem level_partial_assembly_return_transport (entry : labels.forward h = j) (ret : Option V) :
    Option.map (levelPartialFreeTransportLabels source target labels owners entry).forward
      (levelPartialAssemblyReturn source ret) = levelPartialAssemblyReturn target (ret.map labels.forward) := by
  cases ret with
  | none => rfl
  | some r =>
      have root : labels.forward r = j ↔ r = h :=
        ⟨fun same => label_iso_injective labels (same.trans entry.symm), fun same => same ▸ entry⟩
      have unowned : target.owner (labels.forward r) = none ↔ source.owner r = none := by
        rw [owners]
        cases source.owner r <;> simp
      have free : (labels.forward r ≠ j ∧ target.owner (labels.forward r) = none) ↔ (r ≠ h ∧ source.owner r = none) := by
        simp only [Ne, root, unowned]
      by_cases member : r ≠ h ∧ source.owner r = none
      · have mapped := free.mpr member
        rw [levelPartialAssemblyReturn, Option.bind_some, dite_eq_left member, Option.map_some,
          levelPartialAssemblyReturn, Option.map_some, Option.bind_some, dite_eq_left mapped]
        rfl
      · have absent : ¬ (labels.forward r ≠ j ∧ target.owner (labels.forward r) = none) := fun picked => member (free.mp picked)
        rw [levelPartialAssemblyReturn, Option.bind_some, dite_eq_right member, Option.map_none,
          levelPartialAssemblyReturn, Option.map_some, Option.bind_some, dite_eq_right absent]

end ReducibleFlow.Formal

