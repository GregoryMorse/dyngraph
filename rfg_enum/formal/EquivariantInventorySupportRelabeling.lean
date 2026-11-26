module
public import EquivariantAcyclicInventoryRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {X : Type u} {Y : Type w} {A : Type z}

def finiteTagImageRelabelLabels (labels : LabelIso X Y) (firstTag : X → A) (secondTag : Y → A)
    (preserves : ∀ x, firstTag x = secondTag (labels.forward x)) :
    LabelIso (FiniteTagImage firstTag) (FiniteTagImage secondTag) where
  forward a := ⟨a.val, by
    obtain ⟨x, represented⟩ := a.property
    exact ⟨labels.forward x, (preserves x).symm.trans represented⟩⟩
  backward a := ⟨a.val, by
    obtain ⟨y, represented⟩ := a.property
    exact ⟨labels.backward y, (preserves (labels.backward y)).trans
      ((congrArg secondTag (labels.right_inverse y)).trans represented)⟩⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem finite_tag_image_relabel_value (labels : LabelIso X Y) (firstTag : X → A) (secondTag : Y → A)
    (preserves : ∀ x, firstTag x = secondTag (labels.forward x)) (a : FiniteTagImage firstTag) :
    ((finiteTagImageRelabelLabels labels firstTag secondTag preserves).forward a).val = a.val := rfl

section SameUniverse
variable {V W : Type u}

/-- Relabeling preserves the actual finite inventory support, not only
the value of an individual nonzero table coefficient. -/
noncomputable def equivariantInventorySupportRelabelLabels (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    LabelIso (EquivariantPartitionInventorySupport source first) (EquivariantPartitionInventorySupport target second) :=
  finiteTagImageRelabelLabels (equivariantPartitionRelabelLabels labels first second commutes)
    (PartitionBlockOrbitInventory source) (PartitionBlockOrbitInventory target)
    (partition_block_inventory_relabel source target labels first second commutes)

theorem equivariant_inventory_support_relabel_value (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (inventory : EquivariantPartitionInventorySupport source first) :
    ((equivariantInventorySupportRelabelLabels source target labels first second commutes).forward inventory).val = inventory.val := rfl

end SameUniverse
end ReducibleFlow.Formal

