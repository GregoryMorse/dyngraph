module
public import LevelAllocationStratumPartitionIso

@[expose] public section

/-! Actual root/free/fiber label maps induced by an anchored whole-label
isomorphism and the literal owner equation. Both inverse maps are proved. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w} {h : V} {j : W}

variable (source : LevelPartialPartition V h) (target : LevelPartialPartition W j) (labels : LabelIso V W)
  (owners : ∀ v, target.owner (labels.forward v) = Option.map labels.forward (source.owner v))

include owners in
theorem level_partial_owner_transport_backward (v : W) :
    source.owner (labels.backward v) = Option.map labels.backward (target.owner v) := by
  have image := owners (labels.backward v)
  rw [labels.right_inverse] at image
  exact ((congrArg (Option.map labels.backward) image).trans
    (label_iso_option_roundtrip labels (source.owner (labels.backward v)))).symm

def levelPartialRootTransportLabels : LabelIso (LevelPartialRoot source) (LevelPartialRoot target) where
  forward := fun root => ⟨labels.forward root.val, by rw [owners, root.property, Option.map_some]⟩
  backward := fun root => ⟨labels.backward root.val, by
    rw [level_partial_owner_transport_backward source target labels owners, root.property, Option.map_some]⟩
  left_inverse := fun root => Subtype.ext (labels.left_inverse root.val)
  right_inverse := fun root => Subtype.ext (labels.right_inverse root.val)

def levelPartialFreeTransportLabels (entry : labels.forward h = j) :
    LabelIso (LevelPartialFree source) (LevelPartialFree target) where
  forward := fun free => ⟨labels.forward free.val,
    (fun same => free.property.1 (label_iso_injective labels (same.trans entry.symm))),
    by rw [owners, free.property.2]; rfl⟩
  backward := fun free => ⟨labels.backward free.val,
    (fun same => free.property.1 ((labels.right_inverse free.val).symm.trans ((congrArg labels.forward same).trans entry))),
    by rw [level_partial_owner_transport_backward source target labels owners, free.property.2]; rfl⟩
  left_inverse := fun free => Subtype.ext (labels.left_inverse free.val)
  right_inverse := fun free => Subtype.ext (labels.right_inverse free.val)

def levelPartialFiberTransportLabels (first : LevelPartialRoot source) (second : LevelPartialRoot target)
    (matched : labels.forward first.val = second.val) :
    LabelIso (LevelPartialFiber source first) (LevelPartialFiber target second) where
  forward := fun vertex => ⟨labels.forward vertex.val, by rw [owners, vertex.property, Option.map_some, matched]⟩
  backward := fun vertex => ⟨labels.backward vertex.val, by
    have rootBack : labels.backward second.val = first.val :=
      ((labels.left_inverse first.val).symm.trans (congrArg labels.backward matched)).symm
    rw [level_partial_owner_transport_backward source target labels owners, vertex.property, Option.map_some, rootBack]⟩
  left_inverse := fun vertex => Subtype.ext (labels.left_inverse vertex.val)
  right_inverse := fun vertex => Subtype.ext (labels.right_inverse vertex.val)

theorem level_partial_fiber_transport_root (first : LevelPartialRoot source) (second : LevelPartialRoot target)
    (matched : labels.forward first.val = second.val) :
    (levelPartialFiberTransportLabels source target labels owners first second matched).forward (levelPartialFiberRoot source first) =
    levelPartialFiberRoot target second := Subtype.ext matched

end ReducibleFlow.Formal

