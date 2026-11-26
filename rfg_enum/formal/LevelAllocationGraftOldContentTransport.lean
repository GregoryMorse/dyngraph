module
public import LevelAllocationGraftMarkedTransport

@[expose] public section

/-! The literal physical return deletion is preserved on every actual
content carrier, including old-content strongness and forced escape. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "labels" => levelAllocationStratumLabelIso listing colors signatures first second
local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "target" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) second.val
local notation "roots" => levelAllocationRootLabels listing colors signatures first second
local notation "carrier" => levelAllocationContentLabels listing colors signatures first second

include colors in
theorem level_allocation_content_survival_transport (r : V) (returned : ret = some r)
    (root : LevelPartialRoot (target).val.partition)
    (vertex : LevelPartialFiber (source).val.partition ((roots).backward root)) :
    (levelGraftConeVertex root ((carrier root).forward vertex) : LevelPartialGraftVertex (target).val.partition) ≠
      levelPartialGraftEncode (target).val.partition r ↔
    (levelGraftConeVertex ((roots).backward root) vertex : LevelPartialGraftVertex (source).val.partition) ≠
      levelPartialGraftEncode (source).val.partition r := by
  rw [level_partial_content_survives_iff, level_partial_content_survives_iff]
  change (labels).val.forward vertex.val ≠ r ↔ vertex.val ≠ r
  have fixed := level_allocation_labels_fix_return colors first.val second.val labels r returned
  constructor
  · intro different same
    exact different ((congrArg (labels).val.forward same).trans fixed)
  · intro different same
    exact different (label_iso_injective (labels).val (same.trans fixed.symm))

noncomputable def levelAllocationOldContentIso
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (r : V) (returned : ret = some r)
    (root : LevelPartialRoot (target).val.partition) :
    GraphIso
      (inducedRelation (data.content ((roots).backward root))
        (fun vertex => levelGraftConeVertex ((roots).backward root) vertex ≠ levelPartialGraftEncode (source).val.partition r))
      (inducedRelation ((levelAllocationGraftDataTransport listing colors signatures first second data).content root)
        (fun vertex => levelGraftConeVertex root vertex ≠ levelPartialGraftEncode (target).val.partition r)) where
  forward := fun vertex => ⟨(carrier root).forward vertex.val,
    (level_allocation_content_survival_transport listing colors signatures first second r returned root vertex.val).mpr vertex.property⟩
  backward := fun vertex => ⟨(carrier root).backward vertex.val, by
    have surviving := level_allocation_content_survival_transport listing colors signatures first second r returned root
      ((carrier root).backward vertex.val)
    rw [(carrier root).right_inverse] at surviving
    exact surviving.mp vertex.property⟩
  left_inverse := fun vertex => Subtype.ext ((carrier root).left_inverse vertex.val)
  right_inverse := fun vertex => Subtype.ext ((carrier root).right_inverse vertex.val)
  edge_iff := fun a b => (transportedRelationIso (carrier root) (data.content ((roots).backward root))).edge_iff a.val b.val

theorem level_allocation_graft_transport_old_contents
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (r : V) (returned : ret = some r)
    (valid : LevelGraftOldContentSpec data (levelPartialGraftEncode (source).val.partition r)) :
    LevelGraftOldContentSpec (levelAllocationGraftDataTransport listing colors signatures first second data)
      (levelPartialGraftEncode (target).val.partition r) := by
  intro root
  have original := valid ((roots).backward root)
  let graphLabels := levelAllocationOldContentIso listing colors signatures first second data r returned root
  refine ⟨?_, graph_iso_strong graphLabels original.2.1, ?_⟩
  · exact (level_allocation_content_survival_transport listing colors signatures first second r returned root
      (data.root ((roots).backward root))).mpr original.1
  · intro absent
    apply original.2.2
    intro vertex edge
    exact absent (graphLabels.forward vertex)
      ((transportedRelationIso (carrier root) (data.content ((roots).backward root))).edge_iff _ _ |>.mp edge)

end ReducibleFlow.Formal

