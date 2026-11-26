module
public import LevelAllocationValidGraftLabels

@[expose] public section

/-! The actual whole-label map on ORIGINAL encoded graft vertices.
Entry, free, content, representative and focus vertices commute. -/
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
local notation "frees" => levelAllocationFreeLabels listing colors signatures first second
local notation "carrier" => levelAllocationContentLabels listing colors signatures first second

noncomputable def levelAllocationGraftVertexLabels :
    LabelIso (LevelPartialGraftVertex (source).val.partition) (LevelPartialGraftVertex (target).val.partition) :=
  (levelPartialGraftLabels (source).val.partition).symm.trans
    ((labels).val.trans (levelPartialGraftLabels (target).val.partition))

local notation "vertices" => levelAllocationGraftVertexLabels listing colors signatures first second

theorem level_allocation_graft_vertex_backward_entry : (vertices).backward none = none := by
  change levelPartialGraftEncode (source).val.partition ((labels).val.backward h) = none
  rw [label_iso_backward_root (labels).val (level_allocation_labels_fix_entry first.val second.val labels)]
  exact level_partial_graft_encode_root (source).val.partition

theorem level_allocation_graft_vertex_backward_cone (root : LevelPartialRoot (target).val.partition)
    (vertex : LevelPartialFiber (target).val.partition root) :
    (vertices).backward (levelGraftConeVertex root vertex) =
      levelGraftConeVertex ((roots).backward root) ((carrier root).backward vertex) :=
  level_partial_graft_encode_cone (source).val.partition ((roots).backward root) ((carrier root).backward vertex)

theorem level_allocation_graft_vertex_backward_free (vertex : LevelPartialFree (target).val.partition) :
    (vertices).backward (levelGraftFreeVertex vertex) = levelGraftFreeVertex ((frees).backward vertex) :=
  level_partial_graft_encode_free (source).val.partition ((frees).backward vertex)

theorem level_allocation_graft_representative_backward
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition))
    (node : Option (Sum (LevelPartialRoot (target).val.partition) (LevelPartialFree (target).val.partition))) :
    (vertices).backward (levelGraftRepresentative
      (levelAllocationGraftDataTransport listing colors signatures first second data) node) =
    levelGraftRepresentative data ((levelAllFedLabels roots frees).backward node) := by
  cases node with
  | none => exact level_allocation_graft_vertex_backward_entry listing colors signatures first second
  | some node =>
      cases node with
      | inl root =>
          change (vertices).backward (levelGraftConeVertex root ((carrier root).forward (data.root ((roots).backward root)))) = _
          rw [level_allocation_graft_vertex_backward_cone listing colors signatures first second, (carrier root).left_inverse]
          rfl
      | inr free => exact level_allocation_graft_vertex_backward_free listing colors signatures first second free

theorem level_allocation_graft_focus_backward
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (root : LevelPartialRoot (target).val.partition) :
    (vertices).backward (levelGraftFocusTarget
      (levelAllocationGraftDataTransport listing colors signatures first second data) root) =
    levelGraftFocusTarget data ((roots).backward root) := by
  unfold levelGraftFocusTarget
  rw [level_allocation_graft_representative_backward listing colors signatures first second]
  cases focus : data.assembly.focus ((roots).backward root) with
  | none =>
      change levelGraftRepresentative data ((levelAllFedLabels roots frees).backward (Option.map Sum.inl (Option.map (roots).forward _))) = _
      rw [focus]
      rfl
  | some chosen =>
      change levelGraftRepresentative data ((levelAllFedLabels roots frees).backward
        (Option.map Sum.inl (Option.map (roots).forward (data.assembly.focus ((roots).backward root))))) = _
      rw [focus, Option.map_some, Option.map_some]
      change levelGraftRepresentative data (some (.inl ((roots).backward ((roots).forward chosen)))) = _
      rw [(roots).left_inverse]
      rfl

end ReducibleFlow.Formal

