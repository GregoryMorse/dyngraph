module
public import LevelAllocationGraftEdgeTransport

@[expose] public section

/-! The complete original graft graph, including every recursive edge
and escape, is transported by the actual anchored whole-label isomorphism. -/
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
local notation "vertices" => levelAllocationGraftVertexLabels listing colors signatures first second


theorem level_allocation_graft_cone_edge_transport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (root : LevelPartialRoot (target).val.partition)
    (a : LevelPartialFiber (target).val.partition root) (b : LevelPartialGraftVertex (target).val.partition) :
    levelGraftRelation (levelAllocationGraftDataTransport listing colors signatures first second data) (levelGraftConeVertex root a) b ↔
      levelGraftRelation data (levelGraftConeVertex ((roots).backward root) ((carrier root).backward a))
        ((vertices).backward b) := by
  constructor
  · intro edge
    rcases edge with ⟨chosen, different, linked, hit⟩ | ⟨escape, hit⟩
    · refine Or.inl ⟨(carrier root).backward chosen, ?_, linked, ?_⟩
      · intro same
        apply different
        exact ((carrier root).right_inverse chosen).symm.trans (congrArg (carrier root).forward same)
      · exact (congrArg (vertices).backward hit).trans
          (level_allocation_graft_vertex_backward_cone listing colors signatures first second root chosen)
    · exact Or.inr ⟨(level_allocation_graft_escape_transport listing colors signatures first second data root a).mp escape,
        (congrArg (vertices).backward hit).trans
          (level_allocation_graft_focus_backward listing colors signatures first second data root)⟩
  · intro edge
    rcases edge with ⟨chosen, different, linked, hit⟩ | ⟨escape, hit⟩
    · refine Or.inl ⟨(carrier root).forward chosen, ?_, ?_, ?_⟩
      · intro same
        exact different (label_iso_injective (carrier root) same)
      · change data.content ((roots).backward root) ((carrier root).backward a)
          ((carrier root).backward ((carrier root).forward chosen))
        rw [(carrier root).left_inverse]
        exact linked
      · apply label_iso_backward_injective vertices
        rw [level_allocation_graft_vertex_backward_cone listing colors signatures first second, (carrier root).left_inverse]
        exact hit
    · refine Or.inr ⟨(level_allocation_graft_escape_transport listing colors signatures first second data root a).mpr escape, ?_⟩
      apply label_iso_backward_injective vertices
      rw [level_allocation_graft_focus_backward listing colors signatures first second]
      exact hit

theorem level_allocation_graft_graph_backward
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (a b : LevelPartialGraftVertex (target).val.partition) :
    levelGraftRelation (levelAllocationGraftDataTransport listing colors signatures first second data) a b ↔ levelGraftRelation data ((vertices).backward a) ((vertices).backward b) := by
  cases a with
  | none =>
      rw [level_allocation_graft_vertex_backward_entry listing colors signatures first second]
      exact level_allocation_graft_entry_edge_transport listing colors signatures first second data b
  | some node =>
      cases node with
      | inl pair =>
          change levelGraftRelation (levelAllocationGraftDataTransport listing colors signatures first second data) (levelGraftConeVertex pair.fst pair.snd) b ↔
            levelGraftRelation data ((vertices).backward (levelGraftConeVertex pair.fst pair.snd)) ((vertices).backward b)
          rw [level_allocation_graft_vertex_backward_cone listing colors signatures first second]
          exact level_allocation_graft_cone_edge_transport listing colors signatures first second data pair.fst pair.snd b
      | inr free =>
          change levelGraftRelation (levelAllocationGraftDataTransport listing colors signatures first second data) (levelGraftFreeVertex free) b ↔
            levelGraftRelation data ((vertices).backward (levelGraftFreeVertex free)) ((vertices).backward b)
          rw [level_allocation_graft_vertex_backward_free listing colors signatures first second]
          exact level_allocation_graft_free_edge_transport listing colors signatures first second data free b

noncomputable def levelAllocationEncodedGraftIso
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) : GraphIso (levelGraftRelation data) (levelGraftRelation (levelAllocationGraftDataTransport listing colors signatures first second data)) where
  forward := (vertices).forward
  backward := (vertices).backward
  left_inverse := (vertices).left_inverse
  right_inverse := (vertices).right_inverse
  edge_iff := by
    intro a b
    have checked := level_allocation_graft_graph_backward listing colors signatures first second data
      ((vertices).forward a) ((vertices).forward b)
    rw [(vertices).left_inverse, (vertices).left_inverse] at checked
    exact checked.symm

theorem level_allocation_graft_encode_transport (vertex : V) :
    (vertices).forward (levelPartialGraftEncode (source).val.partition vertex) =
      levelPartialGraftEncode (target).val.partition ((labels).val.forward vertex) := by
  change levelPartialGraftEncode (target).val.partition ((labels).val.forward
    (levelPartialGraftDecode (source).val.partition (levelPartialGraftEncode (source).val.partition vertex))) = _
  rw [level_partial_graft_decode_encode]

noncomputable def levelAllocationGraftGraphIso
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) :
    GraphIso (levelPartialGraftRelation (source).val.partition data)
      (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) where
  forward := (labels).val.forward
  backward := (labels).val.backward
  left_inverse := (labels).val.left_inverse
  right_inverse := (labels).val.right_inverse
  edge_iff := by
    intro a b
    have checked := (levelAllocationEncodedGraftIso listing colors signatures first second data).edge_iff
      (levelPartialGraftEncode (source).val.partition a) (levelPartialGraftEncode (source).val.partition b)
    change levelGraftRelation data (levelPartialGraftEncode (source).val.partition a)
      (levelPartialGraftEncode (source).val.partition b) ↔
      levelGraftRelation (levelAllocationGraftDataTransport listing colors signatures first second data)
        ((vertices).forward (levelPartialGraftEncode (source).val.partition a))
        ((vertices).forward (levelPartialGraftEncode (source).val.partition b)) at checked
    rw [level_allocation_graft_encode_transport listing colors signatures first second,
      level_allocation_graft_encode_transport listing colors signatures first second] at checked
    exact checked

theorem level_allocation_graft_relation_transport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) :
    levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data) =
      transportedRelation (labels).val (levelPartialGraftRelation (source).val.partition data) := by
  funext a b
  apply propext
  have checked := (levelAllocationGraftGraphIso listing colors signatures first second data).edge_iff
    ((labels).val.backward a) ((labels).val.backward b)
  change levelPartialGraftRelation (source).val.partition data ((labels).val.backward a) ((labels).val.backward b) ↔
    levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)
      ((labels).val.forward ((labels).val.backward a)) ((labels).val.forward ((labels).val.backward b)) at checked
  rw [(labels).val.right_inverse, (labels).val.right_inverse] at checked
  exact checked.symm

end ReducibleFlow.Formal

