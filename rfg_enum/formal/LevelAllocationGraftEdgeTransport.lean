module
public import LevelAllocationGraftVertexLabels

@[expose] public section

/-! Actual entry/free edges and recursive escape clauses commute with
the anchored original graft-vertex label map. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "target" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) second.val
local notation "roots" => levelAllocationRootLabels listing colors signatures first second
local notation "frees" => levelAllocationFreeLabels listing colors signatures first second
local notation "carrier" => levelAllocationContentLabels listing colors signatures first second
local notation "vertices" => levelAllocationGraftVertexLabels listing colors signatures first second
local notation "nodes" => levelAllNodeLabels roots frees


theorem level_allocation_graft_entry_edge_transport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (b : LevelPartialGraftVertex (target).val.partition) :
    levelGraftRelation (levelAllocationGraftDataTransport listing colors signatures first second data) none b ↔ levelGraftRelation data none ((vertices).backward b) := by
  constructor
  · rintro ⟨node, direct, hit⟩
    refine ⟨(nodes).backward node, direct, ?_⟩
    exact (congrArg (vertices).backward hit).trans
      (level_allocation_graft_representative_backward listing colors signatures first second data (some node))
  · rintro ⟨node, direct, hit⟩
    refine ⟨(nodes).forward node, ?_, ?_⟩
    · change data.assembly.direct ((nodes).backward ((nodes).forward node))
      rw [(nodes).left_inverse]
      exact direct
    · apply label_iso_backward_injective vertices
      rw [level_allocation_graft_representative_backward listing colors signatures first second]
      change (vertices).backward b = levelGraftRepresentative data (some ((nodes).backward ((nodes).forward node)))
      rw [(nodes).left_inverse]
      exact hit

theorem level_allocation_graft_free_edge_transport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (f : LevelPartialFree (target).val.partition)
    (b : LevelPartialGraftVertex (target).val.partition) :
    levelGraftRelation (levelAllocationGraftDataTransport listing colors signatures first second data) (levelGraftFreeVertex f) b ↔
      levelGraftRelation data (levelGraftFreeVertex ((frees).backward f)) ((vertices).backward b) := by
  constructor
  · intro edge
    rcases edge with ⟨node, linked, hit⟩ | ⟨escape, hit⟩
    · exact Or.inl ⟨(nodes).backward node, linked,
        (congrArg (vertices).backward hit).trans
          (level_allocation_graft_representative_backward listing colors signatures first second data (some node))⟩
    · exact Or.inr ⟨escape, (congrArg (vertices).backward hit).trans
        (level_allocation_graft_vertex_backward_entry listing colors signatures first second)⟩
  · intro edge
    rcases edge with ⟨node, linked, hit⟩ | ⟨escape, hit⟩
    · refine Or.inl ⟨(nodes).forward node, ?_, ?_⟩
      · change data.assembly.freeEdges ((frees).backward f) ((nodes).backward ((nodes).forward node))
        rw [(nodes).left_inverse]
        exact linked
      · apply label_iso_backward_injective vertices
        rw [level_allocation_graft_representative_backward listing colors signatures first second]
        change (vertices).backward b = levelGraftRepresentative data (some ((nodes).backward ((nodes).forward node)))
        rw [(nodes).left_inverse]
        exact hit
    · refine Or.inr ⟨escape, ?_⟩
      apply label_iso_backward_injective vertices
      rw [level_allocation_graft_vertex_backward_entry listing colors signatures first second]
      exact hit

theorem level_allocation_graft_escape_transport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (root : LevelPartialRoot (target).val.partition)
    (a : LevelPartialFiber (target).val.partition root) :
    LevelGraftEscapeSource (levelAllocationGraftDataTransport listing colors signatures first second data) root a ↔
      LevelGraftEscapeSource data ((roots).backward root) ((carrier root).backward a) := by
  have rootSame : a = (carrier root).forward (data.root ((roots).backward root)) ↔
      (carrier root).backward a = data.root ((roots).backward root) := by
    constructor
    · intro same
      rw [same, (carrier root).left_inverse]
    · intro same
      exact ((carrier root).right_inverse a).symm.trans (congrArg (carrier root).forward same)
  change ((a = (carrier root).forward (data.root ((roots).backward root)) ∧ data.ownEscape ((roots).backward root) = true) ∨
    (a ≠ (carrier root).forward (data.root ((roots).backward root)) ∧
      data.content ((roots).backward root) ((carrier root).backward a)
        ((carrier root).backward ((carrier root).forward (data.root ((roots).backward root)))))) ↔ _
  simp only [Ne, rootSame, (carrier root).left_inverse, LevelGraftEscapeSource]

end ReducibleFlow.Formal

