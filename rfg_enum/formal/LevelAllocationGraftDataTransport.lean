module
public import LevelAllocationReturnTransport

@[expose] public section

/-! Actual original independent graft data transported across equal
signature allocations, moving every assembly/content/escape coordinate. -/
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

noncomputable def levelAllocationGraftDataTransport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) :
    LevelConeGraftData (LevelPartialRoot (target).val.partition) (LevelPartialFree (target).val.partition)
      (LevelPartialFiber (target).val.partition) where
  assembly := transportAllLevelAssemblyData roots frees data.assembly
  root := fun root => (carrier root).forward (data.root ((roots).backward root))
  content := fun root => transportedRelation (carrier root) (data.content ((roots).backward root))
  ownEscape := fun root => data.ownEscape ((roots).backward root)
  freeEscape := fun free => data.freeEscape ((frees).backward free)

theorem level_allocation_graft_transport_roots
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition))
    (canonical : ∀ root, data.root root = levelPartialFiberRoot (source).val.partition root)
    (root : LevelPartialRoot (target).val.partition) :
    (levelAllocationGraftDataTransport listing colors signatures first second data).root root =
    levelPartialFiberRoot (target).val.partition root := by
  change (carrier root).forward (data.root ((roots).backward root)) = _
  rw [canonical]
  exact level_allocation_content_labels_root listing colors signatures first second root

theorem level_allocation_graft_transport_contents
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (valid : LevelGraftContentSpec data) :
    LevelGraftContentSpec (levelAllocationGraftDataTransport listing colors signatures first second data) := by
  intro root
  have original := valid ((roots).backward root)
  let graphLabels := transportedRelationIso (carrier root) (data.content ((roots).backward root))
  refine ⟨graph_iso_strong graphLabels original.1,
    graph_iso_acyclic (graphLabels.deleted (data.root ((roots).backward root))) original.2.1, ?_, ?_⟩
  · intro vertex
    exact original.2.2.1 ((carrier root).backward vertex)
  · intro absent
    apply original.2.2.2
    intro vertex edge
    exact absent ((carrier root).forward vertex) ((graphLabels.edge_iff _ _).mp edge)

end ReducibleFlow.Formal

