module
public import LevelActualKeyIsomorphisms

@[expose] public section

/-! All ORIGINAL graph-derived entry, child and physical-return keys
are retained by the actual equal-signature decoration transport. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "labels" => levelAllocationStratumLabelIso listing colors signatures first second
local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "target" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) second.val

theorem level_allocation_graft_full_degree_transport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (vertex : V) :
    bipartiteOutDegree listing (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) ((labels).val.forward vertex) = bipartiteOutDegree listing (levelPartialGraftRelation (source).val.partition data) vertex :=
  level_actual_full_degree_iso listing listing (levelAllocationGraftGraphIso listing colors signatures first second data) vertex

theorem level_allocation_graft_nonreturn_degree_transport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (vertex : V) :
    levelActualNonReturnDegree listing (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) ret ((labels).val.forward vertex) =
      levelActualNonReturnDegree listing (levelPartialGraftRelation (source).val.partition data) ret vertex := by
  have checked := level_actual_nonreturn_degree_iso listing listing
    (levelAllocationGraftGraphIso listing colors signatures first second data) ret vertex
  change levelActualNonReturnDegree listing (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) (ret.map (labels).val.forward) ((labels).val.forward vertex) = _ at checked
  rw [level_allocation_return_fixed listing colors signatures first second] at checked
  exact checked

theorem level_allocation_graft_return_shot_transport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (vertex : V) :
    levelActualReturnShot (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) ret ((labels).val.forward vertex) = levelActualReturnShot (levelPartialGraftRelation (source).val.partition data) ret vertex := by
  have checked := level_actual_return_shot_iso (levelAllocationGraftGraphIso listing colors signatures first second data) ret vertex
  change levelActualReturnShot (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) (ret.map (labels).val.forward) ((labels).val.forward vertex) = _ at checked
  rw [level_allocation_return_fixed listing colors signatures first second] at checked
  exact checked

theorem level_allocation_graft_return_indegree_transport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) :
    levelActualReturnInDegree listing (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) ret = levelActualReturnInDegree listing (levelPartialGraftRelation (source).val.partition data) ret := by
  have checked := level_actual_return_indegree_iso listing listing
    (levelAllocationGraftGraphIso listing colors signatures first second data) ret
  change levelActualReturnInDegree listing (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) (ret.map (labels).val.forward) = _ at checked
  rw [level_allocation_return_fixed listing colors signatures first second] at checked
  exact checked

theorem level_allocation_graft_child_histogram_transport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (tag : Nat × Bool) :
    levelActualChildKeyHistogram listing (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) ret children tag = levelActualChildKeyHistogram listing (levelPartialGraftRelation (source).val.partition data) ret children tag := by
  have checked := level_actual_child_histogram_iso listing listing
    (levelAllocationGraftGraphIso listing colors signatures first second data) ret children children
    (fun vertex => (level_allocation_labels_global_child colors first.val second.val labels vertex).symm) tag
  change levelActualChildKeyHistogram listing (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) (ret.map (labels).val.forward) children tag = _ at checked
  rw [level_allocation_return_fixed listing colors signatures first second] at checked
  exact checked

theorem level_allocation_graft_entry_key_transport
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) :
    (bipartiteOutDegree listing (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) h, levelActualReturnShot (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) ret h) =
      (bipartiteOutDegree listing (levelPartialGraftRelation (source).val.partition data) h, levelActualReturnShot (levelPartialGraftRelation (source).val.partition data) ret h) := by
  have degree := level_allocation_graft_full_degree_transport listing colors signatures first second data h
  have shot := level_allocation_graft_return_shot_transport listing colors signatures first second data h
  rw [level_allocation_labels_fix_entry first.val second.val labels] at degree shot
  exact Prod.ext degree shot

end ReducibleFlow.Formal

