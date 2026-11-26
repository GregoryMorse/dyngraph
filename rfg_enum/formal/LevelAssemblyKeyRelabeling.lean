module
public import LevelAssemblyRelabeling
public import LevelFreeEscapeCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {D : Type v} {F : Type w}

theorem level_transport_physical (labels : LabelIso C D) (ret : Option F) (node : Sum C F) :
    LevelPhysicalNode ret ((levelConeNodeLabels labels).forward node) ↔ LevelPhysicalNode ret node := by
  cases node <;> rfl

def levelTransportPhysicalLabels (labels : LabelIso C D) (ret : Option F) :
    LabelIso {v : Sum C F // LevelPhysicalNode ret v} {v : Sum D F // LevelPhysicalNode ret v} where
  forward := fun node => ⟨(levelConeNodeLabels labels).forward node.val,
    (level_transport_physical labels ret node.val).mpr node.property⟩
  backward := fun node => ⟨(levelConeNodeLabels labels).backward node.val,
    (level_transport_physical labels.symm ret node.val).mpr node.property⟩
  left_inverse := fun _ => Subtype.ext ((levelConeNodeLabels labels).left_inverse _)
  right_inverse := fun _ => Subtype.ext ((levelConeNodeLabels labels).right_inverse _)

theorem level_transport_nonreturn_degree (source : FiniteListing C) (target : FiniteListing D)
    (frees : FiniteListing F) (labels : LabelIso C D) (data : LevelAssemblyData C F)
    (ret : Option F) (f : F) :
    levelNonReturnDegree target frees (transportLevelAssemblyData labels data) ret f =
      levelNonReturnDegree source frees data ret f := by
  exact (selection_size_marked_relabel (levelPhysicalNodeListing source frees ret)
    (levelPhysicalNodeListing target frees ret) (levelTransportPhysicalLabels labels ret)
    (fun node => data.freeEdges f node.val)
    (fun node => (transportLevelAssemblyData labels data).freeEdges f node.val)
    (fun node => level_transport_free_edge labels data f node.val)).symm

theorem level_transport_return_shot (labels : LabelIso C D) (data : LevelAssemblyData C F)
    (ret : Option F) (f : F) :
    levelReturnShot (transportLevelAssemblyData labels data) ret f = levelReturnShot data ret f := by
  cases ret <;> rfl

theorem level_transport_free_key (source : FiniteListing C) (target : FiniteListing D)
    (frees : FiniteListing F) (labels : LabelIso C D) (data : LevelAssemblyData C F)
    (escape : F → Bool) (ret : Option F) (f : F) :
    levelFreeRefinedKey target frees (transportLevelAssemblyData labels data) escape ret f =
      levelFreeRefinedKey source frees data escape ret f := by
  unfold levelFreeRefinedKey
  rw [level_free_base_degree, level_free_base_degree,
    level_transport_nonreturn_degree source target frees labels data ret f,
    level_transport_return_shot]

theorem level_transport_free_refined_multiset (source : FiniteListing C) (target : FiniteListing D)
    (frees : FiniteListing F) (labels : LabelIso C D) (data : LevelAssemblyData C F)
    (escape : F → Bool) (ret : Option F) :
    levelFreeRefinedMultiset target frees (transportLevelAssemblyData labels data) escape ret =
      levelFreeRefinedMultiset source frees data escape ret := by
  unfold levelFreeRefinedMultiset
  apply List.map_congr_left
  intro f _
  exact level_transport_free_key source target frees labels data escape ret f

theorem level_transport_escape_rule (source : FiniteListing C) (target : FiniteListing D)
    (frees : FiniteListing F) (labels : LabelIso C D) (data : LevelAssemblyData C F)
    (ret : Option F) (escape : F → Bool) :
    LevelFreeEscapeRule target frees (transportLevelAssemblyData labels data) ret escape ↔
      LevelFreeEscapeRule source frees data ret escape := by
  unfold LevelFreeEscapeRule
  simp only [level_transport_nonreturn_degree source target frees labels data ret]

theorem level_transport_direct_count (source : FiniteListing C) (target : FiniteListing D)
    (frees : FiniteListing F) (labels : LabelIso C D) (data : LevelAssemblyData C F) :
    selectionSize (sumListing target frees).elements (transportLevelAssemblyData labels data).direct =
      selectionSize (sumListing source frees).elements data.direct :=
  (selection_size_marked_relabel (sumListing source frees) (sumListing target frees)
    (levelConeNodeLabels labels) data.direct (transportLevelAssemblyData labels data).direct
    (level_transport_direct labels data)).symm

theorem level_transport_return_indegree (frees : FiniteListing F) (labels : LabelIso C D)
    (data : LevelAssemblyData C F) (r : F) :
    selectionSize frees.elements (fun f => (transportLevelAssemblyData labels data).freeEdges f (.inr r)) =
      selectionSize frees.elements (fun f => data.freeEdges f (.inr r)) := rfl

theorem level_transport_return_direct (labels : LabelIso C D) (data : LevelAssemblyData C F) (r : F) :
    (transportLevelAssemblyData labels data).direct (.inr r) ↔ data.direct (.inr r) := Iff.rfl

theorem level_transport_exit_set (labels : LabelIso C D) (data : LevelAssemblyData C F) (c : C) :
    (transportLevelAssemblyData labels data).focus (labels.forward c) = none ↔ data.focus c = none := by
  change Option.map labels.forward (data.focus (labels.backward (labels.forward c))) = none ↔ _
  rw [labels.left_inverse]
  cases data.focus c <;> simp

theorem level_transport_escape_multiplicity (source : FiniteListing C) (target : FiniteListing D)
    (frees : FiniteListing F) (labels : LabelIso C D) (data : LevelAssemblyData C F) (ret : Option F) :
    2 ^ selectionSize frees.elements (fun f => levelNonReturnDegree target frees
      (transportLevelAssemblyData labels data) ret f ≠ 0) =
        2 ^ selectionSize frees.elements (fun f => levelNonReturnDegree source frees data ret f ≠ 0) := by
  simp only [level_transport_nonreturn_degree source target frees labels data ret]

end ReducibleFlow.Formal

