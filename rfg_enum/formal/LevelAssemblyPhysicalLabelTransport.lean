module
public import LevelAssemblyAllLabelTransport

@[expose] public section

/-! Non-return targets, actual degrees and free escape rules are invariant
under simultaneous cone/free relabeling, including the physical return. -/
namespace ReducibleFlow.Formal

universe u v w z
variable {C : Type u} {D : Type v} {F : Type w} {G : Type z}

theorem level_all_physical_node_iff (cones : LabelIso C D) (frees : LabelIso F G)
    (ret : Option F) (node : Sum C F) :
    LevelPhysicalNode (ret.map frees.forward) ((levelAllNodeLabels cones frees).forward node) ↔
      LevelPhysicalNode ret node := by
  cases node with
  | inl c => exact Iff.rfl
  | inr f =>
      change ret.map frees.forward ≠ some (frees.forward f) ↔ ret ≠ some f
      have same : ret.map frees.forward = some (frees.forward f) ↔ ret = some f := by
        rw [label_iso_option_some, frees.left_inverse]
      exact not_congr same

def levelAllPhysicalNodeLabels (cones : LabelIso C D) (frees : LabelIso F G) (ret : Option F) :
    LabelIso {v : Sum C F // LevelPhysicalNode ret v}
      {v : Sum D G // LevelPhysicalNode (ret.map frees.forward) v} where
  forward := fun v => ⟨(levelAllNodeLabels cones frees).forward v.val,
    (level_all_physical_node_iff cones frees ret v.val).mpr v.property⟩
  backward := fun v => ⟨(levelAllNodeLabels cones frees).backward v.val, by
    apply (level_all_physical_node_iff cones frees ret _).mp
    rw [(levelAllNodeLabels cones frees).right_inverse]
    exact v.property⟩
  left_inverse := fun v => Subtype.ext ((levelAllNodeLabels cones frees).left_inverse v.val)
  right_inverse := fun v => Subtype.ext ((levelAllNodeLabels cones frees).right_inverse v.val)

theorem level_all_transport_nonreturn_degree (sourceCones : FiniteListing C) (targetCones : FiniteListing D)
    (sourceFrees : FiniteListing F) (targetFrees : FiniteListing G)
    (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) (ret : Option F) (f : F) :
    levelNonReturnDegree targetCones targetFrees (transportAllLevelAssemblyData cones frees data)
      (ret.map frees.forward) (frees.forward f) = levelNonReturnDegree sourceCones sourceFrees data ret f := by
  unfold levelNonReturnDegree
  exact (selection_size_marked_relabel (levelPhysicalNodeListing sourceCones sourceFrees ret)
    (levelPhysicalNodeListing targetCones targetFrees (ret.map frees.forward))
    (levelAllPhysicalNodeLabels cones frees ret) _ _
    (fun v => level_all_transport_free_edge cones frees data f v.val)).symm

theorem level_all_transport_free_escape_rule (sourceCones : FiniteListing C) (targetCones : FiniteListing D)
    (sourceFrees : FiniteListing F) (targetFrees : FiniteListing G)
    (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) (ret : Option F)
    (escape : F → Bool) (rule : LevelFreeEscapeRule sourceCones sourceFrees data ret escape) :
    LevelFreeEscapeRule targetCones targetFrees (transportAllLevelAssemblyData cones frees data)
      (ret.map frees.forward) (fun f => escape (frees.backward f)) := by
  intro f zero
  have originalZero : levelNonReturnDegree sourceCones sourceFrees data ret (frees.backward f) = 0 := by
    have degree := level_all_transport_nonreturn_degree sourceCones targetCones sourceFrees targetFrees
      cones frees data ret (frees.backward f)
    rw [frees.right_inverse] at degree
    exact degree.symm.trans zero
  exact rule (frees.backward f) originalZero

theorem level_all_transport_return_shot (cones : LabelIso C D) (frees : LabelIso F G)
    (data : LevelAssemblyData C F) (ret : Option F) (f : F) :
    levelReturnShot (transportAllLevelAssemblyData cones frees data) (ret.map frees.forward) (frees.forward f) =
      levelReturnShot data ret f := by
  classical
  cases ret with
  | none => exact rfl
  | some r =>
      change decide ((transportAllLevelAssemblyData cones frees data).freeEdges (frees.forward f)
        ((levelAllNodeLabels cones frees).forward (.inr r))) =
        decide (data.freeEdges f (.inr r))
      rw [propext (level_all_transport_free_edge cones frees data f (.inr r))]

end ReducibleFlow.Formal

