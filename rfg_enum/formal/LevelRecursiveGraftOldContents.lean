module
public import LevelRecursiveGraftContentConstraints

@[expose] public section

/-! Independent recursive physical-return graphs supply the literal
old-content deletion strongness and forced escape of the original graft. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

theorem level_recursive_graft_root_survives (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (recursive : LevelRecursiveGraftContentSpec partition data seeds ret)
    (r : V) (returned : ret = some r) (root : LevelPartialRoot partition) :
    (levelGraftConeVertex root (data.root root) : LevelPartialGraftVertex partition) ≠ levelPartialGraftEncode partition r := by
  apply (level_partial_content_survives_iff partition root (data.root root) r).mpr
  intro same
  have localReturn := (level_partial_content_return_some_iff partition ret root (data.root root)).mpr
    (returned.trans (congrArg some same.symm))
  exact ((recursive root).properReturn (data.root root) localReturn).1 rfl

theorem level_recursive_graft_old_strong (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (recursive : LevelRecursiveGraftContentSpec partition data seeds ret)
    (r : V) (returned : ret = some r) (root : LevelPartialRoot partition) :
    Strong (inducedRelation (data.content root)
      (fun vertex => (levelGraftConeVertex root vertex : LevelPartialGraftVertex partition) ≠ levelPartialGraftEncode partition r)) := by
  by_cases member : partition.owner r = some root.val
  · let vertex : LevelPartialFiber partition root := ⟨r, member⟩
    have localReturn := (level_partial_content_return_some_iff partition ret root vertex).mpr returned
    exact graph_iso_strong (levelPartialContentDeletionIso partition data root vertex)
      ((recursive root).physical vertex localReturn).1
  · have surviving (vertex : LevelPartialFiber partition root) :
        (levelGraftConeVertex root vertex : LevelPartialGraftVertex partition) ≠ levelPartialGraftEncode partition r := by
      apply (level_partial_content_survives_iff partition root vertex r).mpr
      intro same
      exact member (same ▸ vertex.property)
    let labels : GraphIso (data.content root)
        (inducedRelation (data.content root)
          (fun vertex => (levelGraftConeVertex root vertex : LevelPartialGraftVertex partition) ≠ levelPartialGraftEncode partition r)) := {
      forward := fun vertex => ⟨vertex, surviving vertex⟩
      backward := fun vertex => vertex.val
      left_inverse := fun _ => rfl
      right_inverse := fun vertex => Subtype.ext rfl
      edge_iff := fun _ _ => Iff.rfl }
    exact graph_iso_strong labels (recursive root).strong

theorem level_recursive_graft_old_contents (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (recursive : LevelRecursiveGraftContentSpec partition data seeds ret)
    (own : ∀ root, ¬ LevelConeNonReturnOut partition data ret root → data.ownEscape root = true)
    (r : V) (returned : ret = some r) :
    LevelGraftOldContentSpec data (levelPartialGraftEncode partition r) := by
  intro root
  refine ⟨level_recursive_graft_root_survives partition data seeds ret recursive r returned root,
    level_recursive_graft_old_strong partition data seeds ret recursive r returned root, ?_⟩
  intro absent
  apply own root
  rintro ⟨vertex, nonreturn, edge⟩
  exact absent ⟨vertex, (level_partial_content_survives_iff partition root vertex r).mpr
    (nonreturn r returned)⟩ edge

end ReducibleFlow.Formal

