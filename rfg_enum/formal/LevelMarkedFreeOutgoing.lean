module
public import LevelMarkedGraphDegreeKeyTransport

@[expose] public section

/-! Actual free outgoing edges and physical targets retain the original
assembly matrix, return flag and own-escape bit. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

theorem level_partial_node_label_nonentry (partition : LevelPartialPartition V h)
    (node : Sum (LevelPartialRoot partition) (LevelPartialFree partition)) : levelPartialNodeLabel partition node ≠ h := by
  cases node with
  | inl c => exact level_partial_root_nonentry partition c
  | inr f => exact f.property.1

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_entry_not_return : ret ≠ some h := by
  intro returned
  exact (spec.properReturn h returned).1 rfl

include spec in
theorem level_marked_node_physical_iff (node : Sum (LevelPartialRoot partition) (LevelPartialFree partition)) :
    ret ≠ some (levelPartialNodeLabel partition node) ↔ LevelPhysicalNode (levelPartialAssemblyReturn partition ret) node := by
  cases node with
  | inl c => exact ⟨fun _ => True.intro, fun _ => level_marked_root_not_return listing partition data seeds ret spec c⟩
  | inr f =>
      change ret ≠ some f.val ↔ levelPartialAssemblyReturn partition ret ≠ some f
      exact not_congr (level_partial_return_flag_some_iff partition ret f).symm

include spec in
theorem level_marked_free_outgoing_iff (f : LevelPartialFree partition) (v : V) :
    levelPartialGraftRelation partition data f.val v ↔
      (∃ node, data.assembly.freeEdges f node ∧ v = levelPartialNodeLabel partition node) ∨
      (data.freeEscape f = true ∧ v = h) := by
  change levelGraftRelation data (levelPartialGraftEncode partition f.val) (levelPartialGraftEncode partition v) ↔ _
  rw [level_partial_graft_encode_free partition f]
  constructor
  · rintro (⟨node, edge, same⟩ | ⟨own, same⟩)
    · have images := same.trans (level_marked_node_encode listing partition data seeds ret spec node).symm
      exact Or.inl ⟨node, edge, label_iso_injective (levelPartialGraftLabels partition) images⟩
    · exact Or.inr ⟨own, (level_partial_encode_none_iff partition v).mp same⟩
  · rintro (⟨node, edge, same⟩ | ⟨own, same⟩)
    · exact Or.inl ⟨node, edge, (congrArg (levelPartialGraftEncode partition) same).trans
        (level_marked_node_encode listing partition data seeds ret spec node)⟩
    · exact Or.inr ⟨own, (level_partial_encode_none_iff partition v).mpr same⟩

include spec in
theorem level_marked_free_return_shot_iff (f : LevelPartialFree partition) :
    (∃ r, ret = some r ∧ levelPartialGraftRelation partition data f.val r) ↔
      ∃ r : LevelPartialFree partition, levelPartialAssemblyReturn partition ret = some r ∧ data.assembly.freeEdges f (.inr r) := by
  constructor
  · rintro ⟨r, returned, edge⟩
    rcases (level_marked_free_outgoing_iff listing partition data seeds ret spec f r).mp edge with
      ⟨node, matrix, same⟩ | ⟨_, same⟩
    · cases node with
      | inl c => exact False.elim (level_marked_root_not_return listing partition data seeds ret spec c
          (returned.trans (congrArg some same)))
      | inr g => exact ⟨g, (level_partial_return_flag_some_iff partition ret g).mpr
          (returned.trans (congrArg some same)), matrix⟩
    · exact False.elim (level_marked_entry_not_return listing partition data seeds ret spec
        (returned.trans (congrArg some same)))
  · rintro ⟨r, returned, edge⟩
    exact ⟨r.val, (level_partial_return_flag_some_iff partition ret r).mp returned,
      (level_marked_free_outgoing_iff listing partition data seeds ret spec f r.val).mpr
        (Or.inl ⟨.inr r, edge, rfl⟩)⟩

end ReducibleFlow.Formal

