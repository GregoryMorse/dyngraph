module
public import LevelMarkedRecursiveContents

@[expose] public section

/-! A non-root content vertex retains all target labels except that a
content-entry target becomes its unique external focus target. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

noncomputable def levelPartialContentTargetLabel (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (c : LevelPartialRoot partition) (b : LevelPartialFiber partition c) : V := by
  classical
  exact if b = data.root c then levelPartialFocusLabel partition data c else b.val

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_content_target_injective (c : LevelPartialRoot partition) (a b : LevelPartialFiber partition c)
    (same : levelPartialContentTargetLabel partition data c a = levelPartialContentTargetLabel partition data c b) : a = b := by
  classical
  by_cases first : a = data.root c
  · by_cases second : b = data.root c
    · exact first.trans second.symm
    · have values : levelPartialFocusLabel partition data c = b.val := by
        simpa only [levelPartialContentTargetLabel, first, second, ite_true, ite_false] using same
      exact False.elim (level_marked_focus_outside listing partition data seeds ret spec c (values ▸ b.property))
  · by_cases second : b = data.root c
    · have values : a.val = levelPartialFocusLabel partition data c := by
        simpa only [levelPartialContentTargetLabel, first, second, ite_true, ite_false] using same
      exact False.elim (level_marked_focus_outside listing partition data seeds ret spec c (values ▸ a.property))
    · apply Subtype.ext
      simpa only [levelPartialContentTargetLabel, first, second, ite_false] using same

include spec in
theorem level_marked_content_target_nonreturn_iff (c : LevelPartialRoot partition) (b : LevelPartialFiber partition c) :
    ret ≠ some (levelPartialContentTargetLabel partition data c b) ↔ ret ≠ some b.val := by
  classical
  by_cases root : b = data.root c
  · subst b
    have value : (data.root c).val = c.val := congrArg Subtype.val (spec.roots c)
    simp only [levelPartialContentTargetLabel, ite_true, value]
    exact ⟨fun _ => level_marked_root_not_return listing partition data seeds ret spec c,
      fun _ => level_marked_focus_not_return listing partition data seeds ret spec c⟩
  · simp only [levelPartialContentTargetLabel, root, ite_false]

include spec in
theorem level_marked_content_target_encode (c : LevelPartialRoot partition) (b : LevelPartialFiber partition c) :
    levelPartialGraftEncode partition (levelPartialContentTargetLabel partition data c b) =
      if b = data.root c then levelGraftFocusTarget data c else levelGraftConeVertex c b := by
  classical
  by_cases root : b = data.root c
  · simp only [levelPartialContentTargetLabel, root, ite_true]
    exact level_marked_focus_encode listing partition data seeds ret spec c
  · simp only [levelPartialContentTargetLabel, root, ite_false]
    exact level_partial_graft_encode_cone partition c b

include spec in
theorem level_marked_interior_outgoing_iff (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c)
    (nonroot : a ≠ data.root c) (v : V) :
    levelPartialGraftRelation partition data a.val v ↔
      ∃ b : LevelPartialFiber partition c, data.content c a b ∧ v = levelPartialContentTargetLabel partition data c b := by
  classical
  change levelGraftRelation data (levelPartialGraftEncode partition a.val) (levelPartialGraftEncode partition v) ↔ _
  rw [level_partial_graft_encode_cone partition c a]
  constructor
  · rintro (⟨b, targetNonroot, edge, same⟩ | ⟨source, same⟩)
    · have values := congrArg (levelPartialGraftDecode partition) same
      rw [level_partial_graft_decode_encode] at values
      change v = b.val at values
      refine ⟨b, edge, ?_⟩
      simpa only [levelPartialContentTargetLabel, targetNonroot, ite_false] using values
    · have content : data.content c a (data.root c) := by
        rcases source with ⟨equal, _⟩ | ⟨_, edge⟩
        · exact False.elim (nonroot equal)
        · exact edge
      have image : levelPartialGraftEncode partition v =
          levelPartialGraftEncode partition (levelPartialFocusLabel partition data c) :=
        same.trans (level_marked_focus_encode listing partition data seeds ret spec c).symm
      refine ⟨data.root c, content, ?_⟩
      simpa only [levelPartialContentTargetLabel, ite_true] using
        label_iso_injective (levelPartialGraftLabels partition) image
  · rintro ⟨b, edge, same⟩
    have image := (congrArg (levelPartialGraftEncode partition) same).trans
      (level_marked_content_target_encode listing partition data seeds ret spec c b)
    by_cases root : b = data.root c
    · subst b
      exact Or.inr ⟨Or.inr ⟨nonroot, edge⟩, by simpa only [ite_true] using image⟩
    · exact Or.inl ⟨b, root, edge, by simpa only [root, ite_false] using image⟩

include spec in
theorem level_marked_interior_return_shot_iff (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c)
    (nonroot : a ≠ data.root c) :
    (∃ r, ret = some r ∧ levelPartialGraftRelation partition data a.val r) ↔
      ∃ b : LevelPartialFiber partition c, levelPartialContentReturn partition ret c = some b ∧ data.content c a b := by
  constructor
  · rintro ⟨r, returned, edge⟩
    obtain ⟨b, content, same⟩ := (level_marked_interior_outgoing_iff listing partition data seeds ret spec c a nonroot r).mp edge
    have hit := returned.trans (congrArg some same)
    have global : ret = some b.val := Classical.byContradiction (fun absent =>
      (level_marked_content_target_nonreturn_iff listing partition data seeds ret spec c b).mpr absent hit)
    exact ⟨b, (level_partial_content_return_some_iff partition ret c b).mpr global, content⟩
  · rintro ⟨b, returned, edge⟩
    have global := (level_partial_content_return_some_iff partition ret c b).mp returned
    have hit : ret = some (levelPartialContentTargetLabel partition data c b) := Classical.byContradiction (fun absent =>
      (level_marked_content_target_nonreturn_iff listing partition data seeds ret spec c b).mp absent global)
    exact ⟨levelPartialContentTargetLabel partition data c b, hit,
      (level_marked_interior_outgoing_iff listing partition data seeds ret spec c a nonroot _).mpr ⟨b, edge, rfl⟩⟩

end ReducibleFlow.Formal

