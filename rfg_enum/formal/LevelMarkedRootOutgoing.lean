module
public import LevelMarkedEscapeProduct

@[expose] public section

/-! Literal cone-root outgoing edges on the original carrier: disjoint
recursive-content targets and the one actual focus target. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

def levelPartialFocusLabel (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (c : LevelPartialRoot partition) : V :=
  match data.assembly.focus c with
  | none => h
  | some d => d.val

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_root_encode (c : LevelPartialRoot partition) :
    levelPartialGraftEncode partition c.val = levelGraftConeVertex c (data.root c) := by
  have image := level_partial_graft_encode_cone partition c (data.root c)
  have value : (data.root c).val = c.val := congrArg Subtype.val (spec.roots c)
  rw [value] at image
  exact image

include spec in
theorem level_marked_focus_encode (c : LevelPartialRoot partition) :
    levelPartialGraftEncode partition (levelPartialFocusLabel partition data c) = levelGraftFocusTarget data c := by
  cases focus : data.assembly.focus c with
  | none =>
      simpa only [levelPartialFocusLabel, levelGraftFocusTarget, focus, Option.map_none, levelGraftRepresentative]
        using level_partial_graft_encode_root partition
  | some d =>
      simpa only [levelPartialFocusLabel, levelGraftFocusTarget, focus, Option.map_some, levelGraftRepresentative]
        using level_marked_root_encode listing partition data seeds ret spec d

include spec in
theorem level_marked_focus_outside (c : LevelPartialRoot partition) :
    partition.owner (levelPartialFocusLabel partition data c) ≠ some c.val := by
  intro member
  let b : LevelPartialFiber partition c := ⟨levelPartialFocusLabel partition data c, member⟩
  have image := level_partial_graft_encode_cone partition c b
  rw [level_marked_focus_encode listing partition data seeds ret spec] at image
  apply level_graft_focus_outside_fiber data spec.assembly.1 c
  rw [image]
  rfl

include spec in
theorem level_marked_root_not_return (c : LevelPartialRoot partition) : ret ≠ some c.val := by
  intro returned
  have survives := ((spec.physical c.val returned c c.property).2.2 c).1
  exact survives (level_marked_root_encode listing partition data seeds ret spec c).symm

include spec in
theorem level_marked_focus_not_return (c : LevelPartialRoot partition) :
    ret ≠ some (levelPartialFocusLabel partition data c) := by
  cases focus : data.assembly.focus c with
  | none =>
      change ret ≠ some (match data.assembly.focus c with | none => h | some d => d.val)
      rw [focus]
      intro returned
      exact (spec.properReturn h returned).1 rfl
  | some d =>
      simpa only [levelPartialFocusLabel, focus] using
        level_marked_root_not_return listing partition data seeds ret spec d

include spec in
theorem level_marked_root_outgoing_iff (c : LevelPartialRoot partition) (v : V) :
    levelPartialGraftRelation partition data c.val v ↔
      (∃ b : LevelPartialFiber partition c, data.content c (data.root c) b ∧ v = b.val) ∨
      (data.ownEscape c = true ∧ v = levelPartialFocusLabel partition data c) := by
  change levelGraftRelation data (levelPartialGraftEncode partition c.val) (levelPartialGraftEncode partition v) ↔ _
  rw [level_marked_root_encode listing partition data seeds ret spec c]
  constructor
  · rintro (⟨b, _, edge, same⟩ | ⟨source, same⟩)
    · have values := congrArg (levelPartialGraftDecode partition) same
      rw [level_partial_graft_decode_encode] at values
      exact Or.inl ⟨b, edge, values⟩
    · have own : data.ownEscape c = true := by
        rcases source with ⟨_, own⟩ | ⟨different, _⟩
        · exact own
        · exact False.elim (different rfl)
      have image : levelPartialGraftEncode partition v =
          levelPartialGraftEncode partition (levelPartialFocusLabel partition data c) :=
        same.trans (level_marked_focus_encode listing partition data seeds ret spec c).symm
      exact Or.inr ⟨own, label_iso_injective (levelPartialGraftLabels partition) image⟩
  · rintro (⟨b, edge, same⟩ | ⟨own, same⟩)
    · have different : b ≠ data.root c := by
        intro equal
        rw [equal] at edge
        exact (spec.contents c).2.2.1 _ edge
      exact Or.inl ⟨b, different, edge,
        (congrArg (levelPartialGraftEncode partition) same).trans (level_partial_graft_encode_cone partition c b)⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, own⟩,
        (congrArg (levelPartialGraftEncode partition) same).trans
          (level_marked_focus_encode listing partition data seeds ret spec c)⟩

include spec in
theorem level_marked_root_return_shot_iff (c : LevelPartialRoot partition) :
    (∃ r, ret = some r ∧ levelPartialGraftRelation partition data c.val r) ↔
      (∃ b : LevelPartialFiber partition c, ret = some b.val ∧ data.content c (data.root c) b) := by
  constructor
  · rintro ⟨r, returned, edge⟩
    rcases (level_marked_root_outgoing_iff listing partition data seeds ret spec c r).mp edge with
      ⟨b, content, same⟩ | ⟨_, same⟩
    · exact ⟨b, returned.trans (congrArg some same), content⟩
    · exact False.elim (level_marked_focus_not_return listing partition data seeds ret spec c
        (returned.trans (congrArg some same)))
  · rintro ⟨b, returned, edge⟩
    exact ⟨b.val, returned, (level_marked_root_outgoing_iff listing partition data seeds ret spec c b.val).mpr
      (Or.inl ⟨b, edge, rfl⟩)⟩

end ReducibleFlow.Formal

