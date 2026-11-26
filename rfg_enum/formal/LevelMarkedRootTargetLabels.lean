module
public import LevelMarkedRootOutgoing

@[expose] public section

/-! A bijection of actual non-return outgoing target labels with the
recursive target set and the optional, disjoint focus target. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

abbrev LevelMarkedRootTargets (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (c : LevelPartialRoot partition) :=
  {v : V // ret ≠ some v ∧ levelPartialGraftRelation partition data c.val v}

abbrev LevelMarkedRootContentTargets (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (c : LevelPartialRoot partition) :=
  {b : LevelPartialFiber partition c // ret ≠ some b.val ∧ data.content c (data.root c) b}

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

noncomputable def levelMarkedRootTargetEncode (c : LevelPartialRoot partition)
    (v : LevelMarkedRootTargets partition data ret c) :
    Sum (LevelMarkedRootContentTargets partition data ret c) {_u : Unit // data.ownEscape c = true} := by
  classical
  exact if internal : ∃ b : LevelPartialFiber partition c, data.content c (data.root c) b ∧ v.val = b.val then
    .inl ⟨Classical.choose internal, (Classical.choose_spec internal).2 ▸ v.property.1,
      (Classical.choose_spec internal).1⟩
  else .inr ⟨(), (((level_marked_root_outgoing_iff listing partition data seeds ret spec c v.val).mp
    v.property.2).resolve_left internal).1⟩

def levelMarkedRootTargetDecode (c : LevelPartialRoot partition) :
    Sum (LevelMarkedRootContentTargets partition data ret c) {_u : Unit // data.ownEscape c = true} →
      LevelMarkedRootTargets partition data ret c
  | .inl b => ⟨b.val.val, b.property.1,
      (level_marked_root_outgoing_iff listing partition data seeds ret spec c b.val.val).mpr
        (Or.inl ⟨b.val, b.property.2, rfl⟩)⟩
  | .inr own => ⟨levelPartialFocusLabel partition data c,
      level_marked_focus_not_return listing partition data seeds ret spec c,
      (level_marked_root_outgoing_iff listing partition data seeds ret spec c _).mpr
        (Or.inr ⟨own.property, rfl⟩)⟩

theorem level_marked_root_target_decode_encode (c : LevelPartialRoot partition)
    (v : LevelMarkedRootTargets partition data ret c) :
    levelMarkedRootTargetDecode listing partition data seeds ret spec c
      (levelMarkedRootTargetEncode listing partition data seeds ret spec c v) = v := by
  classical
  unfold levelMarkedRootTargetEncode
  split
  · rename_i internal
    apply Subtype.ext
    exact (Classical.choose_spec internal).2.symm
  · rename_i absent
    apply Subtype.ext
    have escape := ((level_marked_root_outgoing_iff listing partition data seeds ret spec c v.val).mp v.property.2).resolve_left absent
    exact escape.2.symm

theorem level_marked_root_target_encode_decode (c : LevelPartialRoot partition)
    (v : Sum (LevelMarkedRootContentTargets partition data ret c) {_u : Unit // data.ownEscape c = true}) :
    levelMarkedRootTargetEncode listing partition data seeds ret spec c
      (levelMarkedRootTargetDecode listing partition data seeds ret spec c v) = v := by
  classical
  cases v with
  | inl b =>
      have internal : ∃ a : LevelPartialFiber partition c, data.content c (data.root c) a ∧ b.val.val = a.val :=
        ⟨b.val, b.property.2, rfl⟩
      dsimp only [levelMarkedRootTargetDecode]
      unfold levelMarkedRootTargetEncode
      split
      · rename_i chosen
        apply congrArg Sum.inl
        apply Subtype.ext
        apply Subtype.ext
        exact (Classical.choose_spec chosen).2.symm
      · rename_i absent
        exact False.elim (absent internal)
  | inr own =>
      have absent : ¬ ∃ b : LevelPartialFiber partition c, data.content c (data.root c) b ∧
          levelPartialFocusLabel partition data c = b.val := by
        rintro ⟨b, _, same⟩
        apply level_marked_focus_outside listing partition data seeds ret spec c
        rw [same]
        exact b.property
      dsimp only [levelMarkedRootTargetDecode]
      unfold levelMarkedRootTargetEncode
      split
      · rename_i chosen
        exact False.elim (absent chosen)
      · apply congrArg (fun bit : {_u : Unit // data.ownEscape c = true} =>
          (Sum.inr bit : Sum (LevelMarkedRootContentTargets partition data ret c) {_u : Unit // data.ownEscape c = true}))
        exact Subtype.ext (Subsingleton.elim _ _)

noncomputable def levelMarkedRootTargetLabels (c : LevelPartialRoot partition) :
    LabelIso (LevelMarkedRootTargets partition data ret c)
      (Sum (LevelMarkedRootContentTargets partition data ret c) {_u : Unit // data.ownEscape c = true}) where
  forward := levelMarkedRootTargetEncode listing partition data seeds ret spec c
  backward := levelMarkedRootTargetDecode listing partition data seeds ret spec c
  left_inverse := level_marked_root_target_decode_encode listing partition data seeds ret spec c
  right_inverse := level_marked_root_target_encode_decode listing partition data seeds ret spec c

end ReducibleFlow.Formal

