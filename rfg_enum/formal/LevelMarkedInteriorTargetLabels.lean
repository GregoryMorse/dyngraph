module
public import LevelMarkedInteriorOutgoing

@[expose] public section

/-! Interior outgoing target labels give an exact bijection with the
recursive graph's selected non-return targets, using its local return. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

abbrev LevelMarkedInteriorTargets (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c) :=
  {v : V // ret ≠ some v ∧ levelPartialGraftRelation partition data a.val v}

abbrev LevelMarkedInteriorContentTargets (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c) :=
  {b : LevelPartialFiber partition c // levelPartialContentReturn partition ret c ≠ some b ∧ data.content c a b}

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

noncomputable def levelMarkedInteriorTargetLabels (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c)
    (nonroot : a ≠ data.root c) :
    LabelIso (LevelMarkedInteriorTargets partition data ret c a) (LevelMarkedInteriorContentTargets partition data ret c a) where
  forward v :=
    let witness := (level_marked_interior_outgoing_iff listing partition data seeds ret spec c a nonroot v.val).mp v.property.2
    let b := Classical.choose witness
    ⟨b, (not_congr (level_partial_content_return_some_iff partition ret c b)).mpr
      ((level_marked_content_target_nonreturn_iff listing partition data seeds ret spec c b).mp
        ((Classical.choose_spec witness).2 ▸ v.property.1)), (Classical.choose_spec witness).1⟩
  backward b := ⟨levelPartialContentTargetLabel partition data c b.val,
    (level_marked_content_target_nonreturn_iff listing partition data seeds ret spec c b.val).mpr
      ((not_congr (level_partial_content_return_some_iff partition ret c b.val)).mp b.property.1),
    (level_marked_interior_outgoing_iff listing partition data seeds ret spec c a nonroot _).mpr
      ⟨b.val, b.property.2, rfl⟩⟩
  left_inverse v := Subtype.ext (Classical.choose_spec
    ((level_marked_interior_outgoing_iff listing partition data seeds ret spec c a nonroot v.val).mp v.property.2)).2.symm
  right_inverse b := by
    apply Subtype.ext
    apply level_marked_content_target_injective listing partition data seeds ret spec c
    exact (Classical.choose_spec
      ((level_marked_interior_outgoing_iff listing partition data seeds ret spec c a nonroot _).mp
        ((level_marked_interior_outgoing_iff listing partition data seeds ret spec c a nonroot _).mpr
          ⟨b.val, b.property.2, rfl⟩))).2.symm

end ReducibleFlow.Formal

