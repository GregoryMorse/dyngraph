module
public import SelfcoreCountedAOriginalReturnRecovery

@[expose] public section

/-! Equal physical region predicates change only subtype evidence in a
return extraction. Fresh return and ALL original body coordinates stay exact. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def returnRegionPredicateLabels {V : Type u} (S T : V → Prop)
    (regions : ∀ a,S a ↔ T a) : LabelIso {a // S a} {a // T a} where
  forward := fun a => ⟨a.val,(regions a.val).mp a.property⟩
  backward := fun a => ⟨a.val,(regions a.val).mpr a.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def returnRegionPredicateGraphIso {V : Type u} (E : V → V → Prop)
    (S T : V → Prop) (regions : ∀ a,S a ↔ T a) (first : {a // S a}) (second : {a // T a})
    (points : first.val=second.val) : GraphIso (returnRelation E S first) (returnRelation E T second) := by
  let labels := returnRegionPredicateLabels S T regions
  refine ⟨Option.map labels.forward,Option.map labels.backward,?_,?_,?_⟩
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  · intro a b
    cases a with
    | none =>
      cases b with
      | none => exact Iff.rfl
      | some b =>
        constructor
        · intro same; exact Subtype.ext ((congrArg Subtype.val same).trans points)
        · intro same; exact Subtype.ext ((congrArg Subtype.val same).trans points.symm)
    | some a =>
      cases b with
      | some b => exact Iff.rfl
      | none =>
        constructor
        · rintro ⟨b,outside,edge⟩
          exact ⟨b,fun member => outside ((regions b).mpr member),edge⟩
        · rintro ⟨b,outside,edge⟩
          exact ⟨b,fun member => outside ((regions b).mp member),edge⟩

end ReducibleFlow.Formal

