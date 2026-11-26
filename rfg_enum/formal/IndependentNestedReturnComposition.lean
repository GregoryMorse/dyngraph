module
public import SelfcoreLiteralNativeRetainedTagRecovery

@[expose] public section

/-! Lossless composition of actual return extraction on arbitrary nested
physical body carriers. The outer artificial return accounts for every
original exit outside the outer carrier; it is never an inner body vertex. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def independentNestedReturnBodyLabels {V : Type u} (S P : V → Prop)
    (subset : ∀ a,P a → S a) :
    LabelIso {a : V // P a} {a : Option {v // S v} // match a with | none => False | some v => P v.val} where
  forward := fun a => ⟨some ⟨a.val,subset a.val a.property⟩,a.property⟩
  backward := fun a => match same : a.val with
    | none => False.elim (by have member := a.property; rw [same] at member; exact member)
    | some v => ⟨v.val,by have member := a.property; rw [same] at member; exact member⟩
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨a,member⟩
    cases a with
    | none => exact False.elim member
    | some a => rfl

noncomputable def independentNestedReturnGraphIso {V : Type u} (E : V → V → Prop)
    (S P : V → Prop) (subset : ∀ a,P a → S a) (outerPoint : {a // S a}) (point : {a // P a}) :
  let labels := independentNestedReturnBodyLabels S P subset
  GraphIso (returnRelation E P point)
    (returnRelation (returnRelation E S outerPoint)
      (fun a => match a with | none => False | some v => P v.val) (labels.forward point)) := by
  intro labels
  refine ⟨Option.map labels.forward,Option.map labels.backward,?_,?_,?_⟩
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  · intro a b
    cases a with
    | none =>
      cases b with
      | none => exact Iff.rfl
      | some b => exact ⟨congrArg labels.forward,label_iso_injective labels⟩
    | some a =>
      cases b with
      | some b => exact Iff.rfl
      | none =>
        constructor
        · rintro ⟨target,outside,edge⟩
          by_cases inside : S target
          · exact ⟨some ⟨target,inside⟩,outside,edge⟩
          · exact ⟨none,not_false,⟨target,inside,edge⟩⟩
        · rintro ⟨target,outside,edge⟩
          cases target with
          | none =>
            obtain ⟨original,absent,arc⟩ := edge
            exact ⟨original,fun member => absent (subset original member),arc⟩
          | some target => exact ⟨target.val,outside,edge⟩

theorem independent_nested_return_ALL_original_body_vertices
    {V : Type u} (S P : V → Prop) (subset : ∀ a,P a → S a) (a : {a // P a}) :
    (independentNestedReturnBodyLabels S P subset).forward a=
      ⟨some ⟨a.val,subset a.val a.property⟩,a.property⟩ := rfl

end ReducibleFlow.Formal

