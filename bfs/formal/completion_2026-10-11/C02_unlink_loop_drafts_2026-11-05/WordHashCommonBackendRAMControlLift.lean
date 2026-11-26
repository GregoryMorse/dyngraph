module
public import WordHashCommonBackendRAMConditionalCycle

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMControlLift

def pack {S : Type} (P : S→Prop) (result : S×Bool) (ready : P result.1) : {state : S // P state}×Bool :=
  (⟨result.1,ready⟩,result.2)

def nested {S : Type} (P : S→Prop) (Q : {state : S // P state}→Prop)
    (result : S×Bool) (ready : P result.1) (domain : Q ⟨result.1,ready⟩) :
    {state : {value : S // P value} // Q state}×Bool :=
  (⟨⟨result.1,ready⟩,domain⟩,result.2)

theorem ready_transfer {S : Type} (P : S→Prop) (left : S×Bool) (right : S) (flag : Bool)
    (same : left=(right,flag)) (ready : P right) : P left.1 := by
  rw [same]
  exact ready

theorem domain_transfer {S : Type} (P : S→Prop) (Q : {state : S // P state}→Prop)
    (left : S×Bool) (right : {state : S // P state}) (flag : Bool)
    (same : left=(right.val,flag)) (ready : P left.1) (domain : Q right) : Q ⟨left.1,ready⟩ := by
  have value : (⟨left.1,ready⟩ : {state : S // P state})=right := by
    apply Subtype.ext
    exact congrArg Prod.fst same
  rw [value]
  exact domain

theorem pack_eq {S : Type} (P : S→Prop) (left : S×Bool) (ready : P left.1)
    (right : {state : S // P state}×Bool) (same : left=(right.1.val,right.2)) :
    pack P left ready=right := by
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst same
  · change left.2=right.2
    exact congrArg Prod.snd same

theorem nested_eq {S : Type} (P : S→Prop) (Q : {state : S // P state}→Prop)
    (left : S×Bool) (ready : P left.1) (domain : Q ⟨left.1,ready⟩)
    (right : {state : {value : S // P value} // Q state}×Bool)
    (same : left=(right.1.val.val,right.2)) : nested P Q left ready domain=right := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact congrArg Prod.fst same
  · change left.2=right.2
    exact congrArg Prod.snd same

theorem pack_original {S : Type} (P : S→Prop) (result : S×Bool) (ready : P result.1) :
    pack P result ready=(⟨result.1,ready⟩,result.2) := by
  rfl

theorem nested_original {S : Type} (P : S→Prop) (Q : {state : S // P state}→Prop)
    (result : S×Bool) (ready : P result.1) (domain : Q ⟨result.1,ready⟩) :
    nested P Q result ready domain=(⟨⟨result.1,ready⟩,domain⟩,result.2) := by
  rfl

end DynamicLexBFS.WordHashCommonBackendRAMControlLift
