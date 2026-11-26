module
public import WordHashCommonBackendOwnedSelector
public import WordHashCommonBackendOwnedCandidate

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedProducer
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashResidentProducer (Made)

def bind {S B T : Type} (selected : (S×Option B)×Nat) (candidate : B→S→(S×Option T)×Nat) :
    (S×Option T)×Nat :=
  match selected.1.2 with
  | none => ((selected.1.1,none),selected.2+1)
  | some bits =>
    let made:=candidate bits selected.1.1
    (made.1,selected.2+made.2+1)

theorem bind_correct {S B T : Type} (selected : (S×Option B)×Nat) (candidate : B→S→(S×Option T)×Nat)
    (post : S→Option T→Prop) (firstBound lastBound : Nat)
    (noneCase : selected.1.2=none→post selected.1.1 none)
    (someCase : ∀ bits,selected.1.2=some bits→post (candidate bits selected.1.1).1.1 (candidate bits selected.1.1).1.2)
    (firstCost : selected.2≤firstBound) (lastCost : ∀ bits,(candidate bits selected.1.1).2≤lastBound) :
    post (bind selected candidate).1.1 (bind selected candidate).1.2 ∧
    (bind selected candidate).2≤firstBound+lastBound+1 := by
  cases choice : selected.1.2 with
  | none =>
    simp only [bind,choice]
    exact ⟨noneCase choice,by omega⟩
  | some bits =>
    simp only [bind,choice]
    exact ⟨someCase bits choice,Nat.add_le_add_right (Nat.add_le_add firstCost (lastCost bits)) 1⟩

def run (width : Nat) (base raw : Word width) (state : State width) : (State width×Option (Made width))×Nat :=
  let selected:=WordHashCommonBackendOwnedSelector.run width base state
  bind selected (fun bits current=>WordHashCommonBackendOwnedCandidate.run width base bits raw current)

def reference {width : Nat} (base raw : Word width) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Made width) :=
  let selected:=WordHashCommonBackendOwnedSelector.reference base input physical
  match selected.2 with
  | none => (selected.1,none)
  | some bits => WordHashCommonBackendOwnedCandidate.reference base bits raw selected.1

def bound : Nat := WordHashCommonBackendOwnedSelector.bound+1290+1

theorem reference_actual (width : Nat) (base raw : Word width) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    ((reference base raw input physical).1.core,(reference base raw input physical).2)=
      WordHashPhysicalProducer.produce base.val input.frame raw physical.core := by
  have selected:=WordHashCommonBackendOwnedSelector.reference_actual width base input physical
  unfold reference WordHashPhysicalProducer.produce
  dsimp only
  have core:=congrArg Prod.fst selected
  have value:=congrArg Prod.snd selected
  dsimp only at core value
  rw [←value]
  cases choice : (WordHashCommonBackendOwnedSelector.reference base input physical).2 with
  | none =>
    dsimp only
    exact congrArg (fun state=>(state,none)) core
  | some bits =>
    dsimp only
    rw [←core]
    exact WordHashCommonBackendOwnedCandidate.reference_actual width base bits raw
      (WordHashCommonBackendOwnedSelector.reference base input physical).1

attribute [local irreducible] WordHashCommonBackendOwnedSelector.run
  WordHashCommonBackendOwnedCandidate.run bind

theorem run_correct_cost (width : Nat) (base raw : Word width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width base raw state).1.1.current.control (reference base raw input physical).1 ∧
    Cache width (run width base raw state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base raw state).1.1 input ∧
    (run width base raw state).1.2=(reference base raw input physical).2 ∧ (run width base raw state).2≤bound := by
  have selected:=WordHashCommonBackendOwnedSelector.run_correct_cost width base state input physical h cache owned hword
  have made : ∀ bits,Rep
      (WordHashCommonBackendOwnedCandidate.run width base bits raw (WordHashCommonBackendOwnedSelector.run width base state).1.1).1.1.current.control
        (WordHashCommonBackendOwnedCandidate.reference base bits raw (WordHashCommonBackendOwnedSelector.reference base input physical).1).1 ∧
      Cache width (WordHashCommonBackendOwnedCandidate.run width base bits raw (WordHashCommonBackendOwnedSelector.run width base state).1.1).1.1.current.control.bank.bank.backend ∧
      OwnedRep (WordHashCommonBackendOwnedCandidate.run width base bits raw (WordHashCommonBackendOwnedSelector.run width base state).1.1).1.1 input ∧
      (WordHashCommonBackendOwnedCandidate.run width base bits raw (WordHashCommonBackendOwnedSelector.run width base state).1.1).1.2=
        (WordHashCommonBackendOwnedCandidate.reference base bits raw (WordHashCommonBackendOwnedSelector.reference base input physical).1).2 ∧
      (WordHashCommonBackendOwnedCandidate.run width base bits raw (WordHashCommonBackendOwnedSelector.run width base state).1.1).2≤1290 := by
    intro bits
    exact WordHashCommonBackendOwnedCandidate.run_correct_cost width base bits raw
      (WordHashCommonBackendOwnedSelector.run width base state).1.1 input
      (WordHashCommonBackendOwnedSelector.reference base input physical).1 selected.1 selected.2.1 selected.2.2.1 hword
  let post : State width→Option (Made width)→Prop:=fun current result=>
    Rep current.current.control (reference base raw input physical).1 ∧
    Cache width current.current.control.bank.bank.backend ∧ OwnedRep current input ∧
    result=(reference base raw input physical).2
  have noneCase : (WordHashCommonBackendOwnedSelector.run width base state).1.2=none→
      post (WordHashCommonBackendOwnedSelector.run width base state).1.1 none := by
    intro choice
    have flag:=selected.2.2.2.1.symm.trans choice
    have same : reference base raw input physical=
        ((WordHashCommonBackendOwnedSelector.reference base input physical).1,none) := by
      unfold reference
      dsimp only
      rw [flag]
    change Rep _ (reference base raw input physical).1 ∧ _ ∧ _ ∧ _
    rw [same]
    exact ⟨selected.1,selected.2.1,selected.2.2.1,rfl⟩
  have someCase : ∀ bits,(WordHashCommonBackendOwnedSelector.run width base state).1.2=some bits→
      post (WordHashCommonBackendOwnedCandidate.run width base bits raw
        (WordHashCommonBackendOwnedSelector.run width base state).1.1).1.1
        (WordHashCommonBackendOwnedCandidate.run width base bits raw
          (WordHashCommonBackendOwnedSelector.run width base state).1.1).1.2 := by
    intro bits choice
    have flag:=selected.2.2.2.1.symm.trans choice
    have same : reference base raw input physical=
        WordHashCommonBackendOwnedCandidate.reference base bits raw
          (WordHashCommonBackendOwnedSelector.reference base input physical).1 := by
      unfold reference
      dsimp only
      rw [flag]
    change Rep _ (reference base raw input physical).1 ∧ _ ∧ _ ∧ _
    rw [same]
    have result:=made bits
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1⟩
  have result:=bind_correct (WordHashCommonBackendOwnedSelector.run width base state)
    (fun bits current=>WordHashCommonBackendOwnedCandidate.run width base bits raw current)
    post WordHashCommonBackendOwnedSelector.bound 1290 noneCase someCase selected.2.2.2.2
    (fun bits=>(made bits).2.2.2.2)
  exact ⟨result.1.1,result.1.2.1,result.1.2.2.1,result.1.2.2.2,result.2⟩

theorem run_ready (width : Nat) (base raw : Word width) (state : State width)
    (ready : Ready width state) (hword : 7<2^width) : Ready width (run width base raw state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base raw state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference base raw input physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedProducer
