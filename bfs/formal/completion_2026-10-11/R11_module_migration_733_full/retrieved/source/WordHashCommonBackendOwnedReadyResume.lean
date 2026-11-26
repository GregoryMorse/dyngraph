module
public import WordHashCommonBackendOwnedBirth
public import WordHashCommonBackendOwnedRawCaller
public import WordHashCommonBackendOwnedReadyTail

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedReadyResume
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def normalizedReference {width : Nat} (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedRawCaller.reference .normalize physical

def bornReference {width : Nat} (base : Word width) (prepared : Option (Frame width))
    (physical : WordHashPhysicalControl.State width) :=
  let normalized:=normalizedReference physical
  WordHashCommonBackendOwnedBirth.reference base (WordHashFlatABI.view normalized.core.store).frame prepared normalized

def reference {width : Nat} (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (physical : WordHashPhysicalControl.State width) :=
  let born:=bornReference base prepared physical
  WordHashCommonBackendOwnedReadyTail.reference base made prepared born.2 born.1

def combine {S A B C : Type} (normalized : S×Nat) (read : (S×A)×Nat) (born : (S×B)×Nat)
    (tail : (S×C)×Nat) : (S×C)×Nat := (tail.1,normalized.2+read.2+born.2+tail.2)

theorem combine_fields {S A B C : Type} (normalized : S×Nat) (read : (S×A)×Nat) (born : (S×B)×Nat)
    (tail : (S×C)×Nat) :
    (combine normalized read born tail).1=tail.1 ∧
    (combine normalized read born tail).2=normalized.2+read.2+born.2+tail.2 := ⟨rfl,rfl⟩

def run (width : Nat) (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (state : State width) : (State width×Option (Frame width))×Nat :=
  let normalized:=WordHashCommonBackendOwnedRawCaller.run width .normalize state
  let read:=WordHashCommonBackendOwnedFrameRead.run width normalized.1
  let born:=WordHashCommonBackendOwnedBirth.run width base read.1.2 prepared read.1.1
  let tail:=WordHashCommonBackendOwnedReadyTail.run width base made prepared born.1.2 born.1.1
  combine normalized read born tail

def bound : Nat := WordHashCommonROMNativeCall.allowance+347+WordHashCommonBackendOwnedBirth.bound+
  WordHashCommonBackendOwnedReadyTail.bound

def physical {width : Nat} (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (state : WordHashPhysicalStack.State width) :
    WordHashPhysicalStack.State width×Option (Frame width) :=
  let normalized:=WordHashPhysicalCaller.raw WordHashCallerIR.normalizeCode state
  let born:=WordHashPhysicalLifecycle.birth base.val (WordHashFlatABI.view normalized.store).frame prepared normalized
  WordHashCommonBackendOwnedReadyTail.physical base made prepared born.2 born.1

section
attribute [local irreducible] WordHashCommonBackendOwnedBirth.reference WordHashPhysicalLifecycle.birth
  WordHashCommonBackendOwnedReadyTail.reference WordHashCommonBackendOwnedReadyTail.physical

theorem reference_actual (width : Nat) (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (state : WordHashPhysicalControl.State width) :
    ((reference base made prepared state).1.core,(reference base made prepared state).2)=
      physical base made prepared state.core := by
  have born:=WordHashCommonBackendOwnedBirth.reference_actual width base
    (WordHashFlatABI.view (normalizedReference state).core.store).frame prepared (normalizedReference state)
  have tail:=WordHashCommonBackendOwnedReadyTail.reference_actual width base made prepared
    (bornReference base prepared state).2 (bornReference base prepared state).1
  exact tail.trans (congrArg
    (fun pair : WordHashPhysicalStack.State width×Option Bool=>
      WordHashCommonBackendOwnedReadyTail.physical base made prepared pair.2 pair.1) born)
end

attribute [local irreducible] WordHashCommonBackendOwnedRawCaller.run WordHashCommonBackendOwnedFrameRead.run
  WordHashCommonBackendOwnedBirth.run WordHashCommonBackendOwnedReadyTail.run

theorem run_fields (width : Nat) (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (state : State width) :
    let normalized:=WordHashCommonBackendOwnedRawCaller.run width .normalize state
    let read:=WordHashCommonBackendOwnedFrameRead.run width normalized.1
    let born:=WordHashCommonBackendOwnedBirth.run width base read.1.2 prepared read.1.1
    let tail:=WordHashCommonBackendOwnedReadyTail.run width base made prepared born.1.2 born.1.1
    (run width base made prepared state).1=tail.1 ∧
    (run width base made prepared state).2=normalized.2+read.2+born.2+tail.2 := by
  let normalized:=WordHashCommonBackendOwnedRawCaller.run width .normalize state
  let read:=WordHashCommonBackendOwnedFrameRead.run width normalized.1
  let born:=WordHashCommonBackendOwnedBirth.run width base read.1.2 prepared read.1.1
  let tail:=WordHashCommonBackendOwnedReadyTail.run width base made prepared born.1.2 born.1.1
  exact combine_fields normalized read born tail

theorem run_correct_cost (width : Nat) (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width base made prepared state).1.1.current.control (reference base made prepared physical).1 ∧
    Cache width (run width base made prepared state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base made prepared state).1.1 input ∧
    (run width base made prepared state).1.2=(reference base made prepared physical).2 ∧
    (run width base made prepared state).2≤bound := by
  let normalized:=WordHashCommonBackendOwnedRawCaller.run width .normalize state
  let read:=WordHashCommonBackendOwnedFrameRead.run width normalized.1
  let born:=WordHashCommonBackendOwnedBirth.run width base read.1.2 prepared read.1.1
  let tail:=WordHashCommonBackendOwnedReadyTail.run width base made prepared born.1.2 born.1.1
  have hn:=WordHashCommonBackendOwnedRawCaller.run_correct_cost width .normalize state input physical h cache owned
  have hr:=WordHashCommonBackendOwnedFrameRead.run_correct_cost width normalized.1 input
    (normalizedReference physical) hn.1 hn.2.1 hn.2.2.1
  have hb:=WordHashCommonBackendOwnedBirth.run_correct_cost width base read.1.2 prepared read.1.1 input
    (normalizedReference physical) hr.1 hr.2.1 hr.2.2.1 hword
  have sameBorn : WordHashCommonBackendOwnedBirth.reference base read.1.2 prepared (normalizedReference physical)=
      bornReference base prepared physical :=
    congrArg (fun frame=>WordHashCommonBackendOwnedBirth.reference base frame prepared (normalizedReference physical)) hr.2.2.2.1
  rw [sameBorn] at hb
  have ht:=WordHashCommonBackendOwnedReadyTail.run_correct_cost width base made prepared born.1.2 born.1.1 input
    (bornReference base prepared physical).1 hb.1 hb.2.1 hb.2.2.1
  have sameTail : WordHashCommonBackendOwnedReadyTail.reference base made prepared born.1.2
      (bornReference base prepared physical).1=reference base made prepared physical := by
    rw [hb.2.2.2.1]
    rfl
  rw [sameTail] at ht
  have fields:=run_fields width base made prepared state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact ht.1
  · rw [fields.1];exact ht.2.1
  · rw [fields.1];exact ht.2.2.1
  · rw [fields.1];exact ht.2.2.2.1
  · rw [fields.2]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn.2.2.2 hr.2.2.2.2) hb.2.2.2.2) ht.2.2.2.2

theorem run_ready (width : Nat) (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width base made prepared state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base made prepared state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference base made prepared physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedReadyResume
