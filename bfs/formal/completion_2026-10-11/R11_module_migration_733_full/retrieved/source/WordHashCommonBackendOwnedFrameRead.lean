module
public import WordHashCommonBackendOwnedWordRead
public import WordHashPhysicalFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFrameRead
open WordHashLookupPacket (Word word)
open WordHashFlatControl (Frame)
open WordHashFrameReadProgram (Field)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def zeroFrame (width : Nat) : Frame width :=
  ⟨word width 0,word width 0,word width 0,word width 0,word width 0,
   word width 0,word width 0,word width 0,word width 0,word width 0,
   word width 0,word width 0,word width 0,word width 0,word width 0⟩

def copyFields {width : Nat} (values : Field→Word width) : List Field→Frame width→Frame width
  | [],frame => frame
  | field::rest,frame => copyFields values rest (WordHashFrameReadProgram.put frame field (values field))

def values {width : Nat} (physical : WordHashPhysicalControl.State width) (field : Field) : Word width :=
  WordHashCommonBackendPairGuard.meaning (.register (.frame .current field)) physical.core

theorem all_fields (width : Nat) (physical : WordHashPhysicalControl.State width) (initial : Frame width) :
    copyFields (values physical) WordHashCallerIR.fields initial=(WordHashFlatABI.view physical.core.store).frame := rfl

def profile (width : Nat) : List Field→State width→Frame width→(State width×Frame width)×Nat
  | [],state,frame => ((state,frame),1)
  | field::rest,state,frame =>
    let read:=WordHashCommonBackendOwnedWordRead.run width (.register (.frame .current field)) state
    let tail:=profile width rest read.1.1 (WordHashFrameReadProgram.put frame field read.1.2)
    (tail.1,read.2+tail.2+16)

theorem profile_correct_cost (width : Nat) (fields : List Field) (state : State width) (initial : Frame width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (profile width fields state initial).1.1.current.control physical ∧
    Cache width (profile width fields state initial).1.1.current.control.bank.bank.backend ∧
    OwnedRep (profile width fields state initial).1.1 input ∧
    (profile width fields state initial).1.2=copyFields (values physical) fields initial ∧
    (profile width fields state initial).2≤22*fields.length+1 := by
  induction fields generalizing state initial with
  | nil => exact ⟨h,cache,owned,rfl,Nat.le_refl 1⟩
  | cons field rest ih =>
    have read:=WordHashCommonBackendOwnedWordRead.run_correct_cost width (.register (.frame .current field))
      state input physical h cache owned
    have tail:=ih (WordHashCommonBackendOwnedWordRead.run width (.register (.frame .current field)) state).1.1
      (WordHashFrameReadProgram.put initial field
        (WordHashCommonBackendOwnedWordRead.run width (.register (.frame .current field)) state).1.2)
      read.1 read.2.1 read.2.2.1
    refine ⟨tail.1,tail.2.1,tail.2.2.1,?_,?_⟩
    · simpa only [profile,copyFields,read.2.2.2.1,values] using tail.2.2.2.1
    · have first:=read.2.2.2.2;have last:=tail.2.2.2.2
      change (WordHashCommonBackendOwnedWordRead.run width (.register (.frame .current field)) state).2+
        (profile width rest
          (WordHashCommonBackendOwnedWordRead.run width (.register (.frame .current field)) state).1.1
          (WordHashFrameReadProgram.put initial field
            (WordHashCommonBackendOwnedWordRead.run width (.register (.frame .current field)) state).1.2)).2+16≤22*(rest.length+1)+1
      omega

def run (width : Nat) (state : State width) : (State width×Frame width)×Nat :=
  let read:=profile width WordHashCallerIR.fields state (zeroFrame width)
  (read.1,read.2+16)

theorem field_count : WordHashCallerIR.fields.length=15 := rfl

theorem run_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width state).1.1.current.control physical ∧
    Cache width (run width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1.1 input ∧
    (run width state).1.2=(WordHashFlatABI.view physical.core.store).frame ∧ (run width state).2≤347 := by
  have result:=profile_correct_cost width WordHashCallerIR.fields state (zeroFrame width) input physical h cache owned
  rw [all_fields width physical,field_count] at result
  refine ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,?_⟩
  change (profile width WordHashCallerIR.fields state (zeroFrame width)).2+16≤347
  have bounded:=result.2.2.2.2;omega

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) :
    Ready width (run width state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width state input physical h cache owned
  exact ⟨result.2.1,input,physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedFrameRead
