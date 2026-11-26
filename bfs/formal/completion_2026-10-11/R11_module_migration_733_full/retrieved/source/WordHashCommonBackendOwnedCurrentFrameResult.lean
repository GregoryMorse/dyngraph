module
public import WordHashCommonBackendOwnedCurrentFrame
public import WordHashCommonBackendOwnedFrameRead

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCurrentFrameResult
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCurrentFrameInput (Action)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def join {S T : Type} (changed : S×Nat) (read : (S×T)×Nat) : (S×T)×Nat :=
  (read.1,changed.2+read.2)

theorem join_fields {S T : Type} (changed : S×Nat) (read : (S×T)×Nat) :
    (join changed read).1=read.1 ∧ (join changed read).2=changed.2+read.2 := ⟨rfl,rfl⟩

def run (width : Nat) (action : Action) (state : State width) : (State width×Frame width)×Nat :=
  let changed:=WordHashCommonBackendOwnedCurrentFrame.run width action state
  let read:=WordHashCommonBackendOwnedFrameRead.run width changed.1
  join changed read

def reference {width : Nat} (action : Action) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Frame width :=
  let changed:=WordHashCommonBackendOwnedCurrentFrame.reference action physical
  (changed,(WordHashFlatABI.view changed.core.store).frame)

def bound : Nat := WordHashCommonBackendOwnedCurrentFrame.bound+347

attribute [local irreducible] WordHashCommonBackendOwnedCurrentFrame.run WordHashCommonBackendOwnedFrameRead.run

theorem run_fields (width : Nat) (action : Action) (state : State width) :
    let changed:=WordHashCommonBackendOwnedCurrentFrame.run width action state
    let read:=WordHashCommonBackendOwnedFrameRead.run width changed.1
    (run width action state).1=read.1 ∧ (run width action state).2=changed.2+read.2 := by
  let changed:=WordHashCommonBackendOwnedCurrentFrame.run width action state
  let read:=WordHashCommonBackendOwnedFrameRead.run width changed.1
  exact join_fields changed read

theorem run_correct_cost (width : Nat) (action : Action) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width action state).1.1.current.control (reference action physical).1 ∧
    Cache width (run width action state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width action state).1.1 input ∧ (run width action state).1.2=(reference action physical).2 ∧
    (run width action state).2≤bound := by
  have changed:=WordHashCommonBackendOwnedCurrentFrame.run_correct_cost width action state input physical h cache owned
  have read:=WordHashCommonBackendOwnedFrameRead.run_correct_cost width
    (WordHashCommonBackendOwnedCurrentFrame.run width action state).1 input
    (WordHashCommonBackendOwnedCurrentFrame.reference action physical) changed.1 changed.2.1 changed.2.2.1
  have fields:=run_fields width action state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact read.1
  · rw [fields.1];exact read.2.1
  · rw [fields.1];exact read.2.2.1
  · rw [fields.1];exact read.2.2.2.1
  · rw [fields.2]
    exact Nat.add_le_add changed.2.2.2 read.2.2.2.2

theorem run_ready (width : Nat) (action : Action) (state : State width) (ready : Ready width state) :
    Ready width (run width action state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width action state input physical h cache owned
  exact ⟨result.2.1,input,(reference action physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCurrentFrameResult
