module
public import WordHashCommonBackendOwnedControlErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedOtherCounters
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendOwnedEraseUnlink (Stable)

def other {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    Word dataWidth×Word dataWidth :=
  (value physical (headCounter (!destination)),value physical (liveCounter (!destination)))

theorem context_other (dataWidth : Nat) (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    other destination (WordHashCommonBackendContextCounters.reference destination physical)=other destination physical := by
  cases destination <;> rfl

theorem found_other (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    other destination (WordHashCommonBackendOwnedFound.reference last base destination input physical)=
      other destination physical := by
  cases destination <;> cases last <;> rfl

theorem inside_other (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    other destination (WordHashCommonBackendOwnedInside.reference base destination input physical)=other destination physical := by
  unfold WordHashCommonBackendOwnedInside.reference
  dsimp only
  split
  · exact context_other dataWidth destination _
  · unfold WordHashCommonBackendOwnedInside.afterLoadReference
    split
    · exact context_other dataWidth destination _
    · unfold WordHashCommonBackendOwnedInside.successReference
      exact (found_other dataWidth _ base destination input _).trans (context_other dataWidth destination _)

theorem controller_other (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    other destination (WordHashCommonBackendOwnedControlErase.reference base destination key input physical)=
      other destination physical := by
  exact inside_other dataWidth base destination input
    (WordHashCommonBackendOwnedControlErase.preparedReference destination key input physical)

theorem state_ext (dataWidth : Nat) (left right : WordHashPhysicalControl.State dataWidth)
    (core : left.core=right.core) (oldHead : left.oldHead=right.oldHead) (oldCount : left.oldCount=right.oldCount)
    (newHead : left.newHead=right.newHead) (newCount : left.newCount=right.newCount) : left=right := by
  cases left
  cases right
  cases core
  cases oldHead
  cases oldCount
  cases newHead
  cases newCount
  rfl

def packed {dataWidth : Nat} (destination : Bool) (before : WordHashPhysicalControl.State dataWidth)
    (outcome : WordHashPhysicalErase.Outcome dataWidth) : WordHashPhysicalControl.State dataWidth :=
  if destination then {before with core:=outcome.state,newHead:=outcome.heads,newCount:=outcome.lives}
  else {before with core:=outcome.state,oldHead:=outcome.heads,oldCount:=outcome.lives}

theorem packed_reference (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (stable : Stable key) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendOwnedControlErase.reference base destination key input physical=
      packed destination physical (WordHashPhysicalControl.erase base.val input.limit input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
        (WordHashCommonBackendOwnedInput.meaning key input physical) physical.core) := by
  have hc:=WordHashCommonBackendOwnedControlErase.reference_core dataWidth base destination key stable input physical
  have hs:=WordHashCommonBackendOwnedControlErase.reference_counters dataWidth base destination key stable input physical
  have ho:=controller_other dataWidth base destination key input physical
  cases destination with
  | false => exact state_ext dataWidth _ _ hc hs.1 hs.2 (congrArg Prod.fst ho) (congrArg Prod.snd ho)
  | true => exact state_ext dataWidth _ _ hc (congrArg Prod.fst ho) (congrArg Prod.snd ho) hs.1 hs.2

theorem run_correct_packed (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (stable : Stable key) (state : State dataWidth) (ready : WordHashCommonBackendOwnedInput.Ready dataWidth state)
    (hword : 7<2^dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (WordHashCommonBackendOwnedControlErase.run dataWidth base destination key state ready hword).1.current.control
      (packed destination physical (WordHashPhysicalControl.erase base.val input.limit input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
        (WordHashCommonBackendOwnedInput.meaning key input physical) physical.core)) ∧
    Cache dataWidth (WordHashCommonBackendOwnedControlErase.run dataWidth base destination key state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (WordHashCommonBackendOwnedControlErase.run dataWidth base destination key state ready hword).1
      (WordHashCommonBackendOwnedControlErase.outputInput base destination key input physical) ∧
    (WordHashCommonBackendOwnedControlErase.run dataWidth base destination key state ready hword).2≤
      WordHashCommonBackendOwnedControlErase.charge base destination key input physical := by
  have hp:=WordHashCommonBackendOwnedControlErase.run_correct_cost dataWidth base destination key state ready hword
    input physical h cache owned
  refine ⟨?_,hp.2.1,hp.2.2.1,hp.2.2.2⟩
  exact Eq.mp (congrArg (fun target=>Rep
    (WordHashCommonBackendOwnedControlErase.run dataWidth base destination key state ready hword).1.current.control target)
    (packed_reference dataWidth base destination key stable input physical)) hp.1

end DynamicLexBFS.WordHashCommonBackendOwnedOtherCounters
