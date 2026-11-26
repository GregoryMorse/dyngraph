module
public import WordHashCommonBackendOwnedFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFinishDual
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonBackendOwnedCaller.build
  WordHashCommonBackendOwnedFrame.run WordHashCommonBackendOwnedFrame.bound

theorem capture_correct_cost (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    Rep (WordHashCommonBackendOwnedCaller.build dataWidth state).1.current.control physical ∧
    Cache dataWidth (WordHashCommonBackendOwnedCaller.build dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (WordHashCommonBackendOwnedCaller.build dataWidth state).1 (WordHashCommonBackendIncomingBuild.input physical.core) ∧
    (WordHashCommonBackendOwnedCaller.build dataWidth state).2≤203 := by
  have hb:=WordHashCommonBackendOwnedCaller.build_correct_cost dataWidth state physical.core h.1 cache
  have hp:=WordHashCommonBackendOwnedCaller.build_preserves dataWidth state
  refine ⟨⟨hb.1,?_⟩,hb.2.1,hb.2.2.1,hb.2.2.2⟩
  intro counter
  exact (congrArg (fun counters=>counters counter) hp.2.1).trans (h.2 counter)

theorem input_frame (dataWidth : Nat) (physical : WordHashPhysicalStack.State dataWidth) :
    (WordHashCommonBackendIncomingBuild.input physical).frame=(WordHashFlatABI.view physical.store).frame := rfl

def installed {dataWidth : Nat} (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth := WordHashCommonBackendOwnedFrame.reference .dual input physical

def installedInput {dataWidth : Nat} (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    Input dataWidth := WordHashCommonBackendIncomingBuild.input (installed input physical).core

def reference {dataWidth : Nat} (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedFrame.reference .normalize (installedInput input physical) (installed input physical)

def outputInput {dataWidth : Nat} (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    Input dataWidth := WordHashCommonBackendIncomingBuild.input (reference input physical).core

theorem reference_core (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.Outcome dataWidth) :
    (reference input physical.state).core=(WordHashPhysicalCore.finishDual input.frame physical).core := rfl

theorem reference_frame (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.Outcome dataWidth) :
    (outputInput input physical.state).frame=(WordHashPhysicalCore.finishDual input.frame physical).frame := rfl

def run (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let installed:=WordHashCommonBackendOwnedFrame.run dataWidth .dual state
  let captured:=WordHashCommonBackendOwnedCaller.build dataWidth installed.1
  let normalized:=WordHashCommonBackendOwnedFrame.run dataWidth .normalize captured.1
  let returned:=WordHashCommonBackendOwnedCaller.build dataWidth normalized.1
  (returned.1,installed.2+captured.2+normalized.2+returned.2)

def bound : Nat := WordHashCommonBackendOwnedFrame.bound+203+WordHashCommonBackendOwnedFrame.bound+203

theorem run_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth state).1.current.control (reference input physical) ∧
    Cache dataWidth (run dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth state).1 (outputInput input physical) ∧
    (run dataWidth state).2≤bound := by
  have hd:=WordHashCommonBackendOwnedFrame.run_correct_cost dataWidth .dual state input physical h cache owned
  have hc:=capture_correct_cost dataWidth (WordHashCommonBackendOwnedFrame.run dataWidth .dual state).1
    (installed input physical) hd.1 hd.2.1
  have hn:=WordHashCommonBackendOwnedFrame.run_correct_cost dataWidth .normalize
    (WordHashCommonBackendOwnedCaller.build dataWidth (WordHashCommonBackendOwnedFrame.run dataWidth .dual state).1).1
    (installedInput input physical) (installed input physical) hc.1 hc.2.1 hc.2.2.1
  have hr:=capture_correct_cost dataWidth
    (WordHashCommonBackendOwnedFrame.run dataWidth .normalize
      (WordHashCommonBackendOwnedCaller.build dataWidth (WordHashCommonBackendOwnedFrame.run dataWidth .dual state).1).1).1
    (reference input physical) hn.1 hn.2.1
  exact ⟨hr.1,hr.2.1,hr.2.2.1,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hd.2.2.2 hc.2.2.2) hn.2.2.2) hr.2.2.2⟩

theorem complete_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.Outcome dataWidth) (h : Rep state.current.control physical.state)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    WordHashCommonBackendCore.CoreRep dataWidth (run dataWidth state).1.current.control.bank.bank.backend
      (WordHashPhysicalCore.finishDual input.frame physical).core ∧
    Cache dataWidth (run dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth state).1 (outputInput input physical.state) ∧
    (outputInput input physical.state).frame=(WordHashPhysicalCore.finishDual input.frame physical).frame ∧
    (run dataWidth state).2≤bound := by
  have hp:=run_correct_cost dataWidth state input physical.state h cache owned
  have core:=hp.1.1
  rw [reference_core dataWidth input physical] at core
  exact ⟨core,hp.2.1,hp.2.2.1,reference_frame dataWidth input physical,hp.2.2.2⟩

theorem run_ready (dataWidth : Nat) (state : State dataWidth)
    (ready : WordHashCommonBackendOwnedInput.Ready dataWidth state) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (run dataWidth state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth state input physical h cache owned
  exact ⟨hp.2.1,outputInput input physical,reference input physical,hp.1,hp.2.2.1⟩

def tag {S : Type} (before : (S×Bool)×Nat) (completed : S×Nat) : (S×Bool)×Nat :=
  ((completed.1,before.1.2),before.2+completed.2+1)

theorem tag_fields {S : Type} (before : (S×Bool)×Nat) (completed : S×Nat) :
    (tag before completed).1.1=completed.1 ∧ (tag before completed).1.2=before.1.2 ∧
    (tag before completed).2=before.2+completed.2+1 := ⟨rfl,rfl,rfl⟩

def outcome (dataWidth : Nat) (before : (State dataWidth×Bool)×Nat) : (State dataWidth×Bool)×Nat :=
  tag before (run dataWidth before.1.1)

theorem outcome_fields (dataWidth : Nat) (before : (State dataWidth×Bool)×Nat) :
    (outcome dataWidth before).1.1=(run dataWidth before.1.1).1 ∧
    (outcome dataWidth before).1.2=before.1.2 ∧
    (outcome dataWidth before).2=before.2+(run dataWidth before.1.1).2+1 :=
  tag_fields before (run dataWidth before.1.1)

theorem outcome_eq_previous (dataWidth : Nat) (before : (State dataWidth×Bool)×Nat) :
    outcome dataWidth before=(let completed:=run dataWidth before.1.1
      ((completed.1,before.1.2),before.2+completed.2+1)) := rfl

attribute [local irreducible] tag outcome

theorem outcome_correct_cost (dataWidth : Nat) (before : (State dataWidth×Bool)×Nat)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.Outcome dataWidth)
    (h : Rep before.1.1.current.control physical.state)
    (cache : Cache dataWidth before.1.1.current.control.bank.bank.backend) (owned : OwnedRep before.1.1 input)
    (accepted : before.1.2=physical.accepted) (prior : Nat) (bounded : before.2≤prior) :
    WordHashCommonBackendCore.CoreRep dataWidth (outcome dataWidth before).1.1.current.control.bank.bank.backend
      (WordHashPhysicalCore.finishDual input.frame physical).core ∧
    Cache dataWidth (outcome dataWidth before).1.1.current.control.bank.bank.backend ∧
    OwnedRep (outcome dataWidth before).1.1 (outputInput input physical.state) ∧
    (outputInput input physical.state).frame=(WordHashPhysicalCore.finishDual input.frame physical).frame ∧
    (outcome dataWidth before).1.2=(WordHashPhysicalCore.finishDual input.frame physical).accepted ∧
    (outcome dataWidth before).2≤prior+bound+1 := by
  have hp:=complete_correct_cost dataWidth before.1.1 input physical h cache owned
  have fields:=outcome_fields dataWidth before
  rw [fields.1,fields.2.1,fields.2.2]
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,accepted,
    Nat.add_le_add_right (Nat.add_le_add bounded hp.2.2.2.2) 1⟩

theorem outcome_ready (dataWidth : Nat) (before : (State dataWidth×Bool)×Nat)
    (ready : WordHashCommonBackendOwnedInput.Ready dataWidth before.1.1) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (outcome dataWidth before).1.1 := by
  rw [(outcome_fields dataWidth before).1]
  exact run_ready dataWidth before.1.1 ready

end DynamicLexBFS.WordHashCommonBackendOwnedFinishDual
