module
public import WordHashCommonBackendOwnedCallerContext
public import WordHashCommonBackendOwnedCounterZero
public import WordHashPhysicalBatchStages

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedBatch
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedCallerContext (SameContext)

attribute [local irreducible] WordHashCommonBackendOwnedCounterZero.run
  WordHashCommonBackendOwnedTransfer.run WordHashPhysicalControl.transfer

def nextPhysical {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  (WordHashPhysicalControl.transfer base.val input.limit input.frame input.packet physical).state

def outputInput {dataWidth : Nat} (base : Word dataWidth) :
    Nat→Input dataWidth→WordHashPhysicalControl.State dataWidth→Input dataWidth
  | 0,input,_ => input
  | remaining+1,input,physical =>
    if physical.oldCount.val=0 then input else
      outputInput base remaining (WordHashCommonBackendOwnedTransfer.outputInput base input physical)
        (nextPhysical base input physical)

def charge {dataWidth : Nat} (base : Word dataWidth) :
    Nat→Input dataWidth→WordHashPhysicalControl.State dataWidth→Nat
  | 0,_,_ => 0
  | remaining+1,input,physical =>
    7+(if physical.oldCount.val=0 then 0 else
      WordHashCommonBackendOwnedTransfer.charge base input physical+
        charge base remaining (WordHashCommonBackendOwnedTransfer.outputInput base input physical)
          (nextPhysical base input physical))

theorem stages_same_context (dataWidth : Nat) (base : Word dataWidth) (remaining : Nat)
    (before after : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (same : SameContext before after) :
    WordHashPhysicalBatchStages.stages base.val after.limit after.frame after.packet remaining physical=
      WordHashPhysicalBatchStages.stages base.val before.limit before.frame before.packet remaining physical := by
  rw [same.1,same.2.1,same.2.2]

theorem output_context (dataWidth : Nat) (base : Word dataWidth) (remaining : Nat) :
    ∀ (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth),
      SameContext input (outputInput base remaining input physical) := by
  induction remaining with
  | zero => intro input physical; exact ⟨rfl,rfl,rfl⟩
  | succ remaining ih =>
    intro input physical
    by_cases empty : physical.oldCount.val=0
    · simp only [outputInput,empty,ite_true]
      exact ⟨rfl,rfl,rfl⟩
    · simp only [outputInput,empty,ite_false]
      have first:=WordHashCommonBackendOwnedCallerContext.transfer_output_context dataWidth base input physical
      have rest:=ih (WordHashCommonBackendOwnedTransfer.outputInput base input physical) (nextPhysical base input physical)
      exact ⟨rest.1.trans first.1,rest.2.1.trans first.2.1,rest.2.2.trans first.2.2⟩

def loop {S : Type} {P : S→Prop}
    (check : S→(S×Bool)×Nat) (checkReady : ∀ state, P state→P (check state).1.1)
    (move : (state : S)→P state→(S×Bool)×Nat)
    (moveReady : ∀ state ready, P (move state ready).1.1) :
    Nat→(state : S)→P state→S×Nat
  | 0,state,_ => (state,0)
  | remaining+1,state,ready =>
    let checked:=check state
    let checkedReady:=checkReady state ready
    match checked.1.2 with
    | true => (checked.1.1,checked.2+1)
    | false =>
      let moved:=move checked.1.1 checkedReady
      let movedReady:=moveReady checked.1.1 checkedReady
      let rest:=loop check checkReady move moveReady remaining moved.1.1 movedReady
      (rest.1,checked.2+1+moved.2+rest.2)

def run (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth)
    (remaining : Nat) (state : State dataWidth) (ready : Ready dataWidth state) : State dataWidth×Nat :=
  loop (P:=Ready dataWidth)
    (WordHashCommonBackendOwnedCounterZero.run dataWidth .oldCount)
    (WordHashCommonBackendOwnedCounterZero.run_ready dataWidth .oldCount)
    (fun state ready => WordHashCommonBackendOwnedTransfer.run dataWidth base state ready hword)
    (fun state ready => WordHashCommonBackendOwnedTransfer.run_ready dataWidth base state ready hword)
    remaining state ready

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth) :
    ∀ (remaining : Nat) (state : State dataWidth) (ready : Ready dataWidth state)
      (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth),
      Rep state.current.control physical → Cache dataWidth state.current.control.bank.bank.backend → OwnedRep state input →
      Rep (run dataWidth base hword remaining state ready).1.current.control
        (WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet remaining physical) ∧
      Cache dataWidth (run dataWidth base hword remaining state ready).1.current.control.bank.bank.backend ∧
      OwnedRep (run dataWidth base hword remaining state ready).1 (outputInput base remaining input physical) ∧
      (run dataWidth base hword remaining state ready).2≤charge base remaining input physical := by
  intro remaining
  induction remaining with
  | zero =>
    intro state ready input physical h cache owned
    exact ⟨h,cache,owned,Nat.le_refl 0⟩
  | succ remaining ih =>
    intro state ready input physical h cache owned
    let checked:=WordHashCommonBackendOwnedCounterZero.run dataWidth .oldCount state
    let checkedReady:=WordHashCommonBackendOwnedCounterZero.run_ready dataWidth .oldCount state ready
    have hk:=WordHashCommonBackendOwnedCounterZero.run_correct_cost dataWidth .oldCount state input physical h cache owned
    change Rep checked.1.1.current.control physical ∧ _ ∧ _ ∧
      checked.1.2=decide (physical.oldCount.val=0) ∧ checked.2≤6 at hk
    by_cases empty : physical.oldCount.val=0
    · have test : checked.1.2=true := by simpa only [empty,decide_true] using hk.2.2.2.1
      dsimp only [checked] at test
      simp only [run,loop,test,WordHashPhysicalBatchStages.stages,
        outputInput,charge,empty,ite_true,Nat.add_zero]
      exact ⟨hk.1,hk.2.1,hk.2.2.1,Nat.add_le_add_right hk.2.2.2.2 1⟩
    · have test : checked.1.2=false := by simpa only [empty,decide_false] using hk.2.2.2.1
      dsimp only [checked] at test
      let moved:=WordHashCommonBackendOwnedTransfer.run dataWidth base checked.1.1 checkedReady hword
      let movedReady:=WordHashCommonBackendOwnedTransfer.run_ready dataWidth base checked.1.1 checkedReady hword
      let rest:=run dataWidth base hword remaining moved.1.1 movedReady
      have ht:=WordHashCommonBackendOwnedTransfer.run_correct_cost dataWidth base checked.1.1 checkedReady hword
        input physical hk.1 hk.2.1 hk.2.2.1
      have hi:=ih moved.1.1 movedReady (WordHashCommonBackendOwnedTransfer.outputInput base input physical)
        (nextPhysical base input physical) ht.1 ht.2.1 ht.2.2.1
      have same:=WordHashCommonBackendOwnedCallerContext.transfer_output_context dataWidth base input physical
      rw [stages_same_context dataWidth base remaining input
        (WordHashCommonBackendOwnedTransfer.outputInput base input physical) (nextPhysical base input physical) same] at hi
      have boundChecked : checked.2≤6 := hk.2.2.2.2
      have boundMoved : moved.2≤WordHashCommonBackendOwnedTransfer.charge base input physical := ht.2.2.2.2
      have boundRest : rest.2≤charge base remaining (WordHashCommonBackendOwnedTransfer.outputInput base input physical)
        (nextPhysical base input physical) := hi.2.2.2
      have bounded : checked.2+1+moved.2+rest.2≤7+WordHashCommonBackendOwnedTransfer.charge base input physical+
          charge base remaining (WordHashCommonBackendOwnedTransfer.outputInput base input physical)
            (nextPhysical base input physical) := by omega
      simp only [run,loop,test,WordHashPhysicalBatchStages.stages,
        outputInput,charge,empty,ite_false]
      exact ⟨hi.1,hi.2.1,hi.2.2.1,by simpa only [checked,moved,rest,run,Nat.add_assoc] using bounded⟩

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth)
    (remaining : Nat) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth base hword remaining state ready).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base hword remaining state ⟨cache,input,physical,h,owned⟩ input physical h cache owned
  exact ⟨hp.2.1,outputInput base remaining input physical,
    WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet remaining physical,hp.1,hp.2.2.1⟩

def profile (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth)
    (remaining : Nat) (state : State dataWidth) (ready : Ready dataWidth state) : (State dataWidth×Bool)×Nat :=
  WordHashCommonBackendOwnedDualResult.tag dataWidth true 0 (run dataWidth base hword remaining state ready)

theorem profile_correct_cost (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth)
    (remaining : Nat) (fits : remaining<2^dataWidth) (state : State dataWidth) (ready : Ready dataWidth state)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    let expected:=WordHashPhysicalControl.batch base.val input.limit input.frame (word dataWidth remaining) input.packet physical
    Rep (profile dataWidth base hword remaining state ready).1.1.current.control expected.state ∧
    Cache dataWidth (profile dataWidth base hword remaining state ready).1.1.current.control.bank.bank.backend ∧
    OwnedRep (profile dataWidth base hword remaining state ready).1.1 (outputInput base remaining input physical) ∧
    (profile dataWidth base hword remaining state ready).1.2=expected.accepted ∧
    (profile dataWidth base hword remaining state ready).2≤charge base remaining input physical+1 := by
  have hp:=run_correct_cost dataWidth base hword remaining state ready input physical h cache owned
  have exactBatch:=WordHashPhysicalBatchStages.stages_eq_batch dataWidth base.val input.limit input.frame input.packet remaining physical fits
  rw [←exactBatch]
  have tagged:=WordHashCommonBackendOwnedDualResult.tag_correct_cost dataWidth true 0 0
    (run dataWidth base hword remaining state ready) (outputInput base remaining input physical)
    (WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet remaining physical)
    (charge base remaining input physical) (Nat.le_refl 0) hp
  simpa only [profile,Nat.zero_add] using tagged

end DynamicLexBFS.WordHashCommonBackendOwnedBatch
