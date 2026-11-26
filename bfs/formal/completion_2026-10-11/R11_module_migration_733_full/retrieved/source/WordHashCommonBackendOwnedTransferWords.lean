module
public import WordHashCommonBackendOwnedEraseFront
public import WordHashCommonBackendOwnedErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedTransferWords
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready withBackend)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance

theorem cursor_store (dataWidth : Nat) (store : WordHashFlatCaller.Store dataWidth) :
    (WordHashCommonSource.reference (WordHashCommonFamily.source .cursor) store).1=
      WordHashInteriorStore.run WordHashInteriorControlCost.cursorCode store := by
  change (WordHashSourcePreparation.ABI (WordHashInteriorLanguage.program WordHashInteriorControlCost.cursorCode) store).1=_
  rw [WordHashSourcePreparation.ABI_erasure,WordHashCompiledDispatch.ABI_erasure]
  rfl

def cursor (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let result:=WordHashCommonBackendMachine.execute (.callback .cursor) state.current.control.bank.bank.backend
  (withBackend dataWidth state result.1,result.2)

theorem cursor_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (cursor dataWidth state).1.current.control
      {physical with core:=WordHashPhysicalStack.execute base.val (.wordCode WordHashInteriorControlCost.cursorCode) physical.core} ∧
    Cache dataWidth (cursor dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (cursor dataWidth state).1 input ∧ (cursor dataWidth state).2≤WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendCore.callback_refines dataWidth .cursor
    state.current.control.bank.bank.backend physical.core h.1 cache
  rw [cursor_store] at hp
  rw [WordHashPhysicalStack.execute_eq_direct]
  exact ⟨⟨hp.1,h.2⟩,hp.2.1,owned,hp.2.2⟩

theorem cursor_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) : Ready dataWidth (cursor dataWidth state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=cursor_correct_cost dataWidth base state input physical h cache owned
  exact ⟨hp.2.1,input,
    {physical with core:=WordHashPhysicalStack.execute base.val (.wordCode WordHashInteriorControlCost.cursorCode) physical.core},
    hp.1,hp.2.2.1⟩

def load (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let result:=WordHashCommonBackendMachine.execute (.callback (.kernel .recordLoad)) state.current.control.bank.bank.backend
  (withBackend dataWidth state result.1,result.2)

theorem load_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (load dataWidth state).1.current.control
      {physical with core:=WordHashPhysicalStack.execute base.val (.wordCode WordHashWordRecordLoad.loadCode) physical.core} ∧
    Cache dataWidth (load dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (load dataWidth state).1 input ∧ (load dataWidth state).2≤WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendLookupStep.kernel_refines dataWidth base .recordLoad
    state.current.control.bank.bank.backend physical.core h.1 cache
  exact ⟨⟨hp.1,h.2⟩,hp.2.1,owned,hp.2.2⟩

theorem load_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) : Ready dataWidth (load dataWidth state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=load_correct_cost dataWidth base state input physical h cache owned
  exact ⟨hp.2.1,input,
    {physical with core:=WordHashPhysicalStack.execute base.val (.wordCode WordHashWordRecordLoad.loadCode) physical.core},
    hp.1,hp.2.2.1⟩

def loadedReference {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth :=
  let core:=WordHashPhysicalStack.execute base.val (.wordCode WordHashWordRecordLoad.loadCode) physical.core
  {physical with core:=core}

def reference {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth :=
  let current:=WordHashPhysicalStack.execute base.val (.wordCode WordHashInteriorControlCost.cursorCode) physical.core
  let core:=WordHashPhysicalStack.execute base.val (.wordCode WordHashWordRecordLoad.loadCode) current
  {physical with core:=core}

def finish (dataWidth : Nat) (prepared : State dataWidth×Nat) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedErase.addResult dataWidth prepared.2 (load dataWidth prepared.1)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (prepared : State dataWidth×Nat)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep prepared.1.current.control physical) (cache : Cache dataWidth prepared.1.current.control.bank.bank.backend)
    (owned : OwnedRep prepared.1 input) (prior : Nat) (bounded : prepared.2≤prior) :
    Rep (finish dataWidth prepared).1.current.control (loadedReference base physical) ∧
    Cache dataWidth (finish dataWidth prepared).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth prepared).1 input ∧
    (finish dataWidth prepared).2≤prior+WordHashCommonROMNativeCall.allowance := by
  have hl:=load_correct_cost dataWidth base prepared.1 input physical h cache owned
  exact WordHashCommonBackendOwnedErase.add_result_correct dataWidth prepared.2 prior (load dataWidth prepared.1)
    input (loadedReference base physical) WordHashCommonROMNativeCall.allowance bounded hl

def profile (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  finish dataWidth (cursor dataWidth state)

theorem profile_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (profile dataWidth state).1.current.control (reference base physical) ∧
    Cache dataWidth (profile dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (profile dataWidth state).1 input ∧
    (profile dataWidth state).2≤WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance := by
  have hc:=cursor_correct_cost dataWidth base state input physical h cache owned
  exact finish_correct_cost dataWidth base (cursor dataWidth state) input
    {physical with core:=WordHashPhysicalStack.execute base.val (.wordCode WordHashInteriorControlCost.cursorCode) physical.core}
    hc.1 hc.2.1 hc.2.2.1 WordHashCommonROMNativeCall.allowance hc.2.2.2

theorem profile_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) : Ready dataWidth (profile dataWidth state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=profile_correct_cost dataWidth base state input physical h cache owned
  exact ⟨hp.2.1,input,reference base physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedTransferWords
