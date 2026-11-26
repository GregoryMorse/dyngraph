module
public import WordHashCommonBackendContextCounters
public import WordHashCommonBackendEraseStages

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedEraseFront
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready withBackend)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor
  WordHashCommonBackendOwnedStack.profile WordHashCommonBackendQuery.profile

theorem backend_ready (dataWidth : Nat) (state : State dataWidth) (ready : Ready dataWidth state) :
    WordHashCommonBackendCore.Ready dataWidth state.current.control.bank.bank.backend := by
  obtain ⟨cache,_,physical,h,_⟩:=ready
  exact ⟨cache,physical.core,h.1⟩

def backendLive (dataWidth : Nat) (state : State dataWidth) (ready : Ready dataWidth state) :
    WordHashCommonBackendLookupControl.Live dataWidth :=
  ⟨state.current.control.bank.bank.backend,backend_ready dataWidth state ready⟩

def queryResult (dataWidth : Nat) (state : State dataWidth)
    (result : WordHashCommonBackendLookupControl.Live dataWidth×Nat) : State dataWidth×Nat :=
  (withBackend dataWidth state result.1.val,result.2)

theorem query_result_correct (dataWidth : Nat) (state : State dataWidth)
    (result : WordHashCommonBackendLookupControl.Live dataWidth×Nat) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (after : WordHashPhysicalStack.State dataWidth)
    (h : Rep state.current.control physical) (owned : OwnedRep state input)
    (hc : WordHashCommonBackendCore.CoreRep dataWidth result.1.val after) (budget : Nat) (hn : result.2≤budget) :
    Rep (queryResult dataWidth state result).1.current.control {physical with core:=after} ∧
    Cache dataWidth (queryResult dataWidth state result).1.current.control.bank.bank.backend ∧
    OwnedRep (queryResult dataWidth state result).1 input ∧ (queryResult dataWidth state result).2≤budget :=
  ⟨⟨hc,h.2⟩,result.1.property.1,owned,hn⟩

def queried (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  queryResult dataWidth state (WordHashCommonBackendQuery.profile dataWidth base (backendLive dataWidth state ready) hword)

theorem queried_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (owned : OwnedRep state input) :
    Rep (queried dataWidth base state ready hword).1.current.control
      {physical with core:=WordHashPhysicalKernels.query base.val physical.core} ∧
    Cache dataWidth (queried dataWidth base state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (queried dataWidth base state ready hword).1 input ∧
    (queried dataWidth base state ready hword).2≤WordHashCommonROMNativeCall.allowance+30+
      WordHashCommonBackendLookup.factor*(WordHashInteriorLookup.profile
        (WordHashPhysicalKernels.prepareQuery base.val physical.core).store).2 := by
  have hp:=WordHashCommonBackendQuery.run_correct_cost dataWidth base (backendLive dataWidth state ready)
    hword physical.core h.1
  rw [WordHashCommonBackendQuery.run_eq_profile] at hp
  exact query_result_correct dataWidth state
    (WordHashCommonBackendQuery.profile dataWidth base (backendLive dataWidth state ready) hword)
    input physical (WordHashPhysicalKernels.query base.val physical.core) h owned hp.1 _ hp.2

theorem queried_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (queried dataWidth base state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=queried_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ hword input physical h owned
  exact ⟨hp.2.1,input,{physical with core:=WordHashPhysicalKernels.query base.val physical.core},hp.1,hp.2.2.1⟩

def searched (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  let original:=WordHashCommonBackendOwnedStack.profile dataWidth base WordHashInteriorEraseCost.originalCode
    (by repeat' constructor) state
  let originalReady:=WordHashCommonBackendOwnedStack.profile_ready dataWidth base WordHashInteriorEraseCost.originalCode
    (by repeat' constructor) state ready
  let result:=queried dataWidth base original.1 originalReady hword
  (result.1,original.2+result.2)

def searchCharge {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  56+(WordHashCommonROMNativeCall.allowance+30+
    WordHashCommonBackendLookup.factor*(WordHashInteriorLookup.profile
      (WordHashPhysicalKernels.prepareQuery base.val
        (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode physical.core)).store).2)

theorem searched_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (searched dataWidth base state ready hword).1.current.control
      {physical with core:=WordHashPhysicalErase.searched base.val physical.core} ∧
    Cache dataWidth (searched dataWidth base state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (searched dataWidth base state ready hword).1 input ∧
    (searched dataWidth base state ready hword).2≤searchCharge base physical := by
  let original:=WordHashCommonBackendOwnedStack.profile dataWidth base WordHashInteriorEraseCost.originalCode
    (by repeat' constructor) state
  let originalReady:=WordHashCommonBackendOwnedStack.profile_ready dataWidth base WordHashInteriorEraseCost.originalCode
    (by repeat' constructor) state ready
  have hs:=WordHashCommonBackendOwnedStack.profile_correct_cost dataWidth base WordHashInteriorEraseCost.originalCode
    (by repeat' constructor) state input physical h cache owned
  have hq:=queried_correct_cost dataWidth base original.1 originalReady hword input
    (WordHashCommonBackendOwnedStack.reference base WordHashInteriorEraseCost.originalCode physical) hs.1 hs.2.2.1
  have hsBound : original.2≤56 := hs.2.2.2
  exact ⟨hq.1,hq.2.1,hq.2.2.1,Nat.add_le_add hsBound hq.2.2.2⟩

theorem searched_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (searched dataWidth base state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=searched_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,input,{physical with core:=WordHashPhysicalErase.searched base.val physical.core},hp.1,hp.2.2.1⟩

def located (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let result:=WordHashCommonBackendMachine.execute (WordHashCommonBackendEraseStages.locationProgram dataWidth)
    state.current.control.bank.bank.backend
  (withBackend dataWidth state result.1,result.2)

theorem located_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (located dataWidth state).1.current.control {physical with core:=WordHashPhysicalErase.located physical.core} ∧
    Cache dataWidth (located dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (located dataWidth state).1 input ∧ (located dataWidth state).2≤14 := by
  have hp:=WordHashCommonBackendEraseStages.location_core dataWidth state.current.control.bank.bank.backend physical.core h.1 cache
  exact ⟨⟨hp.1,h.2⟩,hp.2.1,owned,hp.2.2⟩

def tail (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let result:=WordHashCommonBackendMachine.execute (.callback .eraseTail) state.current.control.bank.bank.backend
  (withBackend dataWidth state result.1,result.2)

theorem tail_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (tail dataWidth state).1.current.control
      {physical with core:=WordHashPhysicalStack.execute base.val (.wordCode WordHashInteriorErase.tailCode) physical.core} ∧
    Cache dataWidth (tail dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (tail dataWidth state).1 input ∧ (tail dataWidth state).2≤WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendCore.callback_refines dataWidth .eraseTail state.current.control.bank.bank.backend physical.core h.1 cache
  rw [WordHashCommonBackendEraseStages.tail_store] at hp
  have hc : WordHashCommonBackendCore.CoreRep dataWidth
      (WordHashCommonBackendMachine.execute (.callback .eraseTail) state.current.control.bank.bank.backend).1
      (WordHashPhysicalStack.execute base.val (.wordCode WordHashInteriorErase.tailCode) physical.core) := by
    rw [WordHashPhysicalStack.execute_eq_direct]
    exact hp.1
  exact ⟨⟨hc,h.2⟩,hp.2.1,owned,hp.2.2⟩

def loaded (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let slot:=located dataWidth state
  let result:=tail dataWidth slot.1
  (result.1,slot.2+result.2)

theorem loaded_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (loaded dataWidth state).1.current.control {physical with core:=WordHashPhysicalErase.loaded base.val physical.core} ∧
    Cache dataWidth (loaded dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (loaded dataWidth state).1 input ∧ (loaded dataWidth state).2≤14+WordHashCommonROMNativeCall.allowance := by
  have hl:=located_correct_cost dataWidth state input physical h cache owned
  have ht:=tail_correct_cost dataWidth base (located dataWidth state).1 input
    {physical with core:=WordHashPhysicalErase.located physical.core} hl.1 hl.2.1 hl.2.2.1
  exact ⟨ht.1,ht.2.1,ht.2.2.1,Nat.add_le_add hl.2.2.2 ht.2.2.2⟩

theorem loaded_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (loaded dataWidth state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=loaded_correct_cost dataWidth base state input physical h cache owned
  exact ⟨hp.2.1,input,{physical with core:=WordHashPhysicalErase.loaded base.val physical.core},hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedEraseFront
