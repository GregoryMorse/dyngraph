module
public import WordHashCommonBackendBankGuard
public import WordHashCommonBackendLookupStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendEraseStages
open WordHashLookupPacket (Word word)
open WordHashCommonBackendBankState (Live)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendMachine (Program execute)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor

theorem decrement_evaluate (dataWidth : Nat) (expression : WordHashWordProgram.Expr)
    (store : WordHashFlatCaller.Store dataWidth) :
    WordHashInteriorStore.evaluate (.subtract expression (.literal 1)) store=
      word dataWidth ((WordHashInteriorStore.evaluate expression store).val-1) := by
  simp only [WordHashInteriorStore.evaluate_refinement,WordHashErasedWordProgram.evaluate]
  let current:=WordHashErasedWordProgram.evaluate (WordHashInteriorStore.context store)
    (WordHashInteriorStore.machine store) expression
  change word dataWidth (current.val-(word dataWidth 1).val)=word dataWidth (current.val-1)
  by_cases small : 1<2^dataWidth
  · rw [WordHashLookupPacket.word_value dataWidth 1 small]
  · have zero : current.val=0 := by
      have hp:=Nat.two_pow_pos dataWidth
      have hv:=current.isLt
      omega
    simp only [zero,Nat.zero_sub]

theorem stack_ready (dataWidth : Nat) (base : Word dataWidth)
    (code : List WordHashInteriorUnlinkCost.Instruction) (supported : WordHashPhysicalStack.codeOnly code)
    (state : Live dataWidth) : WordHashCommonBackendCore.Ready dataWidth
      (execute (WordHashCommonBackendStackLists.compile dataWidth base code supported) state.val.backend).1 := by
  obtain ⟨cache,physical,h⟩:=WordHashCommonBackendBankState.backend_ready state
  have hp:=WordHashCommonBackendCore.list_refines dataWidth base code supported state.val.backend physical h cache
  exact ⟨hp.2,_,hp.1⟩

def stack (dataWidth : Nat) (base : Word dataWidth)
    (code : List WordHashInteriorUnlinkCost.Instruction) (supported : WordHashPhysicalStack.codeOnly code)
    (state : Live dataWidth) : Live dataWidth×Nat :=
  WordHashCommonBackendBankState.lift dataWidth state
    (execute (WordHashCommonBackendStackLists.compile dataWidth base code supported) state.val.backend)
    (stack_ready dataWidth base code supported state)

theorem stack_refines (dataWidth : Nat) (base : Word dataWidth)
    (code : List WordHashInteriorUnlinkCost.Instruction) (supported : WordHashPhysicalStack.codeOnly code)
    (state : Live dataWidth) (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (stack dataWidth base code supported state).1.val.backend
      (WordHashPhysicalStack.run base.val code physical) ∧
    (stack dataWidth base code supported state).2≤56*code.length := by
  have hp:=WordHashCommonBackendCore.list_refines dataWidth base code supported state.val.backend physical h state.property.1
  exact ⟨hp.1,WordHashCommonBackendStackLists.compile_count dataWidth base code supported state.val.backend⟩

def save (dataWidth : Nat) (base : Word dataWidth) (again : Bool) (state : Live dataWidth) : Live dataWidth×Nat :=
  stack dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state

theorem save_refines (dataWidth : Nat) (base : Word dataWidth) (again : Bool) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (save dataWidth base again state).1.val.backend
      (WordHashPhysicalStack.run base.val (WordHashPhysicalErase.savedCode again) physical) ∧
    (save dataWidth base again state).2≤224 := by
  have hp:=stack_refines dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state physical h
  cases again <;> exact hp

def pop (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth×Nat :=
  stack dataWidth base WordHashInteriorUnlinkCost.popCode (by repeat' constructor) state

theorem pop_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (pop dataWidth base state).1.val.backend
      (WordHashPhysicalStack.run base.val WordHashInteriorUnlinkCost.popCode physical) ∧
    (pop dataWidth base state).2≤224 :=
  stack_refines dataWidth base WordHashInteriorUnlinkCost.popCode (by repeat' constructor) state physical h

def searched (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth×Nat :=
  let original:=stack dataWidth base WordHashInteriorEraseCost.originalCode (by repeat' constructor) state
  let queried:=WordHashCommonBackendBankState.lookup dataWidth base original.1 hword
  (queried.1,original.2+queried.2)

theorem searched_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (searched dataWidth base state hword).1.val.backend (WordHashPhysicalErase.searched base.val physical) ∧
    (searched dataWidth base state hword).2≤56+(WordHashCommonROMNativeCall.allowance+30+
      WordHashCommonBackendLookup.factor*(WordHashInteriorLookup.profile
        (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode physical)).store).2) := by
  have hs:=stack_refines dataWidth base WordHashInteriorEraseCost.originalCode (by repeat' constructor) state physical h
  have hq:=WordHashCommonBackendBankState.lookup_refines dataWidth base
    (stack dataWidth base WordHashInteriorEraseCost.originalCode (by repeat' constructor) state).1 hword _ hs.1
  exact ⟨hq.1,Nat.add_le_add hs.2 hq.2⟩

def locationProgram (dataWidth : Nat) : Program dataWidth :=
  .sequence (WordHashCommonBackendActions.source dataWidth (.register (.packet false .cursor)))
    (.sequence (WordHashCommonBackendActions.bump dataWidth false .value)
      (WordHashCommonBackendActions.copy dataWidth .value .cursor))

theorem location_core (dataWidth : Nat) (state : WordHashCommonBackendMachine.State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (locationProgram dataWidth) state).1 (WordHashPhysicalErase.located physical) ∧
    Cache dataWidth (execute (locationProgram dataWidth) state).1 ∧
    (execute (locationProgram dataWidth) state).2≤14 := by
  obtain ⟨address,value,h⟩:=h
  have hs:=WordHashCommonBackendAtomic.source_refines dataWidth (.register (.packet false .cursor)) state ⟨physical,address,value⟩ h cache
  have hb:=WordHashCommonBackendAtomic.bump_refines dataWidth false .value _ _ hs.1 hs.2
  have hc:=WordHashCommonBackendAtomic.copy_refines dataWidth .value .cursor _ _ hb.1 hb.2
  have hn:=WordHashCommonBackendAtomic.source_count dataWidth (.register (.packet false .cursor)) state
  have location : WordHashPhysicalErase.located physical=
      {physical with cursor:=word dataWidth ((physical.store.registers (.packet false .cursor)).val-1)} := by
    unfold WordHashPhysicalErase.located WordHashInteriorEraseCost.locationExpr
    rw [decrement_evaluate]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [locationProgram,WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state]
    rw [location]
    exact WordHashCommonBackendCore.full_core dataWidth _ _ hc.1
  · rw [locationProgram,WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state]
    exact hc.2
  · rw [locationProgram,WordHashCommonBackendMachine.sequence_count,WordHashCommonBackendMachine.sequence_count,
      WordHashCommonBackendActions.bump_count,WordHashCommonBackendActions.copy_count]
    simp only [Bool.false_eq_true,ite_false]
    omega

theorem located_ready (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonBackendCore.Ready dataWidth
    (execute (locationProgram dataWidth) state.val.backend).1 := by
  obtain ⟨cache,physical,h⟩:=WordHashCommonBackendBankState.backend_ready state
  have hp:=location_core dataWidth state.val.backend physical h cache
  exact ⟨hp.2.1,_,hp.1⟩

def located (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth×Nat :=
  WordHashCommonBackendBankState.lift dataWidth state (execute (locationProgram dataWidth) state.val.backend)
    (located_ready dataWidth state)

theorem located_refines (dataWidth : Nat) (state : Live dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (located dataWidth state).1.val.backend (WordHashPhysicalErase.located physical) ∧
    (located dataWidth state).2≤14 := by
  have hp:=location_core dataWidth state.val.backend physical h state.property.1
  exact ⟨hp.1,hp.2.2⟩

theorem tail_store (dataWidth : Nat) (store : WordHashFlatCaller.Store dataWidth) :
    (WordHashCommonSource.reference (WordHashCommonFamily.source .eraseTail) store).1=
      WordHashInteriorStore.run WordHashInteriorErase.tailCode store := by
  change (WordHashSourcePreparation.ABI (WordHashInteriorLanguage.program WordHashInteriorErase.tailCode) store).1=_
  rw [WordHashSourcePreparation.ABI_erasure,WordHashCompiledDispatch.ABI_erasure] <;> rfl

theorem tail_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (WordHashCommonBackendBankState.call dataWidth .eraseTail state).1.val.backend
      (WordHashPhysicalStack.execute base.val (.wordCode WordHashInteriorErase.tailCode) physical) ∧
    (WordHashCommonBackendBankState.call dataWidth .eraseTail state).2≤WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendBankState.call_refines dataWidth .eraseTail state physical h
  rw [tail_store] at hp
  rw [WordHashPhysicalStack.execute_eq_direct]
  exact hp

def loaded (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth×Nat :=
  let slot:=located dataWidth state
  let tail:=WordHashCommonBackendBankState.call dataWidth .eraseTail slot.1
  (tail.1,slot.2+tail.2)

theorem loaded_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (loaded dataWidth state).1.val.backend (WordHashPhysicalErase.loaded base.val physical) ∧
    (loaded dataWidth state).2≤14+WordHashCommonROMNativeCall.allowance := by
  have hs:=located_refines dataWidth state physical h
  have ht:=tail_refines dataWidth base (located dataWidth state).1 _ hs.1
  exact ⟨ht.1,Nat.add_le_add hs.2 ht.2⟩

def loadMissing (dataWidth : Nat) (state : Live dataWidth) : (Live dataWidth×Bool)×Nat :=
  WordHashCommonBackendBankGuard.guard dataWidth (.register (.packet false .nodeTag)) (.literal 0) .equal state

theorem missing_refines (dataWidth : Nat) (state : Live dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (WordHashCommonBackendBankGuard.missing dataWidth state).1.1.val.backend physical ∧
    (WordHashCommonBackendBankGuard.missing dataWidth state).1.2=WordHashInteriorStore.test WordHashWordErase.missing physical.store ∧
    (WordHashCommonBackendBankGuard.missing dataWidth state).2≤15 :=
  WordHashCommonBackendBankGuard.missing_refines dataWidth state physical h

theorem load_missing_refines (dataWidth : Nat) (state : Live dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (loadMissing dataWidth state).1.1.val.backend physical ∧
    (loadMissing dataWidth state).1.2=WordHashInteriorStore.test WordHashWordErase.loadMissing physical.store ∧
    (loadMissing dataWidth state).2≤15 := by
  have hp:=WordHashCommonBackendBankGuard.guard_refines dataWidth (.register (.packet false .nodeTag)) (.literal 0) .equal state physical h
  have he : WordHashCommonBackendGuard.reference .equal
      (WordHashCommonBackendPairGuard.meaning (.register (.packet false .nodeTag)) physical)
      (WordHashCommonBackendPairGuard.meaning (.literal 0) physical)=
      WordHashInteriorStore.test WordHashWordErase.loadMissing physical.store := by
    rw [WordHashInteriorStore.test_refinement]
    rfl
  exact ⟨hp.1,hp.2.1.trans he,hp.2.2⟩

def lastProfile (dataWidth : Nat) (state : WordHashCommonBackendMachine.State dataWidth) :
    (WordHashCommonBackendMachine.State dataWidth×Bool)×Nat :=
  let prepared:=execute (WordHashCommonBackendPairGuard.prepare dataWidth .cursor (.register (.context .live))) state
  let bumped:=execute (WordHashCommonBackendActions.bump dataWidth false .value) prepared.1
  let operands:=execute (WordHashCommonBackendPairGuard.operands dataWidth) bumped.1
  ((operands.1,WordHashCommonPrimitive.compare .equal (operands.1.machine.core.registers .x)
    (operands.1.machine.core.registers .y)),prepared.2+bumped.2+operands.2+1)

theorem last_profile_refines (dataWidth : Nat) (state : WordHashCommonBackendMachine.State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (lastProfile dataWidth state).1.1 physical ∧
    Cache dataWidth (lastProfile dataWidth state).1.1 ∧
    (lastProfile dataWidth state).1.2=WordHashPhysicalErase.isLast physical ∧
    (lastProfile dataWidth state).2≤22 := by
  let prepared:=(execute (WordHashCommonBackendPairGuard.prepare dataWidth .cursor (.register (.context .live))) state).1
  let bumped:=(execute (WordHashCommonBackendActions.bump dataWidth false .value) prepared).1
  have hp:=WordHashCommonBackendPairGuard.prepare_refines dataWidth .cursor (.register (.context .live)) state physical h cache
  have hb:=WordHashCommonBackendAtomic.bump_refines dataWidth false .value prepared _ hp.1 hp.2
  have hs:=WordHashCommonBackendPairGuard.operands_snapshot dataWidth bumped
  refine ⟨WordHashCommonBackendCore.full_core dataWidth _ _ (WordHashCommonBackendSnapshot.transport_rep hb.1 hs),
    WordHashCommonBackendSnapshot.transport_cache hb.2 hs,?_,?_⟩
  · change WordHashCommonPrimitive.compare .equal
      ((execute (WordHashCommonBackendPairGuard.operands dataWidth) bumped).1.machine.core.registers .x)
      ((execute (WordHashCommonBackendPairGuard.operands dataWidth) bumped).1.machine.core.registers .y)=_
    rw [WordHashCommonBackendPairGuard.operands_left,WordHashCommonBackendPairGuard.operands_right,
      hb.1.fields .address,hb.1.fields .value]
    unfold WordHashPhysicalErase.isLast WordHashInteriorEraseCost.lastSlotExpr
    rw [decrement_evaluate]
    exact WordHashCommonBackendGuard.compare_data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) .equal _ _
  · have hc:=WordHashCommonBackendPairGuard.prepare_count dataWidth .cursor (.register (.context .live)) state
    have ht:=WordHashCommonBackendActions.bump_count dataWidth false .value prepared
    simp only [Bool.false_eq_true,ite_false] at ht
    have ho:=WordHashCommonBackendPairGuard.operands_count dataWidth bumped
    change (execute (WordHashCommonBackendPairGuard.prepare dataWidth .cursor (.register (.context .live))) state).2+
      (execute (WordHashCommonBackendActions.bump dataWidth false .value) prepared).2+
      (execute (WordHashCommonBackendPairGuard.operands dataWidth) bumped).2+1≤22
    omega

theorem last_ready (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonBackendCore.Ready dataWidth
    (lastProfile dataWidth state.val.backend).1.1 := by
  obtain ⟨cache,physical,h⟩:=WordHashCommonBackendBankState.backend_ready state
  have hp:=last_profile_refines dataWidth state.val.backend physical h cache
  exact ⟨hp.2.1,physical,hp.1⟩

def isLast (dataWidth : Nat) (state : Live dataWidth) : (Live dataWidth×Bool)×Nat :=
  WordHashCommonBackendBankGuard.liftGuard dataWidth state (lastProfile dataWidth state.val.backend) (last_ready dataWidth state)

theorem last_refines (dataWidth : Nat) (state : Live dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (isLast dataWidth state).1.1.val.backend physical ∧
    (isLast dataWidth state).1.2=WordHashPhysicalErase.isLast physical ∧
    (isLast dataWidth state).2≤22 := by
  have hp:=last_profile_refines dataWidth state.val.backend physical h state.property.1
  exact ⟨hp.1,hp.2.2.1,hp.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendEraseStages
