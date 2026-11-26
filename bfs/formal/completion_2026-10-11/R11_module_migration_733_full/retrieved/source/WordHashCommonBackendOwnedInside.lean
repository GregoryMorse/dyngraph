module
public import WordHashCommonBackendOwnedEraseGuards

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedInside
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)

attribute [local irreducible] WordHashCommonBackendOwnedFound.run
  WordHashCommonBackendContextCounters.run WordHashCommonBackendOwnedEraseFront.searched
  WordHashCommonBackendOwnedEraseFront.loaded WordHashCommonBackendOwnedEraseGuards.missing
  WordHashCommonBackendOwnedEraseGuards.loadMissing WordHashCommonBackendOwnedEraseGuards.isLast
  WordHashPhysicalErase.found

theorem found_counters (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    let result:=WordHashCommonBackendOwnedFound.reference last base destination input physical
    value result (headCounter destination)=WordHashPhysicalErase.headCount result.core ∧
    value result (liveCounter destination)=WordHashPhysicalErase.liveCount result.core := by
  cases last with
  | true =>
    unfold WordHashCommonBackendOwnedFound.reference WordHashCommonBackendOwnedFound.tailReference
    dsimp only
    exact WordHashCommonBackendFoundCounters.fixed_counters dataWidth base destination .close _ _
  | false =>
    unfold WordHashCommonBackendOwnedFound.reference WordHashCommonBackendOwnedFound.tailReference
    dsimp only
    exact WordHashCommonBackendFoundCounters.fixed_counters dataWidth base destination .close _ _

def successReference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedFound.reference (WordHashPhysicalErase.isLast physical.core) base destination input
    (WordHashCommonBackendContextCounters.reference destination physical)

theorem success_core (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (successReference base destination input physical).core=
      WordHashPhysicalErase.found (WordHashPhysicalErase.isLast physical.core) base.val input.limit input.frame destination
        (WordHashInteriorStore.context physical.core.store).initialized (WordHashInteriorStore.context physical.core.store).live
        input.packet physical.core := by
  have hf:=WordHashCommonBackendOwnedFound.reference_core dataWidth (WordHashPhysicalErase.isLast physical.core)
    base destination input (WordHashCommonBackendContextCounters.reference destination physical)
  have hc:=WordHashCommonBackendContextCounters.reference_counters dataWidth destination physical
  rw [hc.1,hc.2,WordHashCommonBackendContextCounters.reference_core] at hf
  exact hf

def afterLoadReference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  if WordHashInteriorStore.test WordHashWordErase.loadMissing physical.core.store then
    WordHashCommonBackendContextCounters.reference destination physical
  else successReference base destination input physical

def afterLoadInput {dataWidth : Nat} (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  if WordHashInteriorStore.test WordHashWordErase.loadMissing physical.core.store then input else
    WordHashCommonBackendOwnedFound.capturedInput input (WordHashCommonBackendContextCounters.reference destination physical)

def reference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  let queried : WordHashPhysicalControl.State dataWidth:={physical with core:=WordHashPhysicalErase.searched base.val physical.core}
  if WordHashInteriorStore.test WordHashWordErase.missing queried.core.store then
    WordHashCommonBackendContextCounters.reference destination queried else
    let loaded : WordHashPhysicalControl.State dataWidth:={queried with core:=WordHashPhysicalErase.loaded base.val queried.core}
    afterLoadReference base destination input loaded

def outputInput {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  let queried : WordHashPhysicalControl.State dataWidth:={physical with core:=WordHashPhysicalErase.searched base.val physical.core}
  if WordHashInteriorStore.test WordHashWordErase.missing queried.core.store then input else
    afterLoadInput destination input {queried with core:=WordHashPhysicalErase.loaded base.val queried.core}

theorem reference_core (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (reference base destination input physical).core=
      WordHashPhysicalErase.inside base.val input.limit input.frame destination input.packet physical.core := by
  let queried : WordHashPhysicalControl.State dataWidth:={physical with core:=WordHashPhysicalErase.searched base.val physical.core}
  let loaded : WordHashPhysicalControl.State dataWidth:={queried with core:=WordHashPhysicalErase.loaded base.val queried.core}
  by_cases miss : WordHashInteriorStore.test WordHashWordErase.missing (WordHashPhysicalErase.searched base.val physical.core).store=true
  · simpa only [queried,reference,WordHashPhysicalErase.inside,miss,ite_true] using
      (WordHashCommonBackendContextCounters.reference_core dataWidth destination queried)
  · by_cases absent : WordHashInteriorStore.test WordHashWordErase.loadMissing (WordHashPhysicalErase.loaded base.val (WordHashPhysicalErase.searched base.val physical.core)).store=true
    · simpa only [queried,loaded,reference,afterLoadReference,WordHashPhysicalErase.inside,miss,absent,Bool.false_eq_true,ite_false,ite_true] using
        (WordHashCommonBackendContextCounters.reference_core dataWidth destination loaded)
    · simpa only [queried,loaded,reference,afterLoadReference,WordHashPhysicalErase.inside,miss,absent,Bool.false_eq_true,ite_false] using
        (success_core dataWidth base destination input loaded)

theorem reference_counters (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    let outcome:=WordHashPhysicalErase.insideOutcome base.val input.limit input.frame destination input.packet physical.core
    value (reference base destination input physical) (headCounter destination)=outcome.heads ∧
    value (reference base destination input physical) (liveCounter destination)=outcome.lives := by
  let queried : WordHashPhysicalControl.State dataWidth:={physical with core:=WordHashPhysicalErase.searched base.val physical.core}
  let loaded : WordHashPhysicalControl.State dataWidth:={queried with core:=WordHashPhysicalErase.loaded base.val queried.core}
  by_cases miss : WordHashInteriorStore.test WordHashWordErase.missing (WordHashPhysicalErase.searched base.val physical.core).store=true
  · simpa only [queried,reference,WordHashPhysicalErase.insideOutcome,WordHashPhysicalErase.currentOutcome,miss,ite_true] using
      (WordHashCommonBackendContextCounters.reference_counters dataWidth destination queried)
  · by_cases absent : WordHashInteriorStore.test WordHashWordErase.loadMissing (WordHashPhysicalErase.loaded base.val (WordHashPhysicalErase.searched base.val physical.core)).store=true
    · simpa only [queried,loaded,reference,afterLoadReference,WordHashPhysicalErase.insideOutcome,WordHashPhysicalErase.currentOutcome,
        miss,absent,Bool.false_eq_true,ite_false,ite_true] using
        (WordHashCommonBackendContextCounters.reference_counters dataWidth destination loaded)
    · have hf:=found_counters dataWidth (WordHashPhysicalErase.isLast loaded.core) base destination input
        (WordHashCommonBackendContextCounters.reference destination loaded)
      change value (successReference base destination input loaded) (headCounter destination)=
          WordHashPhysicalErase.headCount (successReference base destination input loaded).core ∧
        value (successReference base destination input loaded) (liveCounter destination)=
          WordHashPhysicalErase.liveCount (successReference base destination input loaded).core at hf
      simp only [success_core] at hf
      simpa only [queried,loaded,reference,afterLoadReference,WordHashPhysicalErase.insideOutcome,WordHashPhysicalErase.returnedOutcome,
        miss,absent,Bool.false_eq_true,ite_false] using hf

def afterLoadCharge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  if WordHashInteriorStore.test WordHashWordErase.loadMissing physical.core.store then 15+12+1 else
    15+12+22+WordHashCommonBackendOwnedFound.charge (WordHashPhysicalErase.isLast physical.core) base destination input
      (WordHashCommonBackendContextCounters.reference destination physical)+1

def charge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  let queried : WordHashPhysicalControl.State dataWidth:={physical with core:=WordHashPhysicalErase.searched base.val physical.core}
  if WordHashInteriorStore.test WordHashWordErase.missing queried.core.store then
    WordHashCommonBackendOwnedEraseFront.searchCharge base physical+15+12+1 else
    WordHashCommonBackendOwnedEraseFront.searchCharge base physical+15+(14+WordHashCommonROMNativeCall.allowance)+
      afterLoadCharge base destination input {queried with core:=WordHashPhysicalErase.loaded base.val queried.core}+1

def afterLoaded (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  let absent:=WordHashCommonBackendOwnedEraseGuards.loadMissing dataWidth state
  let absentReady:=WordHashCommonBackendOwnedEraseGuards.load_missing_ready dataWidth state ready
  let synced:=WordHashCommonBackendContextCounters.run dataWidth destination absent.1.1
  let syncedReady:=WordHashCommonBackendContextCounters.run_ready dataWidth destination absent.1.1 absentReady
  if absent.1.2 then (synced.1,absent.2+synced.2+1) else
    let last:=WordHashCommonBackendOwnedEraseGuards.isLast dataWidth synced.1
    let lastReady:=WordHashCommonBackendOwnedEraseGuards.last_ready dataWidth synced.1 syncedReady
    let found:=WordHashCommonBackendOwnedFound.run dataWidth last.1.2 base destination last.1.1 lastReady hword
    (found.1,absent.2+synced.2+last.2+found.2+1)

def ResultSpec (dataWidth : Nat) (result : State dataWidth×Nat)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (budget : Nat) : Prop :=
  Rep result.1.current.control physical ∧ Cache dataWidth result.1.current.control.bank.bank.backend ∧
    OwnedRep result.1 input ∧ result.2≤budget

theorem result_correct_of_eq (dataWidth : Nat) (actual expected : State dataWidth×Nat)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (budget : Nat)
    (same : actual=expected) (correct : ResultSpec dataWidth expected input physical budget) :
    ResultSpec dataWidth actual input physical budget := by
  cases same
  exact correct

theorem after_loaded_missing_eq (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (missing : (WordHashCommonBackendOwnedEraseGuards.loadMissing dataWidth state).1.2=true) :
    let absent:=WordHashCommonBackendOwnedEraseGuards.loadMissing dataWidth state
    let synced:=WordHashCommonBackendContextCounters.run dataWidth destination absent.1.1
    afterLoaded dataWidth base destination state ready hword=(synced.1,absent.2+synced.2+1) := by
  simp only [afterLoaded,missing,ite_true]

theorem after_loaded_found_eq (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (missing : ¬(WordHashCommonBackendOwnedEraseGuards.loadMissing dataWidth state).1.2=true) :
    let absent:=WordHashCommonBackendOwnedEraseGuards.loadMissing dataWidth state
    let absentReady:=WordHashCommonBackendOwnedEraseGuards.load_missing_ready dataWidth state ready
    let synced:=WordHashCommonBackendContextCounters.run dataWidth destination absent.1.1
    let syncedReady:=WordHashCommonBackendContextCounters.run_ready dataWidth destination absent.1.1 absentReady
    let last:=WordHashCommonBackendOwnedEraseGuards.isLast dataWidth synced.1
    let lastReady:=WordHashCommonBackendOwnedEraseGuards.last_ready dataWidth synced.1 syncedReady
    let found:=WordHashCommonBackendOwnedFound.run dataWidth last.1.2 base destination last.1.1 lastReady hword
    afterLoaded dataWidth base destination state ready hword=(found.1,absent.2+synced.2+last.2+found.2+1) := by
  simp only [afterLoaded,missing,Bool.false_eq_true,ite_false]

attribute [local irreducible] afterLoaded

theorem after_loaded_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (afterLoaded dataWidth base destination state ready hword).1.current.control (afterLoadReference base destination input physical) ∧
    Cache dataWidth (afterLoaded dataWidth base destination state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (afterLoaded dataWidth base destination state ready hword).1 (afterLoadInput destination input physical) ∧
    (afterLoaded dataWidth base destination state ready hword).2≤afterLoadCharge base destination input physical := by
  let absent:=WordHashCommonBackendOwnedEraseGuards.loadMissing dataWidth state
  let absentReady:=WordHashCommonBackendOwnedEraseGuards.load_missing_ready dataWidth state ready
  let synced:=WordHashCommonBackendContextCounters.run dataWidth destination absent.1.1
  let syncedReady:=WordHashCommonBackendContextCounters.run_ready dataWidth destination absent.1.1 absentReady
  have hg:=WordHashCommonBackendOwnedEraseGuards.load_missing_correct_cost dataWidth state input physical h cache owned
  have hs:=WordHashCommonBackendContextCounters.run_correct_cost dataWidth destination absent.1.1 input physical hg.1 hg.2.1 hg.2.2.1
  by_cases miss : WordHashInteriorStore.test WordHashWordErase.loadMissing physical.core.store=true
  · have actual : absent.1.2=true := hg.2.2.2.1.trans miss
    change (WordHashCommonBackendOwnedEraseGuards.loadMissing dataWidth state).1.2=true at actual
    apply result_correct_of_eq dataWidth _ _ _ _ _
      (after_loaded_missing_eq dataWidth base destination state ready hword actual)
    change ResultSpec dataWidth (synced.1,absent.2+synced.2+1) _ _ _
    simp only [ResultSpec,afterLoadReference,afterLoadInput,afterLoadCharge,miss,ite_true]
    exact ⟨hs.1,hs.2.1,hs.2.2.1,Nat.add_le_add (Nat.add_le_add hg.2.2.2.2 hs.2.2.2) (Nat.le_refl 1)⟩
  · have actual : ¬absent.1.2=true := by intro same;exact miss (hg.2.2.2.1.symm.trans same)
    change ¬(WordHashCommonBackendOwnedEraseGuards.loadMissing dataWidth state).1.2=true at actual
    let last:=WordHashCommonBackendOwnedEraseGuards.isLast dataWidth synced.1
    let lastReady:=WordHashCommonBackendOwnedEraseGuards.last_ready dataWidth synced.1 syncedReady
    let found:=WordHashCommonBackendOwnedFound.run dataWidth last.1.2 base destination last.1.1 lastReady hword
    let syncPhysical:=WordHashCommonBackendContextCounters.reference destination physical
    have hl:=WordHashCommonBackendOwnedEraseGuards.last_correct_cost dataWidth synced.1 input syncPhysical hs.1 hs.2.1 hs.2.2.1
    have lastEq:=hl.2.2.2.1
    rw [WordHashCommonBackendContextCounters.reference_core] at lastEq
    have hf:=WordHashCommonBackendOwnedFound.run_correct_cost dataWidth last.1.2 base destination last.1.1 lastReady hword
      input syncPhysical hl.1 hl.2.1 hl.2.2.1
    have href:=congrArg (fun decision : Bool=>WordHashCommonBackendOwnedFound.reference decision base destination input syncPhysical) lastEq
    have represented : Rep found.1.current.control (successReference base destination input physical) :=
      Eq.mp (congrArg (fun target=>Rep found.1.current.control target) href) hf.1
    have hcharge:=congrArg (fun decision : Bool=>WordHashCommonBackendOwnedFound.charge decision base destination input syncPhysical) lastEq
    have bounded : found.2≤WordHashCommonBackendOwnedFound.charge (WordHashPhysicalErase.isLast physical.core) base destination input syncPhysical :=
      Eq.mp (congrArg (fun amount : Nat=>found.2≤amount) hcharge) hf.2.2.2
    apply result_correct_of_eq dataWidth _ _ _ _ _
      (after_loaded_found_eq dataWidth base destination state ready hword actual)
    change ResultSpec dataWidth (found.1,absent.2+synced.2+last.2+found.2+1) _ _ _
    simp only [ResultSpec,afterLoadReference,afterLoadInput,afterLoadCharge,miss]
    exact ⟨represented,hf.2.1,hf.2.2.1,
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hg.2.2.2.2 hs.2.2.2) hl.2.2.2.2) bounded) (Nat.le_refl 1)⟩

theorem after_loaded_ready (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (afterLoaded dataWidth base destination state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=after_loaded_correct_cost dataWidth base destination state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,afterLoadInput destination input physical,afterLoadReference base destination input physical,hp.1,hp.2.2.1⟩

def runFrom (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (queried : State dataWidth×Nat)
    (queriedReady : Ready dataWidth queried.1) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  let missing:=WordHashCommonBackendOwnedEraseGuards.missing dataWidth queried.1
  let missingReady:=WordHashCommonBackendOwnedEraseGuards.missing_ready dataWidth queried.1 queriedReady
  if missing.1.2 then
    let synced:=WordHashCommonBackendContextCounters.run dataWidth destination missing.1.1
    (synced.1,queried.2+missing.2+synced.2+1)
  else
    let loaded:=WordHashCommonBackendOwnedEraseFront.loaded dataWidth missing.1.1
    let loadedReady:=WordHashCommonBackendOwnedEraseFront.loaded_ready dataWidth base missing.1.1 missingReady
    let result:=afterLoaded dataWidth base destination loaded.1 loadedReady hword
    (result.1,queried.2+missing.2+loaded.2+result.2+1)

theorem run_missing_eq (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (queried : State dataWidth×Nat) (queriedReady : Ready dataWidth queried.1) (hword : 7<2^dataWidth)
    (absent : (WordHashCommonBackendOwnedEraseGuards.missing dataWidth queried.1).1.2=true) :
    let missing:=WordHashCommonBackendOwnedEraseGuards.missing dataWidth queried.1
    let synced:=WordHashCommonBackendContextCounters.run dataWidth destination missing.1.1
    runFrom dataWidth base destination queried queriedReady hword=(synced.1,queried.2+missing.2+synced.2+1) := by
  simp only [runFrom,absent,ite_true]

theorem run_found_eq (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (queried : State dataWidth×Nat) (queriedReady : Ready dataWidth queried.1) (hword : 7<2^dataWidth)
    (absent : ¬(WordHashCommonBackendOwnedEraseGuards.missing dataWidth queried.1).1.2=true) :
    let missing:=WordHashCommonBackendOwnedEraseGuards.missing dataWidth queried.1
    let missingReady:=WordHashCommonBackendOwnedEraseGuards.missing_ready dataWidth queried.1 queriedReady
    let loaded:=WordHashCommonBackendOwnedEraseFront.loaded dataWidth missing.1.1
    let loadedReady:=WordHashCommonBackendOwnedEraseFront.loaded_ready dataWidth base missing.1.1 missingReady
    let result:=afterLoaded dataWidth base destination loaded.1 loadedReady hword
    runFrom dataWidth base destination queried queriedReady hword=(result.1,queried.2+missing.2+loaded.2+result.2+1) := by
  simp only [runFrom,absent,Bool.false_eq_true,ite_false]

attribute [local irreducible] runFrom

def fromReference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  if WordHashInteriorStore.test WordHashWordErase.missing physical.core.store then
    WordHashCommonBackendContextCounters.reference destination physical else
    afterLoadReference base destination input {physical with core:=WordHashPhysicalErase.loaded base.val physical.core}

def fromInput {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  if WordHashInteriorStore.test WordHashWordErase.missing physical.core.store then input else
    afterLoadInput destination input {physical with core:=WordHashPhysicalErase.loaded base.val physical.core}

def fromCharge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (queryCharge : Nat) : Nat :=
  if WordHashInteriorStore.test WordHashWordErase.missing physical.core.store then queryCharge+15+12+1 else
    queryCharge+15+(14+WordHashCommonROMNativeCall.allowance)+
      afterLoadCharge base destination input {physical with core:=WordHashPhysicalErase.loaded base.val physical.core}+1

theorem run_from_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (queried : State dataWidth×Nat) (queriedReady : Ready dataWidth queried.1) (hword : 7<2^dataWidth)
    (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep queried.1.current.control physical)
    (cache : Cache dataWidth queried.1.current.control.bank.bank.backend) (owned : OwnedRep queried.1 input)
    (queryCharge : Nat) (hq : queried.2≤queryCharge) :
    ResultSpec dataWidth (runFrom dataWidth base destination queried queriedReady hword)
      (fromInput base destination input physical) (fromReference base destination input physical)
      (fromCharge base destination input physical queryCharge) := by
  let missing:=WordHashCommonBackendOwnedEraseGuards.missing dataWidth queried.1
  let missingReady:=WordHashCommonBackendOwnedEraseGuards.missing_ready dataWidth queried.1 queriedReady
  have hg:=WordHashCommonBackendOwnedEraseGuards.missing_correct_cost dataWidth queried.1 input physical h cache owned
  by_cases miss : WordHashInteriorStore.test WordHashWordErase.missing physical.core.store=true
  · have actual : missing.1.2=true := hg.2.2.2.1.trans miss
    change (WordHashCommonBackendOwnedEraseGuards.missing dataWidth queried.1).1.2=true at actual
    have hs:=WordHashCommonBackendContextCounters.run_correct_cost dataWidth destination missing.1.1 input physical hg.1 hg.2.1 hg.2.2.1
    apply result_correct_of_eq dataWidth _ _ _ _ _
      (run_missing_eq dataWidth base destination queried queriedReady hword actual)
    simp only [ResultSpec,fromReference,fromInput,fromCharge,miss,ite_true]
    exact ⟨hs.1,hs.2.1,hs.2.2.1,
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq hg.2.2.2.2) hs.2.2.2) (Nat.le_refl 1)⟩
  · have actual : ¬missing.1.2=true := by intro same;exact miss (hg.2.2.2.1.symm.trans same)
    change ¬(WordHashCommonBackendOwnedEraseGuards.missing dataWidth queried.1).1.2=true at actual
    let loaded:=WordHashCommonBackendOwnedEraseFront.loaded dataWidth missing.1.1
    let loadedReady:=WordHashCommonBackendOwnedEraseFront.loaded_ready dataWidth base missing.1.1 missingReady
    let loadPhysical : WordHashPhysicalControl.State dataWidth:={physical with core:=WordHashPhysicalErase.loaded base.val physical.core}
    have hl:=WordHashCommonBackendOwnedEraseFront.loaded_correct_cost dataWidth base missing.1.1 input physical hg.1 hg.2.1 hg.2.2.1
    have ha:=after_loaded_correct_cost dataWidth base destination loaded.1 loadedReady hword input loadPhysical hl.1 hl.2.1 hl.2.2.1
    apply result_correct_of_eq dataWidth _ _ _ _ _
      (run_found_eq dataWidth base destination queried queriedReady hword actual)
    simp only [ResultSpec,fromReference,fromInput,fromCharge,miss]
    exact ⟨ha.1,ha.2.1,ha.2.2.1,
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq hg.2.2.2.2) hl.2.2.2) ha.2.2.2) (Nat.le_refl 1)⟩

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  runFrom dataWidth base destination
    (WordHashCommonBackendOwnedEraseFront.searched dataWidth base state ready hword)
    (WordHashCommonBackendOwnedEraseFront.searched_ready dataWidth base state ready hword) hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth base destination state ready hword).1.current.control (reference base destination input physical) ∧
    Cache dataWidth (run dataWidth base destination state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base destination state ready hword).1 (outputInput base destination input physical) ∧
    (run dataWidth base destination state ready hword).2≤charge base destination input physical := by
  have hq:=WordHashCommonBackendOwnedEraseFront.searched_correct_cost dataWidth base state ready hword input physical h cache owned
  exact run_from_correct_cost dataWidth base destination
    (WordHashCommonBackendOwnedEraseFront.searched dataWidth base state ready hword)
    (WordHashCommonBackendOwnedEraseFront.searched_ready dataWidth base state ready hword) hword input
    {physical with core:=WordHashPhysicalErase.searched base.val physical.core} hq.1 hq.2.1 hq.2.2.1 _ hq.2.2.2

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base destination state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base destination state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base destination input physical,reference base destination input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedInside
