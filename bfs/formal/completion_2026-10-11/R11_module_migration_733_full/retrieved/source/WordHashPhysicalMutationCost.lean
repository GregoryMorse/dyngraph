module
public import WordHashPhysicalUnlinkCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalMutationCost
open WordHashLookupPacket
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashInteriorLookup (fuel)
open WordHashInteriorStore (context)

attribute [local irreducible] WordHashPhysicalLoopCost.bankBudget
  WordHashPhysicalLoopCost.kernelProfile WordHashPhysicalLoopCost.queryProfile
  WordHashStackPhase.runProfile WordHashInteriorKernelCost.queryProfile
  WordHashInteriorKernelCost.callerProfile WordHashInteriorKernelCost.overwriteProfile
  WordHashInteriorKernelCost.putStoredProfile WordHashFlatCaller.charged

def logicalLookupVisits {width : Nat} (state : WordHashFlatCaller.Store width) : Nat :=
  if _hz : (fuel state).val=0 then 0 else
    if WordHashInteriorStore.test WordHashWordLookupLoop.active state then
      1+logicalLookupVisits (WordHashInteriorLookup.step state) else 0
termination_by (fuel state).val
decreasing_by rw [WordHashInteriorLookup.step_fuel,word_value width _ (by have h:=(fuel state).isLt;omega)];omega

theorem logical_lookup_work {width : Nat} (state : WordHashFlatCaller.Store width) :
    logicalLookupVisits state+1≤(WordHashInteriorLookup.profile state).2 := by
  generalize hn : (fuel state).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state).val=0
    · rw [logicalLookupVisits,WordHashInteriorLookup.profile];simp only [hz,dite_true];omega
    · have hd : (fuel (WordHashInteriorLookup.step state)).val<(fuel state).val := by
        rw [WordHashInteriorLookup.step_fuel,word_value width _ (by have h:=(fuel state).isLt;omega)];omega
      have ht:=ih _ hd (WordHashInteriorLookup.step state) rfl
      rw [logicalLookupVisits,WordHashInteriorLookup.profile]
      simp only [hz,dite_false]
      split <;> omega

theorem lookup_visits_equal {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    WordHashPhysicalLoopCost.lookupVisits base physical=logicalLookupVisits logical.store := by
  generalize hn : (fuel logical.store).val=n
  induction n using Nat.strongRecOn generalizing logical physical with
  | ind n ih =>
    subst n
    have hfu : fuel physical.store=fuel logical.store := congrArg (fun regs=>regs (.argument .initialized)) h.registers
    have ht:=WordHashPhysicalLoops.test_equal base capacity logical physical h WordHashWordLookupLoop.active ⟨True.intro,True.intro⟩
    by_cases hz : (fuel logical.store).val=0
    · rw [WordHashPhysicalLoopCost.lookupVisits,logicalLookupVisits]
      simp only [hfu,hz,dite_true]
    · have hd : (fuel (WordHashInteriorLookup.step logical.store)).val<(fuel logical.store).val := by
        rw [WordHashInteriorLookup.step_fuel,word_value width _ (by have h:=(fuel logical.store).isLt;omega)];omega
      have hs:=WordHashPhysicalLoops.step_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
      have hctx:=(WordHashInteriorLookup.step_context logical.store).trans hc
      have hi:=ih _ hd {logical with store:=WordHashInteriorLookup.step logical.store} (WordHashPhysicalLoops.stepRaw base physical) hs hctx rfl
      rw [WordHashPhysicalLoopCost.lookupVisits,logicalLookupVisits]
      simp only [hfu,hz,dite_false,ht]
      split
      · exact congrArg (fun n=>1+n) hi
      · rfl

def queryFactor : Nat := 2*WordHashPhysicalLoopCost.unit+8

theorem lookup_reference_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    (WordHashPhysicalLoopCost.lookupProfile base physical).2≤queryFactor*(WordHashInteriorLookup.profile logical.store).2 := by
  have hp:=WordHashPhysicalLoopCost.lookup_work base physical (by omega)
  have hv:=lookup_visits_equal base capacity start cap initialized live logical physical h hw hc hb hf hword
  rw [hv] at hp
  have hm:=Nat.mul_le_mul_left queryFactor (logical_lookup_work logical.store)
  exact Nat.le_trans hp hm

theorem query_reference_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    (WordHashPhysicalLoopCost.queryProfile base physical).2≤queryFactor*(WordHashInteriorKernelCost.queryProfile logical).2 := by
  let ready : StackState width:={logical with store:=WordHashInteriorLookup.prepared logical.store}
  let entered:=WordHashPhysicalLoopCost.prepareQueryProfile base physical
  have hr : Rep base capacity ready entered.1 := by
    dsimp only [entered]
    rw [WordHashPhysicalLoopCost.prepare_query_erasure]
    exact WordHashPhysicalKernels.prepare_query_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
  have hctx : context ready.store=WordHashWordFields.environment width start cap initialized live :=
    (WordHashInteriorLookup.prepared_context logical.store).trans hc
  have hp:=WordHashPhysicalLoopCost.prepare_query_work base physical (by omega)
  have ht:=lookup_reference_charge base capacity start cap initialized live ready entered.1 hr hw hctx hb hf hword
  have hm:=Nat.mul_le_mul_left queryFactor (WordHashPhysicalLoopCost.query_tail_bound logical.store)
  simp only [Nat.mul_add,Nat.mul_one] at hm
  rw [WordHashInteriorKernelCost.query_charge]
  unfold WordHashPhysicalLoopCost.queryProfile
  change entered.2+(WordHashPhysicalLoopCost.lookupProfile base entered.1).2+2≤_
  change entered.2≤WordHashPhysicalLoopCost.unit at hp
  change (WordHashPhysicalLoopCost.lookupProfile base entered.1).2≤queryFactor*
    (WordHashInteriorLookup.profile (WordHashInteriorLookup.prepared logical.store)).2 at ht
  have he : queryFactor=2*WordHashPhysicalLoopCost.unit+8 := rfl
  omega

theorem query_correct_cost {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity (WordHashInteriorKernelCost.queryProfile logical).1 (WordHashPhysicalLoopCost.queryProfile base physical).1 ∧
      (WordHashPhysicalLoopCost.queryProfile base physical).2≤queryFactor*(WordHashInteriorKernelCost.queryProfile logical).2 := by
  constructor
  · rw [←WordHashInteriorKernelCost.query_profile_erasure,WordHashPhysicalLoopCost.query_erasure]
    exact WordHashPhysicalKernels.query_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
  · exact query_reference_charge base capacity start cap initialized live logical physical h hw hc hb hf hword

theorem query_collision_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project logical.store.heap start cap initialized live))
    (hhash : (WordHashInteriorStore.machine logical.store).packet.query=
      word width (hash (WordHashInteriorStore.machine logical.store).packet.value).val) :
    (WordHashPhysicalLoopCost.queryProfile base physical).2≤(queryFactor*2048)*
      (1+WordHashWordCollisionWork.collisions hash records (WordHashInteriorStore.machine logical.store).packet.value) := by
  have hp:=query_reference_charge base capacity start cap initialized live logical physical h hw hc hb hf hword
  rw [WordHashInteriorKernelCost.query_work,hc] at hp
  have hq:=WordHashWordCollisionWork.query_work start cap initialized live (WordHashInteriorStore.machine logical.store) hash records hr hhash hf
  have hm:=Nat.mul_le_mul_left queryFactor hq
  rw [←Nat.mul_assoc] at hm
  exact Nat.le_trans hp hm

def callerProfile {width : Nat} (code : WordHashCallerIR.Code) (state : State width) : State width × Nat :=
  let result:=WordHashFlatCaller.charged code state.store
  ({state with store:=result.1},result.2+2)

theorem caller_erasure {width : Nat} (code : WordHashCallerIR.Code) (state : State width) :
    (callerProfile code state).1=WordHashPhysicalCaller.raw code state := by
  simp only [callerProfile,WordHashPhysicalCaller.raw,WordHashCompiledDispatch.caller_erasure,←WordHashFlatCaller.run_erasure]

theorem caller_work {width : Nat} (code : WordHashCallerIR.Code) (state : State width) :
    (callerProfile code state).2≤WordHashCallerIR.bound code+2 := by
  have h:=WordHashFlatCaller.work_bound code state.store
  change (WordHashFlatCaller.charged code state.store).2+2≤_
  omega

theorem caller_transport_allowance :
    WordHashCallerIR.bound WordHashCallerIR.saveCode+2≤WordHashPhysicalLoopCost.unit ∧
    WordHashCallerIR.bound WordHashCallerIR.restoreCode+2≤WordHashPhysicalLoopCost.unit := by
  rw [WordHashCallerIR.transport_bounds.1,WordHashCallerIR.transport_bounds.2.1]
  have h:=WordHashPhysicalUnlinkCost.list_allowance
  constructor <;> omega

def overwriteProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let searched:=WordHashPhysicalLoopCost.queryProfile base state
  let inputs:=WordHashStackPhase.runProfile base WordHashInteriorKernelCost.overwriteInputsCode searched.1
  let last:=WordHashPhysicalLoopCost.kernelProfile base .overwrite inputs.1
  (last.1,searched.2+inputs.2+last.2+6)

theorem overwrite_erasure {width : Nat} (base : Nat) (state : State width) :
    (overwriteProfile base state).1=WordHashPhysicalKernels.overwrite base state := by
  simp only [overwriteProfile,WordHashPhysicalLoopCost.kernel_erasure,WordHashPhysicalStack.run_phase_erasure,
    WordHashPhysicalLoopCost.query_erasure,WordHashPhysicalKernels.overwrite,
    WordHashUnlinkMachine.kernel,WordHashPhysicalLoops.kernelRaw]

theorem overwrite_tail_bound {width : Nat} (state : StackState width) :
    (WordHashInteriorKernelCost.queryProfile state).2+1≤(WordHashInteriorKernelCost.overwriteProfile state).2 := by
  unfold WordHashInteriorKernelCost.overwriteProfile
  dsimp only
  omega

def overwriteFactor : Nat := queryFactor+2*WordHashPhysicalLoopCost.unit+6

theorem overwrite_reference_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    (overwriteProfile base physical).2≤overwriteFactor*(WordHashInteriorKernelCost.overwriteProfile logical).2 := by
  let searched:=WordHashPhysicalLoopCost.queryProfile base physical
  let inputs:=WordHashStackPhase.runProfile base WordHashInteriorKernelCost.overwriteInputsCode searched.1
  let last:=WordHashPhysicalLoopCost.kernelProfile base .overwrite inputs.1
  have hq:=query_reference_charge base capacity start cap initialized live logical physical h hw hc hb hf hword
  have hi : inputs.2≤WordHashPhysicalLoopCost.unit := by
    have ht:=WordHashStackPhase.run_work_bound base WordHashInteriorKernelCost.overwriteInputsCode searched.1 (by omega)
    change inputs.2≤512*4 at ht
    exact Nat.le_trans ht (Nat.le_trans (by decide : 512*4≤512*100) WordHashPhysicalUnlinkCost.list_allowance)
  have hl : last.2≤WordHashPhysicalLoopCost.unit :=
    Nat.le_trans (WordHashPhysicalLoopCost.kernel_work base .overwrite inputs.1 (by omega)) WordHashPhysicalLoopCost.kernel_allowance
  have hcq : queryFactor≤overwriteFactor := by unfold overwriteFactor;omega
  have hm:=Nat.mul_le_mul_right (WordHashInteriorKernelCost.queryProfile logical).2 hcq
  have ht:=Nat.mul_le_mul_left overwriteFactor (overwrite_tail_bound logical)
  simp only [Nat.mul_add,Nat.mul_one] at ht
  change searched.2≤queryFactor*(WordHashInteriorKernelCost.queryProfile logical).2 at hq
  change searched.2+inputs.2+last.2+6≤_
  have he : overwriteFactor=queryFactor+2*WordHashPhysicalLoopCost.unit+6 := rfl
  omega

theorem overwrite_correct_cost {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity (WordHashInteriorKernelCost.overwriteProfile logical).1 (overwriteProfile base physical).1 ∧
      (overwriteProfile base physical).2≤overwriteFactor*(WordHashInteriorKernelCost.overwriteProfile logical).2 := by
  constructor
  · rw [←WordHashInteriorKernelCost.overwrite_profile_erasure,overwrite_erasure]
    exact WordHashPhysicalKernels.overwrite_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
  · exact overwrite_reference_charge base capacity start cap initialized live logical physical h hw hc hb hf hword

attribute [local irreducible] callerProfile overwriteProfile

def putProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let saved:=callerProfile WordHashCallerIR.saveCode state
  let searched:=WordHashPhysicalLoopCost.queryProfile base saved.1
  let common:=saved.2+searched.2+4+WordHashWordProgram.testWork WordHashWordPut.missing+1
  if WordHashInteriorStore.test WordHashWordPut.missing searched.1.store then
    if WordHashInteriorStore.test WordHashWordPut.room searched.1.store then
      let restored:=callerProfile WordHashCallerIR.restoreCode searched.1
      let inputs:=WordHashStackPhase.runProfile base WordHashInteriorKernelCost.putInputsCode restored.1
      let added:=WordHashPhysicalLoopCost.kernelProfile base .insert inputs.1
      let last:=WordHashPhysicalLoopCost.kernelProfile base .flag added.1
      (last.1,common+WordHashWordProgram.testWork WordHashWordPut.room+1+restored.2+inputs.2+added.2+last.2+8)
    else
      let last:=WordHashPhysicalLoopCost.kernelProfile base (.finish false) searched.1
      (last.1,common+WordHashWordProgram.testWork WordHashWordPut.room+1+last.2+4)
  else
    let restored:=callerProfile WordHashCallerIR.restoreCode searched.1
    let changed:=overwriteProfile base restored.1
    let last:=WordHashPhysicalLoopCost.kernelProfile base (.finish true) changed.1
    (last.1,common+restored.2+changed.2+last.2+6)

theorem put_erasure {width : Nat} (base : Nat) (state : State width) :
    (putProfile base state).1=WordHashPhysicalKernels.put base state := by
  simp only [putProfile,caller_erasure,WordHashPhysicalLoopCost.query_erasure,overwrite_erasure,
    WordHashPhysicalLoopCost.kernel_erasure,WordHashPhysicalStack.run_phase_erasure,WordHashPhysicalKernels.put,
    WordHashUnlinkMachine.kernel,WordHashPhysicalLoops.kernelRaw]
  split
  · split <;> rfl
  · rfl

theorem put_tail_bound {width : Nat} (state : StackState width) :
    let saved:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.saveCode state
    let searched:=WordHashInteriorKernelCost.queryRaw saved
    let restored:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.restoreCode searched
    (WordHashInteriorKernelCost.queryProfile saved).2+1+
      (if WordHashInteriorStore.test WordHashWordPut.missing searched.store then 0 else
        (WordHashInteriorKernelCost.overwriteProfile restored).2)≤(WordHashInteriorKernelCost.putStoredProfile state).2 := by
  unfold WordHashInteriorKernelCost.putStoredProfile
  simp only [←WordHashInteriorKernelCost.caller_profile_erasure,←WordHashInteriorKernelCost.query_profile_erasure]
  split
  · split <;> omega
  · omega

def putFactor : Nat := queryFactor+overwriteFactor+6*WordHashPhysicalLoopCost.unit+
  WordHashWordProgram.testWork WordHashWordPut.missing+WordHashWordProgram.testWork WordHashWordPut.room+30

theorem put_factor_bounds : queryFactor≤putFactor ∧ overwriteFactor≤putFactor ∧
    6*WordHashPhysicalLoopCost.unit+WordHashWordProgram.testWork WordHashWordPut.missing+
      WordHashWordProgram.testWork WordHashWordPut.room+20≤putFactor := by
  unfold putFactor
  constructor
  · omega
  · constructor <;> omega

theorem put_reference_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    (putProfile base physical).2≤putFactor*(WordHashInteriorKernelCost.putStoredProfile logical).2 := by
  let saved:=callerProfile WordHashCallerIR.saveCode physical
  let searched:=WordHashPhysicalLoopCost.queryProfile base saved.1
  let restored:=callerProfile WordHashCallerIR.restoreCode searched.1
  let inputs:=WordHashStackPhase.runProfile base WordHashInteriorKernelCost.putInputsCode restored.1
  let added:=WordHashPhysicalLoopCost.kernelProfile base .insert inputs.1
  let flagged:=WordHashPhysicalLoopCost.kernelProfile base .flag added.1
  let rejected:=WordHashPhysicalLoopCost.kernelProfile base (.finish false) searched.1
  let changed:=overwriteProfile base restored.1
  let finished:=WordHashPhysicalLoopCost.kernelProfile base (.finish true) changed.1
  let lsaved:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.saveCode logical
  let lsearched:=WordHashInteriorKernelCost.queryRaw lsaved
  let lrestored:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.restoreCode lsearched
  have hsave : Rep base capacity lsaved saved.1 := by
    dsimp only [saved];rw [caller_erasure]
    exact WordHashPhysicalCaller.raw_refines base capacity WordHashCallerIR.saveCode logical physical h
  have hctxs : context lsaved.store=WordHashWordFields.environment width start cap initialized live :=
    (WordHashInteriorKernels.save_context logical.store).trans hc
  have hq : Rep base capacity lsearched searched.1 := by
    dsimp only [searched];rw [WordHashPhysicalLoopCost.query_erasure]
    exact WordHashPhysicalKernels.query_refines base capacity start cap initialized live lsaved saved.1 hsave hw hctxs hb hf hword
  have hctxq:=(WordHashPhysicalKernels.query_context lsaved).trans hctxs
  have hr : Rep base capacity lrestored restored.1 := by
    dsimp only [restored];rw [caller_erasure]
    exact WordHashPhysicalCaller.raw_refines base capacity WordHashCallerIR.restoreCode lsearched searched.1 hq
  have hctxr : context lrestored.store=WordHashWordFields.environment width start cap initialized live :=
    (WordHashInteriorKernels.restore_context lsearched.store).trans hctxq
  have hmissing:=WordHashPhysicalLoops.test_equal base capacity lsearched searched.1 hq WordHashWordPut.missing ⟨True.intro,True.intro⟩
  have hroom:=WordHashPhysicalLoops.test_equal base capacity lsearched searched.1 hq WordHashWordPut.room ⟨True.intro,True.intro⟩
  have hquery:=query_reference_charge base capacity start cap initialized live lsaved saved.1 hsave hw hctxs hb hf hword
  have hover:=overwrite_reference_charge base capacity start cap initialized live lrestored restored.1 hr hw hctxr hb hf hword
  change searched.2≤queryFactor*(WordHashInteriorKernelCost.queryProfile lsaved).2 at hquery
  change changed.2≤overwriteFactor*(WordHashInteriorKernelCost.overwriteProfile lrestored).2 at hover
  have hsw : saved.2≤WordHashPhysicalLoopCost.unit :=
    Nat.le_trans (caller_work WordHashCallerIR.saveCode physical) caller_transport_allowance.1
  have hrw : restored.2≤WordHashPhysicalLoopCost.unit :=
    Nat.le_trans (caller_work WordHashCallerIR.restoreCode searched.1) caller_transport_allowance.2
  have hiw : inputs.2≤WordHashPhysicalLoopCost.unit := by
    have ht:=WordHashStackPhase.run_work_bound base WordHashInteriorKernelCost.putInputsCode restored.1 (by omega)
    change inputs.2≤512*7 at ht
    exact Nat.le_trans ht (Nat.le_trans (by decide : 512*7≤512*100) WordHashPhysicalUnlinkCost.list_allowance)
  have haw : added.2≤WordHashPhysicalLoopCost.unit :=
    Nat.le_trans (WordHashPhysicalLoopCost.kernel_work base .insert inputs.1 (by omega)) WordHashPhysicalLoopCost.kernel_allowance
  have hfw : flagged.2≤WordHashPhysicalLoopCost.unit :=
    Nat.le_trans (WordHashPhysicalLoopCost.kernel_work base .flag added.1 (by omega)) WordHashPhysicalLoopCost.kernel_allowance
  have hnw : rejected.2≤WordHashPhysicalLoopCost.unit :=
    Nat.le_trans (WordHashPhysicalLoopCost.kernel_work base (.finish false) searched.1 (by omega)) WordHashPhysicalLoopCost.kernel_allowance
  have hyw : finished.2≤WordHashPhysicalLoopCost.unit :=
    Nat.le_trans (WordHashPhysicalLoopCost.kernel_work base (.finish true) changed.1 (by omega)) WordHashPhysicalLoopCost.kernel_allowance
  have hqm:=Nat.mul_le_mul_right (WordHashInteriorKernelCost.queryProfile lsaved).2 put_factor_bounds.1
  have hom:=Nat.mul_le_mul_right (WordHashInteriorKernelCost.overwriteProfile lrestored).2 put_factor_bounds.2.1
  have hbudget:=put_tail_bound logical
  change (WordHashInteriorKernelCost.queryProfile lsaved).2+1+
    (if WordHashInteriorStore.test WordHashWordPut.missing lsearched.store then 0 else
      (WordHashInteriorKernelCost.overwriteProfile lrestored).2)≤(WordHashInteriorKernelCost.putStoredProfile logical).2 at hbudget
  have htotal:=Nat.mul_le_mul_left putFactor hbudget
  have hextra:=put_factor_bounds.2.2
  unfold putProfile
  change ((if WordHashInteriorStore.test WordHashWordPut.missing searched.1.store then _ else _) : State width × Nat).2≤_
  rw [hmissing,hroom]
  by_cases hm : WordHashInteriorStore.test WordHashWordPut.missing lsearched.store=true
  · simp only [hm,ite_true] at htotal ⊢
    by_cases hroomyes : WordHashInteriorStore.test WordHashWordPut.room lsearched.store=true
    · simp only [hroomyes,ite_true,Nat.add_zero,Nat.mul_add,Nat.mul_one] at htotal ⊢
      change saved.2+searched.2+4+WordHashWordProgram.testWork WordHashWordPut.missing+1+
        WordHashWordProgram.testWork WordHashWordPut.room+1+restored.2+inputs.2+added.2+flagged.2+8≤_
      omega
    · simp only [hroomyes,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.mul_add,Nat.mul_one] at htotal ⊢
      change saved.2+searched.2+4+WordHashWordProgram.testWork WordHashWordPut.missing+1+
        WordHashWordProgram.testWork WordHashWordPut.room+1+rejected.2+4≤_
      omega
  · simp only [hm,Bool.false_eq_true,ite_false,Nat.mul_add,Nat.mul_one] at htotal ⊢
    change saved.2+searched.2+4+WordHashWordProgram.testWork WordHashWordPut.missing+1+restored.2+changed.2+finished.2+6≤_
    omega

theorem put_correct_cost {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity (WordHashInteriorKernelCost.putStoredProfile logical).1 (putProfile base physical).1 ∧
      (putProfile base physical).2≤putFactor*(WordHashInteriorKernelCost.putStoredProfile logical).2 := by
  constructor
  · rw [←WordHashInteriorKernelCost.put_stored_profile_erasure,put_erasure]
    exact WordHashPhysicalKernels.put_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
  · exact put_reference_charge base capacity start cap initialized live logical physical h hw hc hb hf hword

theorem put_word_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    (putProfile base physical).2≤(putFactor*1024)*(WordHashWordPut.execute (context logical.store)
      (logical.store.registers (.argument .live)) (WordHashInteriorStore.machine logical.store)).work := by
  have hp:=put_reference_charge base capacity start cap initialized live logical physical h hw hc hb hf hword
  have hm:=Nat.mul_le_mul_left putFactor (WordHashInteriorKernelCost.put_work_comparison logical)
  rw [←Nat.mul_assoc] at hm
  exact Nat.le_trans hp hm

theorem put_collision_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project logical.store.heap start cap initialized live))
    (hhash : (WordHashInteriorStore.machine logical.store).packet.query=
      word width (hash (WordHashInteriorStore.machine logical.store).packet.value).val) :
    (putProfile base physical).2≤(putFactor*1024*4096)*
      (1+WordHashWordCollisionWork.collisions hash records (WordHashInteriorStore.machine logical.store).packet.value) := by
  have hp:=put_word_charge base capacity start cap initialized live logical physical h hw hc hb hf hword
  rw [hc] at hp
  have hput:=WordHashWordCollisionWork.put_work start cap initialized live (logical.store.registers (.argument .live))
    (WordHashInteriorStore.machine logical.store) hash records hr hhash hf
  have hm:=Nat.mul_le_mul_left (putFactor*1024) hput
  rw [←Nat.mul_assoc] at hm
  exact Nat.le_trans hp hm

end DynamicLexBFS.WordHashPhysicalMutationCost
