module
public import WordHashPreparedLoops
public import WordHashPhysicalUnlinkCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedQueryCharge
open WordHashLookupPacket
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashInteriorLookup (fuel)
open WordHashInteriorStore (context)

attribute [local irreducible] WordHashPreparedPhase.kernelBudget
  WordHashPreparedLoops.kernelProfile WordHashPreparedLoops.queryProfile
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
    WordHashPreparedLoops.lookupVisits base physical=logicalLookupVisits logical.store := by
  generalize hn : (fuel logical.store).val=n
  induction n using Nat.strongRecOn generalizing logical physical with
  | ind n ih =>
    subst n
    have hfu : fuel physical.store=fuel logical.store := congrArg (fun regs=>regs (.argument .initialized)) h.registers
    have ht:=WordHashPhysicalLoops.test_equal base capacity logical physical h WordHashWordLookupLoop.active ⟨True.intro,True.intro⟩
    by_cases hz : (fuel logical.store).val=0
    · rw [WordHashPreparedLoops.lookupVisits,logicalLookupVisits]
      simp only [hfu,hz,dite_true]
    · have hd : (fuel (WordHashInteriorLookup.step logical.store)).val<(fuel logical.store).val := by
        rw [WordHashInteriorLookup.step_fuel,word_value width _ (by have h:=(fuel logical.store).isLt;omega)];omega
      have hs:=WordHashPhysicalLoops.step_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
      have hctx:=(WordHashInteriorLookup.step_context logical.store).trans hc
      have hi:=ih _ hd {logical with store:=WordHashInteriorLookup.step logical.store} (WordHashPhysicalLoops.stepRaw base physical) hs hctx rfl
      rw [WordHashPreparedLoops.lookupVisits,logicalLookupVisits]
      simp only [hfu,hz,dite_false,ht]
      split
      · exact congrArg (fun n=>1+n) hi
      · rfl

def queryFactor : Nat := 2*WordHashPreparedLoops.unit+8

theorem lookup_reference_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    (WordHashPreparedLoops.lookupProfile base physical).2≤queryFactor*(WordHashInteriorLookup.profile logical.store).2 := by
  have hp:=WordHashPreparedLoops.lookup_work base physical (by omega)
  have hv:=lookup_visits_equal base capacity start cap initialized live logical physical h hw hc hb hf hword
  rw [hv] at hp
  have hm:=Nat.mul_le_mul_left queryFactor (logical_lookup_work logical.store)
  exact Nat.le_trans hp hm

theorem query_reference_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    (WordHashPreparedLoops.queryProfile base physical).2≤queryFactor*(WordHashInteriorKernelCost.queryProfile logical).2 := by
  let ready : StackState width:={logical with store:=WordHashInteriorLookup.prepared logical.store}
  let entered:=WordHashPreparedLoops.prepareQueryProfile base physical
  have hr : Rep base capacity ready entered.1 := by
    dsimp only [entered]
    rw [WordHashPreparedLoops.prepare_query_erasure]
    exact WordHashPhysicalKernels.prepare_query_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
  have hctx : context ready.store=WordHashWordFields.environment width start cap initialized live :=
    (WordHashInteriorLookup.prepared_context logical.store).trans hc
  have hp:=WordHashPreparedLoops.prepare_query_work base physical (by omega)
  have ht:=lookup_reference_charge base capacity start cap initialized live ready entered.1 hr hw hctx hb hf hword
  have hm:=Nat.mul_le_mul_left queryFactor (WordHashPreparedLoops.query_tail_bound logical.store)
  simp only [Nat.mul_add,Nat.mul_one] at hm
  rw [WordHashInteriorKernelCost.query_charge]
  unfold WordHashPreparedLoops.queryProfile
  change entered.2+(WordHashPreparedLoops.lookupProfile base entered.1).2+2≤_
  change entered.2≤WordHashPreparedLoops.unit at hp
  change (WordHashPreparedLoops.lookupProfile base entered.1).2≤queryFactor*
    (WordHashInteriorLookup.profile (WordHashInteriorLookup.prepared logical.store)).2 at ht
  have he : queryFactor=2*WordHashPreparedLoops.unit+8 := rfl
  omega

theorem query_correct_cost {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity (WordHashInteriorKernelCost.queryProfile logical).1 (WordHashPreparedLoops.queryProfile base physical).1 ∧
      (WordHashPreparedLoops.queryProfile base physical).2≤queryFactor*(WordHashInteriorKernelCost.queryProfile logical).2 := by
  constructor
  · rw [←WordHashInteriorKernelCost.query_profile_erasure,WordHashPreparedLoops.query_erasure]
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
    (WordHashPreparedLoops.queryProfile base physical).2≤(queryFactor*2048)*
      (1+WordHashWordCollisionWork.collisions hash records (WordHashInteriorStore.machine logical.store).packet.value) := by
  have hp:=query_reference_charge base capacity start cap initialized live logical physical h hw hc hb hf hword
  rw [WordHashInteriorKernelCost.query_work,hc] at hp
  have hq:=WordHashWordCollisionWork.query_work start cap initialized live (WordHashInteriorStore.machine logical.store) hash records hr hhash hf
  have hm:=Nat.mul_le_mul_left queryFactor hq
  rw [←Nat.mul_assoc] at hm
  exact Nat.le_trans hp hm

end DynamicLexBFS.WordHashPreparedQueryCharge
