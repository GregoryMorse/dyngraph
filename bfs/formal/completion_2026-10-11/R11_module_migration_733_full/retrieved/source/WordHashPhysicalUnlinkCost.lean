module
public import WordHashPhysicalLoopCost
public import WordHashWordCollisionWork

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalUnlinkCost
open WordHashLookupPacket
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashInteriorLookup (fuel)
open WordHashInteriorStore (context)

attribute [local irreducible] WordHashInteriorUnlinkCost.charged
  WordHashPhysicalLoopCost.bankBudget WordHashPhysicalLoopCost.kernelProfile
  WordHashStackPhase.runProfile WordHashPhysicalLoopCost.unlinkProfile
  WordHashWordUnlinkBound.executeChain

-- Logical descent decisions, including the terminal decision. No return stack
-- is supplied and no event count is an input to this observer.
def logicalVisits {width : Nat} (state : StackState width) : Nat :=
  if _hz : (fuel state.store).val=0 then 1 else
    if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state.store then 1 else
      let loaded:={state with store:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store}
      if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store then 1 else
        if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.store then 1 else
          1+logicalVisits (WordHashInteriorUnlinkCost.continueLoaded loaded)
termination_by (fuel state.store).val
decreasing_by
  change (fuel (WordHashInteriorUnlinkCost.descend state).store).val<(fuel state.store).val
  rw [WordHashInteriorUnlinkCost.descend_store,WordHashInteriorUnlink.entered_fuel,
    word_value width _ (by have h:=(fuel state.store).isLt;omega)]
  omega

theorem logical_visits_positive {width : Nat} (state : StackState width) : 1≤logicalVisits state := by
  rw [logicalVisits]
  split
  · omega
  · split
    · omega
    · dsimp only
      split
      · omega
      · split <;> omega

theorem logical_visits_work {width : Nat} (state : StackState width) :
    logicalVisits state≤(WordHashInteriorUnlinkCost.profile state).2 := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state.store).val=0
    · rw [logicalVisits,WordHashInteriorUnlinkCost.profile];simp only [hz,dite_true];omega
    · have hd : (fuel (WordHashInteriorUnlinkCost.descend state).store).val<(fuel state.store).val := by
        rw [WordHashInteriorUnlinkCost.descend_store,WordHashInteriorUnlink.entered_fuel,
          word_value width _ (by have h:=(fuel state.store).isLt;omega)];omega
      have ht:=ih _ hd (WordHashInteriorUnlinkCost.descend state) rfl
      rw [logicalVisits,WordHashInteriorUnlinkCost.profile]
      simp only [hz,dite_false]
      split
      · omega
      · split
        · omega
        · split
          · omega
          · simp only [←WordHashInteriorUnlinkCost.run_erasure,WordHashInteriorUnlinkCost.descend,WordHashInteriorUnlinkCost.continueLoaded] at ht ⊢
            split <;> omega

theorem physical_visits_equation {width : Nat} (base : Nat) (state : State width) :
    WordHashUnlinkMachine.visits base state=
      if (fuel state.store).val=0 then 1 else
        if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state.store then 1 else
          let loaded:=WordHashPhysicalLoops.kernelRaw base .recordLoad state
          if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store then 1 else
            if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.store then 1 else
              1+WordHashUnlinkMachine.visits base (WordHashPhysicalLoops.continueLoaded base loaded) := by
  have hk : ∀ (b : Nat) (k : WordHashBankFootprint.Kernel) (s : State width),
      WordHashUnlinkMachine.kernel b k s=WordHashPhysicalLoops.kernelRaw b k s := fun _ _ _=>rfl
  have hc : ∀ (b : Nat) (s : State width),
      WordHashUnlinkMachine.continueLoaded b s=WordHashPhysicalLoops.continueLoaded b s := fun _ _=>rfl
  by_cases hz : (fuel state.store).val=0
  · have ha : WordHashUnlinkMachine.advance base state=.halt state := by simp [WordHashUnlinkMachine.advance,hz]
    rw [WordHashUnlinkMachine.visits,ha];simp [hz]
  · by_cases hn : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state.store=true
    · have ha : WordHashUnlinkMachine.advance base state=.halt state := by simp [WordHashUnlinkMachine.advance,hz,hn]
      rw [WordHashUnlinkMachine.visits,ha];simp [hz,hn]
    · by_cases hm : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing (WordHashPhysicalLoops.kernelRaw base .recordLoad state).store=true
      · have ha : WordHashUnlinkMachine.advance base state=.halt (WordHashPhysicalLoops.kernelRaw base .recordLoad state) := by
          simp [WordHashUnlinkMachine.advance,hk,hz,hn,hm]
        rw [WordHashUnlinkMachine.visits,ha];simp [hz,hn,hm]
      · by_cases hh : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch (WordHashPhysicalLoops.kernelRaw base .recordLoad state).store=true
        · have ha : WordHashUnlinkMachine.advance base state=.halt (WordHashPhysicalLoops.kernelRaw base .unlinkClear (WordHashPhysicalLoops.kernelRaw base .recordLoad state)) := by
            simp [WordHashUnlinkMachine.advance,hk,hz,hn,hm,hh]
          rw [WordHashUnlinkMachine.visits,ha];simp [hz,hn,hm,hh]
        · have ha : WordHashUnlinkMachine.advance base state=.more (WordHashPhysicalLoops.continueLoaded base (WordHashPhysicalLoops.kernelRaw base .recordLoad state)) := by
            simp [WordHashUnlinkMachine.advance,hk,hc,hz,hn,hm,hh]
          rw [WordHashUnlinkMachine.visits,ha];simp [hz,hn,hm,hh]

theorem physical_visits_equal {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4*(fuel logical.store).val≤capacity) :
    WordHashUnlinkMachine.visits base physical=logicalVisits logical := by
  generalize hn : (fuel logical.store).val=n
  induction n using Nat.strongRecOn generalizing logical physical with
  | ind n ih =>
    subst n
    have hfu : fuel physical.store=fuel logical.store := congrArg (fun regs=>regs (.argument .initialized)) h.registers
    have ht:=WordHashPhysicalLoops.test_equal base capacity logical physical h WordHashWordUnlinkBlocks.isNull ⟨True.intro,True.intro⟩
    by_cases hz : (fuel logical.store).val=0
    · rw [physical_visits_equation,logicalVisits]
      simp only [hfu,hz,ite_true,dite_true]
    · rw [physical_visits_equation,logicalVisits]
      simp only [hfu,hz,ite_false,dite_false,ht]
      by_cases hnul : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull logical.store=true
      · simp only [hnul,ite_true]
      · simp only [hnul,Bool.false_eq_true,ite_false]
        let loaded : StackState width:={logical with store:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode logical.store}
        let actual:=WordHashPhysicalLoops.kernelRaw base .recordLoad physical
        have hl : Rep base capacity loaded actual := WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .recordLoad logical physical h hw hc hb hf hword
        have hctx : context loaded.store=WordHashWordFields.environment width start cap initialized live := (WordHashInteriorStore.context_run _ _).trans hc
        have hmissing:=WordHashPhysicalLoops.test_equal base capacity loaded actual hl WordHashWordUnlinkBlocks.isMissing ⟨True.intro,True.intro⟩
        have hmatch:=WordHashPhysicalLoops.test_equal base capacity loaded actual hl WordHashWordUnlinkBlocks.isMatch ⟨True.intro,True.intro⟩
        change (if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing actual.store then 1 else
          if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch actual.store then 1 else
          1+WordHashUnlinkMachine.visits base (WordHashPhysicalLoops.continueLoaded base actual))=
          (if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store then 1 else
          if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.store then 1 else
          1+logicalVisits (WordHashInteriorUnlinkCost.continueLoaded loaded))
        rw [hmissing,hmatch]
        by_cases hm : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store=true
        · simp only [hm,ite_true]
        · simp only [hm,Bool.false_eq_true,ite_false]
          by_cases he : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.store=true
          · simp only [he,ite_true]
          · simp only [he,Bool.false_eq_true,ite_false]
            have hloadfuel : fuel loaded.store=fuel logical.store := WordHashInteriorKernels.word_argument _ _ .initialized
            have hstep:=WordHashPhysicalLoops.continue_refines base capacity start cap initialized live loaded actual hl hw hctx hb hf hword (by change logical.words.length+4≤capacity;omega)
            have hd : (fuel (WordHashInteriorUnlinkCost.continueLoaded loaded).store).val<(fuel logical.store).val := by
              rw [WordHashPhysicalLoops.logical_continue_fuel,hloadfuel,word_value width _ (by have h:=(fuel logical.store).isLt;omega)];omega
            have hspace : (WordHashInteriorUnlinkCost.continueLoaded loaded).words.length+
                4*(fuel (WordHashInteriorUnlinkCost.continueLoaded loaded).store).val≤capacity := by
              rw [WordHashPhysicalLoops.logical_continue_words,WordHashPhysicalLoops.logical_continue_fuel,hloadfuel,
                word_value width _ (by have h:=(fuel logical.store).isLt;omega)]
              change logical.words.length+4+4*((fuel logical.store).val-1)≤capacity
              omega
            have hctxnext:=(WordHashPhysicalLoops.logical_continue_context loaded).trans hctx
            have hi:=ih _ hd _ _ hstep hctxnext hspace rfl
            exact congrArg (fun n=>1+n) hi

def unlinkFactor : Nat := 5*WordHashPhysicalLoopCost.unit+16

theorem unlink_reference_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4*(fuel logical.store).val≤capacity) :
    (WordHashPhysicalLoopCost.unlinkProfile base physical).2≤unlinkFactor*(WordHashInteriorUnlinkCost.profile logical).2+8 := by
  have hv:=physical_visits_equal base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  have hp:=WordHashPhysicalLoopCost.unlink_work base physical (by omega)
  rw [hv] at hp
  have hm:=Nat.mul_le_mul_left unlinkFactor (logical_visits_work logical)
  change (WordHashPhysicalLoopCost.unlinkProfile base physical).2≤unlinkFactor*logicalVisits logical+8 at hp
  omega

theorem unlink_correct_cost {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4*(fuel logical.store).val≤capacity) :
    Rep base capacity (WordHashInteriorUnlinkCost.profile logical).1 (WordHashPhysicalLoopCost.unlinkProfile base physical).1 ∧
      (WordHashPhysicalLoopCost.unlinkProfile base physical).2≤unlinkFactor*(WordHashInteriorUnlinkCost.profile logical).2+8 := by
  constructor
  · rw [←WordHashInteriorUnlinkCost.profile_erasure,WordHashPhysicalLoopCost.unlink_erasure]
    exact WordHashPhysicalLoops.unlink_refines base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  · exact unlink_reference_charge base capacity start cap initialized live logical physical h hw hc hb hf hword hs

theorem unlink_word_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4*(fuel logical.store).val≤capacity) :
    (WordHashPhysicalLoopCost.unlinkProfile base physical).2≤(unlinkFactor*128)*
      (WordHashWordUnlink.execute (context logical.store) (fuel logical.store) (WordHashInteriorStore.machine logical.store)).work+8 := by
  have hp:=unlink_reference_charge base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  have hm:=Nat.mul_le_mul_left unlinkFactor (WordHashInteriorUnlinkCost.work_comparison logical)
  rw [←Nat.mul_assoc] at hm
  omega

theorem unlink_expression_budget : WordHashWordProgram.expressionWork (.add (.metadata .live) (.literal 1))≤100 := by decide

def prepareProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let first:=WordHashPhysicalLoopCost.kernelProfile base .unlinkSetup state
  let ready:=WordHashPhysicalCaller.compute (.argument .initialized) (.add (.metadata .live) (.literal 1)) first.1
  (ready,first.2+WordHashWordProgram.expressionWork (.add (.metadata .live) (.literal 1))+1+4)

theorem prepare_erasure {width : Nat} (base : Nat) (state : State width) :
    (prepareProfile base state).1=WordHashPhysicalKernels.prepareUnlink base state := by
  simp only [prepareProfile,WordHashPhysicalLoopCost.kernel_erasure,WordHashPhysicalKernels.prepareUnlink,
    WordHashUnlinkMachine.kernel,WordHashPhysicalLoops.kernelRaw]

theorem prepare_work {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (prepareProfile base state).2≤WordHashPhysicalLoopCost.unit := by
  have hk:=WordHashPhysicalLoopCost.kernel_work base .unlinkSetup state hw
  have he:=unlink_expression_budget
  change (WordHashPhysicalLoopCost.kernelProfile base .unlinkSetup state).2+
    WordHashWordProgram.expressionWork (.add (.metadata .live) (.literal 1))+1+4≤_
  generalize (WordHashPhysicalLoopCost.kernelProfile base .unlinkSetup state).2=c at hk ⊢
  unfold WordHashPhysicalLoopCost.unit;omega

attribute [local irreducible] prepareProfile

def chainProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let pushed:=WordHashStackPhase.runProfile base WordHashInteriorKernelCost.rootPushCode state
  let ready:=prepareProfile base pushed.1
  let tail:=WordHashPhysicalLoopCost.unlinkProfile base ready.1
  let popped:=WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode tail.1
  let headed:=WordHashStackPhase.runProfile base WordHashInteriorKernelCost.headCode popped.1
  let last:=WordHashPhysicalLoopCost.kernelProfile base .headWrite headed.1
  (last.1,pushed.2+ready.2+tail.2+popped.2+headed.2+last.2+12)

theorem chain_erasure {width : Nat} (base : Nat) (state : State width) :
    (chainProfile base state).1=WordHashPhysicalKernels.unlinkChain base state := by
  simp only [chainProfile,WordHashPhysicalLoopCost.kernel_erasure,WordHashPhysicalStack.run_phase_erasure,
    WordHashPhysicalLoopCost.unlink_erasure,prepare_erasure,WordHashPhysicalKernels.unlinkChain,
    WordHashUnlinkMachine.kernel,WordHashPhysicalLoops.kernelRaw]

def ready {width : Nat} (state : StackState width) : StackState width :=
  WordHashInteriorKernelCost.prepared (WordHashInteriorUnlinkCost.run WordHashInteriorKernelCost.rootPushCode state)

theorem chain_tail_bound {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.profile (ready state)).2+1≤(WordHashInteriorKernelCost.chainProfile state).2 := by
  unfold ready WordHashInteriorKernelCost.chainProfile
  simp only [←WordHashInteriorUnlinkCost.run_erasure]
  omega

def chainFactor : Nat := unlinkFactor+5*WordHashPhysicalLoopCost.unit+20

theorem list_allowance : 512*100≤WordHashPhysicalLoopCost.unit := by
  unfold WordHashPhysicalLoopCost.unit;omega

theorem chain_reference_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4+4*(word width (live.val+1)).val≤capacity) :
    (chainProfile base physical).2≤chainFactor*(WordHashInteriorKernelCost.chainProfile logical).2 := by
  have hw' : 6<2^width := by omega
  let pushed:=WordHashStackPhase.runProfile base WordHashInteriorKernelCost.rootPushCode physical
  let entered:=prepareProfile base pushed.1
  let tail:=WordHashPhysicalLoopCost.unlinkProfile base entered.1
  let popped:=WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode tail.1
  let headed:=WordHashStackPhase.runProfile base WordHashInteriorKernelCost.headCode popped.1
  let last:=WordHashPhysicalLoopCost.kernelProfile base .headWrite headed.1
  let lpushed:=WordHashInteriorUnlinkCost.run WordHashInteriorKernelCost.rootPushCode logical
  have hp : Rep base capacity lpushed pushed.1 := by
    dsimp only [pushed]
    rw [WordHashPhysicalStack.run_phase_erasure]
    exact WordHashPhysicalStack.run_refines base capacity WordHashInteriorKernelCost.rootPushCode logical physical h (by repeat' constructor) hw
      (by change logical.words.length+4≤capacity;omega)
  have hctxp : context lpushed.store=WordHashWordFields.environment width start cap initialized live := hc
  have hr : Rep base capacity (ready logical) entered.1 := by
    dsimp only [entered]
    rw [prepare_erasure]
    exact WordHashPhysicalKernels.prepare_unlink_refines base capacity start cap initialized live lpushed pushed.1 hp hw hctxp hb hf hword
  have hctxr : context (ready logical).store=WordHashWordFields.environment width start cap initialized live :=
    (WordHashInteriorKernels.unlink_prepared_context lpushed.store).trans hctxp
  have hspace : (ready logical).words.length+4*(fuel (ready logical).store).val≤capacity := by
    unfold ready
    rw [WordHashInteriorKernelCost.prepared_words,WordHashPhysicalKernels.prepared_fuel start cap initialized live lpushed hctxp hword]
    change logical.words.length+4+4*(word width (live.val+1)).val≤capacity
    exact hs
  have hu:=unlink_reference_charge base capacity start cap initialized live (ready logical) entered.1 hr hw hctxr hb hf hword hspace
  have hpw : pushed.2≤WordHashPhysicalLoopCost.unit := by
    have ht:=WordHashStackPhase.run_work_bound base WordHashInteriorKernelCost.rootPushCode physical hw'
    change pushed.2≤512*17 at ht
    exact Nat.le_trans ht (Nat.le_trans (by decide : 512*17≤512*100) list_allowance)
  have hrw : entered.2≤WordHashPhysicalLoopCost.unit := prepare_work base pushed.1 hw'
  have hpop : popped.2≤WordHashPhysicalLoopCost.unit := by
    have ht:=WordHashStackPhase.run_work_bound base WordHashInteriorUnlinkCost.popCode tail.1 hw'
    change popped.2≤512*25 at ht
    exact Nat.le_trans ht (Nat.le_trans (by decide : 512*25≤512*100) list_allowance)
  have hhead : headed.2≤WordHashPhysicalLoopCost.unit := by
    have ht:=WordHashStackPhase.run_work_bound base WordHashInteriorKernelCost.headCode popped.1 hw'
    change headed.2≤512*10 at ht
    exact Nat.le_trans ht (Nat.le_trans (by decide : 512*10≤512*100) list_allowance)
  have hlast : last.2≤WordHashPhysicalLoopCost.unit :=
    Nat.le_trans (WordHashPhysicalLoopCost.kernel_work base .headWrite headed.1 hw') WordHashPhysicalLoopCost.kernel_allowance
  have htotal:=Nat.mul_le_mul_left chainFactor (chain_tail_bound logical)
  have hcoef : unlinkFactor≤chainFactor := by unfold chainFactor;omega
  have hmul:=Nat.mul_le_mul_right (WordHashInteriorUnlinkCost.profile (ready logical)).2 hcoef
  simp only [Nat.mul_add,Nat.mul_one] at htotal
  change tail.2≤unlinkFactor*(WordHashInteriorUnlinkCost.profile (ready logical)).2+8 at hu
  change pushed.2+entered.2+tail.2+popped.2+headed.2+last.2+12≤_
  have he : chainFactor=unlinkFactor+5*WordHashPhysicalLoopCost.unit+20 := rfl
  omega

theorem chain_correct_cost {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4+4*(word width (live.val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorKernelCost.chainProfile logical).1 (chainProfile base physical).1 ∧
      (chainProfile base physical).2≤chainFactor*(WordHashInteriorKernelCost.chainProfile logical).2 := by
  constructor
  · rw [←WordHashInteriorKernelCost.chain_profile_erasure,chain_erasure]
    exact WordHashPhysicalKernels.chain_refines base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  · exact chain_reference_charge base capacity start cap initialized live logical physical h hw hc hb hf hword hs

theorem chain_word_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4+4*(word width (live.val+1)).val≤capacity) :
    (chainProfile base physical).2≤(chainFactor*256)*
      (WordHashWordUnlinkBound.executeChain (context logical.store) (WordHashInteriorStore.machine logical.store)).work := by
  have hp:=chain_reference_charge base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  have hm:=Nat.mul_le_mul_left chainFactor (WordHashInteriorKernelCost.chain_work_comparison logical)
  rw [←Nat.mul_assoc] at hm
  exact Nat.le_trans hp hm

theorem chain_collision_charge {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4+4*(word width (live.val+1)).val≤capacity)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project logical.store.heap start cap initialized live))
    (hhash : (WordHashInteriorStore.machine logical.store).packet.query=
      word width (hash (WordHashInteriorStore.machine logical.store).packet.value).val) :
    (chainProfile base physical).2≤(chainFactor*256*16384)*
      (1+WordHashWordCollisionWork.collisions hash records (WordHashInteriorStore.machine logical.store).packet.value) := by
  have hp:=chain_word_charge base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  rw [hc] at hp
  have hu:=(WordHashWordUnlinkBound.chain_refinement start cap initialized live
    (WordHashInteriorStore.machine logical.store) hash records hr hhash hf).2.1
  have hbkt:=WordHashWordCollisionWork.bucket_bound hash records (WordHashInteriorStore.machine logical.store).packet.value hr.nodup
  have hbody : (WordHashWordUnlinkBound.executeChain (WordHashWordFields.environment width start cap initialized live)
      (WordHashInteriorStore.machine logical.store)).work≤16384*
      (1+WordHashWordCollisionWork.collisions hash records (WordHashInteriorStore.machine logical.store).packet.value) := by omega
  have hm:=Nat.mul_le_mul_left (chainFactor*256) hbody
  rw [←Nat.mul_assoc] at hm
  exact Nat.le_trans hp hm

end DynamicLexBFS.WordHashPhysicalUnlinkCost
