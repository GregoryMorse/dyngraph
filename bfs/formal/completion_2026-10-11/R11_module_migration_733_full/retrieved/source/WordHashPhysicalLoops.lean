module
public import WordHashUnlinkMachine

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalLoops
open WordHashLookupPacket
open WordHashInteriorUnlinkCost (StackState)
open WordHashPhysicalStack (State Rep)
open WordHashInteriorStore (context)
open WordHashInteriorLookup (fuel)
open WordHashBankFootprint (Kernel)

-- These procedures execute on shared data RAM and finite-word SP/registers.
-- Continuation/control-frame materialization and primitive costs are separate
-- obligations; this file does not claim the complete simultaneous RAM bound.
def kernelRaw {width : Nat} (base : Nat) (kernel : Kernel) (state : State width) : State width :=
  WordHashPhysicalStack.execute base (.wordCode (WordHashBankFootprint.code kernel)) state

theorem kernel_fuel {width : Nat} (base : Nat) (kernel : Kernel) (state : State width) :
    fuel (kernelRaw base kernel state).store=fuel state.store := by
  rw [kernelRaw,WordHashPhysicalStack.execute_eq_direct]
  apply WordHashInteriorStore.other_registers (WordHashBankFootprint.code kernel) state.store (.argument .initialized)
  intro reg he;cases he

theorem test_equal {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (guard : WordHashWordProgram.Test) (hg : WordHashBankFootprint.GuardFree guard) :
    WordHashInteriorStore.test guard physical.store=WordHashInteriorStore.test guard logical.store := by
  rw [WordHashInteriorStore.test_refinement,WordHashInteriorStore.test_refinement,
    WordHashWordFootprint.store_context_equal physical.store logical.store h.registers]
  apply WordHashWordFootprint.condition_equal (WordHashPhysicalStack.outside base capacity) _ _ _
    ⟨WordHashWordFootprint.store_packet_equal physical.store logical.store h.registers,h.heap⟩
  rw [WordHashBankFootprint.guard_free_nil _ _ _ hg]
  exact WordHashWordFootprint.within_nil _

def stepRaw {width : Nat} (base : Nat) (state : State width) : State width :=
  WordHashPhysicalStack.execute base .decrementFuel (kernelRaw base .packetStep state)

theorem step_fuel {width : Nat} (base : Nat) (state : State width) :
    fuel (stepRaw base state).store=word width ((fuel state.store).val-1) := by
  rw [stepRaw,WordHashPhysicalStack.execute_eq_direct]
  change word width ((fuel (kernelRaw base .packetStep state).store).val-1)=_
  rw [kernel_fuel]

def lookup {width : Nat} (base : Nat) (state : State width) : State width :=
  if _hz : (fuel state.store).val=0 then state else
    if WordHashInteriorStore.test WordHashWordLookupLoop.active state.store then lookup base (stepRaw base state) else state
termination_by (fuel state.store).val
decreasing_by
  rw [step_fuel,word_value width _ (by have h:=(fuel state.store).isLt;omega)]
  omega

theorem step_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity {logical with store:=WordHashInteriorLookup.step logical.store} (stepRaw base physical) := by
  have hs:=WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .packetStep logical physical h hw hc hb hf hword
  have hd:=WordHashPhysicalStack.instruction_refines base capacity .decrementFuel _ _ hs True.intro hw (by exact hs.fits)
  have he : WordHashInteriorUnlinkCost.execute .decrementFuel
      (WordHashInteriorUnlinkCost.execute (.wordCode (WordHashBankFootprint.code .packetStep)) logical)=
      {logical with store:=WordHashInteriorLookup.step logical.store} := by
    simp only [WordHashInteriorUnlinkCost.execute,WordHashBankFootprint.code]
    rw [show fuel (WordHashInteriorStore.run WordHashWordPacketStep.code logical.store)=fuel logical.store from
      WordHashInteriorKernels.word_argument _ _ .initialized]
    rfl
  rw [he] at hd
  exact hd

theorem lookup_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity {logical with store:=WordHashInteriorLookup.lookup logical.store} (lookup base physical) := by
  generalize hn : (fuel logical.store).val=n
  induction n using Nat.strongRecOn generalizing logical physical with
  | ind n ih =>
    subst n
    have hfu : fuel physical.store=fuel logical.store := congrArg (fun regs=>regs (.argument .initialized)) h.registers
    have ht:=test_equal base capacity logical physical h WordHashWordLookupLoop.active ⟨True.intro,True.intro⟩
    by_cases hz : (fuel logical.store).val=0
    · rw [lookup,WordHashInteriorLookup.lookup]
      simpa only [hfu,hz,dite_true] using h
    · have hd : (fuel (WordHashInteriorLookup.step logical.store)).val<(fuel logical.store).val := by
        rw [WordHashInteriorLookup.step_fuel,word_value width _ (by have h:=(fuel logical.store).isLt;omega)];omega
      have hs:=step_refines base capacity start cap initialized live logical physical h hw hc hb hf hword
      have hctx : context (WordHashInteriorLookup.step logical.store)=WordHashWordFields.environment width start cap initialized live :=
        (WordHashInteriorLookup.step_context logical.store).trans hc
      have hi:=ih _ hd {logical with store:=WordHashInteriorLookup.step logical.store} (stepRaw base physical) hs hctx rfl
      rw [lookup,WordHashInteriorLookup.lookup]
      simp only [hfu,hz,dite_false,ht]
      split
      · exact hi
      · exact h

def continueLoaded {width : Nat} (base : Nat) (state : State width) : State width :=
  WordHashPhysicalStack.execute base .decrementFuel
    (kernelRaw base .unlinkMove (WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.pushCode state))

theorem continue_fuel {width : Nat} (base : Nat) (state : State width) :
    fuel (continueLoaded base state).store=word width ((fuel state.store).val-1) := by
  rw [continueLoaded,WordHashPhysicalStack.execute_eq_direct]
  change word width ((fuel (kernelRaw base .unlinkMove (WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.pushCode state)).store).val-1)=_
  rw [kernel_fuel]
  simp only [WordHashPhysicalStack.run,WordHashInteriorUnlinkCost.pushCode,WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute]
  rfl

theorem logical_continue_fuel {width : Nat} (state : StackState width) :
    fuel (WordHashInteriorUnlinkCost.continueLoaded state).store=word width ((fuel state.store).val-1) := rfl

theorem logical_continue_words {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.continueLoaded state).words.length=state.words.length+4 := by
  rw [WordHashInteriorUnlinkCost.continueLoaded,WordHashInteriorUnlinkCost.move_words,WordHashInteriorUnlinkCost.push_output]
  simp only [List.length_cons]

theorem logical_continue_context {width : Nat} (state : StackState width) :
    context (WordHashInteriorUnlinkCost.continueLoaded state).store=context state.store := rfl

theorem continue_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) (hs : logical.words.length+4≤capacity) :
    Rep base capacity (WordHashInteriorUnlinkCost.continueLoaded logical) (continueLoaded base physical) := by
  have hp:=WordHashPhysicalStack.run_refines base capacity WordHashInteriorUnlinkCost.pushCode logical physical h
    (by repeat' constructor) hw (by simpa only [WordHashInteriorStackPeak.pushCount,WordHashInteriorUnlinkCost.pushCode,WordHashInteriorStackPeak.pushes] using hs)
  have hctx : context (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.pushCode logical).store=
      WordHashWordFields.environment width start cap initialized live := hc
  have hm:=WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .unlinkMove _ _ hp hw hctx hb hf hword
  exact WordHashPhysicalStack.instruction_refines base capacity .decrementFuel _ _ hm True.intro hw (by exact hm.fits)

def resume {width : Nat} (base : Nat) (tail : State width) : State width :=
  let popped:=WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.popCode tail
  if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then
    WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.backCode popped
  else kernelRaw base .unlinkWrite (WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.restoreCode popped)

theorem logical_pop_store {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.popCode state).store=state.store := by
  have hp (field : WordHashInteriorUnlinkCost.SavedField) (input : StackState width) :
      (WordHashInteriorUnlinkCost.execute (.pop field) input).store=input.store := by
    cases he : input.words <;> simp only [WordHashInteriorUnlinkCost.execute,he]
  simp only [WordHashInteriorUnlinkCost.popCode,WordHashInteriorUnlinkCost.run,hp]

theorem logical_back_context {width : Nat} (state : StackState width) :
    context (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.backCode state).store=context state.store := rfl

theorem logical_restore_context {width : Nat} (state : StackState width) :
    context (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.restoreCode state).store=context state.store := rfl

theorem logical_resume_context {width : Nat} (state : StackState width) :
    context (WordHashInteriorStackPeak.resumeRaw state).store=context state.store := by
  unfold WordHashInteriorStackPeak.resumeRaw
  dsimp only
  split
  · rw [logical_back_context,logical_pop_store]
  · change context (WordHashInteriorStore.run WordHashWordUnlinkBlocks.writeCode _)=_
    rw [WordHashInteriorStore.context_run,logical_restore_context,logical_pop_store]

theorem resume_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width) :
    Rep base capacity (WordHashInteriorStackPeak.resumeRaw logical) (resume base physical) := by
  let popped:=WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.popCode logical
  let actual:=WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.popCode physical
  have hp : Rep base capacity popped actual := WordHashPhysicalStack.run_refines base capacity WordHashInteriorUnlinkCost.popCode logical physical h
    (by repeat' constructor) hw (by exact h.fits)
  have hbck:=WordHashPhysicalStack.run_refines base capacity WordHashInteriorUnlinkCost.backCode popped actual hp
    (by repeat' constructor) hw (by exact hp.fits)
  have hr:=WordHashPhysicalStack.run_refines base capacity WordHashInteriorUnlinkCost.restoreCode popped actual hp
    (by repeat' constructor) hw (by exact hp.fits)
  have hctx : context (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.restoreCode popped).store=
      WordHashWordFields.environment width start cap initialized live := by
    rw [logical_restore_context]
    change context (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.popCode logical).store=_
    rw [logical_pop_store]
    exact hc
  have hwrt:=WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .unlinkWrite _ _ hr hw hctx hb hf hword
  unfold WordHashInteriorStackPeak.resumeRaw resume
  change Rep base capacity (if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then _ else _)
    (if (actual.store.registers (.packet false .cursor)).val=actual.saved.next.val then _ else _)
  rw [hp.registers,hp.saved]
  split
  · exact hbck
  · exact hwrt

def unlink {width : Nat} (base : Nat) (state : State width) : State width :=
  WordHashUnlinkMachine.run base state

theorem unlink_eq {width : Nat} (base : Nat) (state : State width) :
    unlink base state=
  if _hz : (fuel state.store).val=0 then state else
    if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state.store then state else
      let loaded:=kernelRaw base .recordLoad state
      if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store then loaded else
        if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.store then kernelRaw base .unlinkClear loaded else
          resume base (unlink base (continueLoaded base loaded)) := by
  simp only [unlink,WordHashUnlinkMachine.run_eq_reference]
  have hk : ∀ (b : Nat) (k : Kernel) (s : State width),WordHashUnlinkMachine.kernel b k s=kernelRaw b k s := fun _ _ _=>rfl
  have hc : ∀ (b : Nat) (s : State width),WordHashUnlinkMachine.continueLoaded b s=continueLoaded b s := fun _ _=>rfl
  have hr : ∀ (b : Nat) (s : State width),WordHashUnlinkMachine.resume b s=resume b s := fun _ _=>rfl
  by_cases hz : (fuel state.store).val=0
  · have ha : WordHashUnlinkMachine.advance base state=.halt state := by simp [WordHashUnlinkMachine.advance,hz]
    conv => lhs;rw [WordHashUnlinkMachine.reference,ha]
    simp [hz]
  · by_cases hn : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state.store=true
    · have ha : WordHashUnlinkMachine.advance base state=.halt state := by simp [WordHashUnlinkMachine.advance,hz,hn]
      conv => lhs;rw [WordHashUnlinkMachine.reference,ha]
      simp [hz,hn]
    · by_cases hm : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing (kernelRaw base .recordLoad state).store=true
      · have ha : WordHashUnlinkMachine.advance base state=.halt (kernelRaw base .recordLoad state) := by
          simp [WordHashUnlinkMachine.advance,hk,hz,hn,hm]
        conv => lhs;rw [WordHashUnlinkMachine.reference,ha]
        simp [hz,hn,hm]
      · by_cases hh : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch (kernelRaw base .recordLoad state).store=true
        · have ha : WordHashUnlinkMachine.advance base state=.halt (kernelRaw base .unlinkClear (kernelRaw base .recordLoad state)) := by
            simp [WordHashUnlinkMachine.advance,hk,hz,hn,hm,hh]
          conv => lhs;rw [WordHashUnlinkMachine.reference,ha]
          simp [hz,hn,hm,hh]
        · have ha : WordHashUnlinkMachine.advance base state=.more (continueLoaded base (kernelRaw base .recordLoad state)) := by
            simp [WordHashUnlinkMachine.advance,hk,hc,hz,hn,hm,hh]
          conv => lhs;rw [WordHashUnlinkMachine.reference,ha]
          simp [hz,hn,hm,hh,hr]


theorem logical_unlink_context {width : Nat} (state : StackState width) :
    context (WordHashInteriorUnlinkCost.unlinkRaw state).store=context state.store := by
  have hr:=WordHashInteriorUnlinkCost.raw_refinement state [] state.words rfl
  have hc:=WordHashInteriorUnlink.unlink_refinement [] state.store
  have hstore:=congrArg (fun out=>context out.1) hr
  have hctx:=congrArg (fun out=>out.2.1) hc
  exact hstore.trans hctx

theorem unlink_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4*(fuel logical.store).val≤capacity) :
    Rep base capacity (WordHashInteriorUnlinkCost.unlinkRaw logical) (unlink base physical) := by
  generalize hn : (fuel logical.store).val=n
  induction n using Nat.strongRecOn generalizing logical physical with
  | ind n ih =>
    subst n
    have hfu : fuel physical.store=fuel logical.store := congrArg (fun regs=>regs (.argument .initialized)) h.registers
    have ht:=test_equal base capacity logical physical h WordHashWordUnlinkBlocks.isNull ⟨True.intro,True.intro⟩
    by_cases hz : (fuel logical.store).val=0
    · rw [unlink_eq,WordHashInteriorUnlinkCost.unlinkRaw]
      simpa only [hfu,hz,dite_true] using h
    · rw [unlink_eq,WordHashInteriorUnlinkCost.unlinkRaw]
      simp only [hfu,hz,dite_false,ht]
      by_cases hnull : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull logical.store=true
      · simpa only [hnull,ite_true] using h
      · simp only [hnull,Bool.false_eq_true,ite_false]
        let loaded : StackState width:={logical with store:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode logical.store}
        let actual:=kernelRaw base .recordLoad physical
        have hl : Rep base capacity loaded actual := WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .recordLoad logical physical h hw hc hb hf hword
        have hctx : context loaded.store=WordHashWordFields.environment width start cap initialized live := (WordHashInteriorStore.context_run _ _).trans hc
        have hmissing:=test_equal base capacity loaded actual hl WordHashWordUnlinkBlocks.isMissing ⟨True.intro,True.intro⟩
        have hmatch:=test_equal base capacity loaded actual hl WordHashWordUnlinkBlocks.isMatch ⟨True.intro,True.intro⟩
        change Rep base capacity (if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store then _ else _)
          (if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing actual.store then _ else _)
        rw [hmissing,hmatch]
        by_cases hm : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store=true
        · dsimp only [loaded] at hm
          simpa only [loaded,actual,hm,ite_true] using hl
        · dsimp only [loaded] at hm
          simp only [loaded,hm,Bool.false_eq_true,ite_false]
          by_cases he : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.store=true
          · dsimp only [loaded] at he
            simpa only [loaded,actual,he,ite_true,kernelRaw,WordHashBankFootprint.code] using WordHashBankFootprint.kernel_physical_refines base capacity start cap initialized live .unlinkClear loaded actual hl hw hctx hb hf hword
          · dsimp only [loaded] at he
            simp only [loaded,he,Bool.false_eq_true,ite_false]
            have hloadfuel : fuel loaded.store=fuel logical.store := WordHashInteriorKernels.word_argument _ _ .initialized
            have hstep:=continue_refines base capacity start cap initialized live loaded actual hl hw hctx hb hf hword (by change logical.words.length+4≤capacity;omega)
            have hd : (fuel (WordHashInteriorUnlinkCost.continueLoaded loaded).store).val<(fuel logical.store).val := by
              rw [logical_continue_fuel,hloadfuel,word_value width _ (by have h:=(fuel logical.store).isLt;omega)];omega
            have hspace : (WordHashInteriorUnlinkCost.continueLoaded loaded).words.length+
                4*(fuel (WordHashInteriorUnlinkCost.continueLoaded loaded).store).val≤capacity := by
              rw [logical_continue_words,logical_continue_fuel,hloadfuel,word_value width _ (by have h:=(fuel logical.store).isLt;omega)]
              change logical.words.length+4+4*((fuel logical.store).val-1)≤capacity
              omega
            have hctxnext:= (logical_continue_context loaded).trans hctx
            have hi:=ih _ hd _ _ hstep hctxnext hspace rfl
            have hctxtail:=(logical_unlink_context (WordHashInteriorUnlinkCost.continueLoaded loaded)).trans hctxnext
            exact resume_refines base capacity start cap initialized live _ _ hi hw hctxtail hb hf hword

theorem unlink_returns_sp {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4*(fuel logical.store).val≤capacity) :
    (unlink base physical).sp=physical.sp := by
  have hr:=unlink_refines base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  have hh:=(WordHashInteriorStackPeak.trace_stack_bound logical).1
  rw [WordHashInteriorStackPeak.trace_erasure] at hh
  apply Fin.ext
  rw [hr.height,h.height,hh]
end DynamicLexBFS.WordHashPhysicalLoops
