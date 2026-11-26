module
public import WordHashPhysicalLoops

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalLoopTrace
open WordHashLookupPacket
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState Instruction)
open WordHashInteriorLookup (fuel)
open WordHashInteriorStore (context)
open WordHashPhysicalLoops (kernelRaw continueLoaded resume unlink)

-- Observer of actual finite-word SP values. It is not an extra runtime stack,
-- nor a bound on continuation/control-frame memory or the entire RAM state.
def codePeak {width : Nat} (base : Nat) : List Instruction → State width → Nat
  | [],state => state.sp.val
  | head::rest,state => max state.sp.val (codePeak base rest (WordHashPhysicalStack.execute base head state))

theorem instruction_sp_bound {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) :
    (WordHashPhysicalStack.execute base instruction state).sp.val≤state.sp.val+WordHashInteriorStackPeak.pushes instruction := by
  cases instruction with
  | push source => rw [WordHashPhysicalStack.execute_eq_direct];exact Nat.mod_le _ _
  | pop destination =>
    by_cases hz : state.sp.val=base
    · simpa only [WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute,WordHashInteriorStackPeak.pushes,hz,ite_true,Nat.add_zero] using Nat.le_refl state.sp.val
    · simp only [WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute,WordHashInteriorStackPeak.pushes,hz,ite_false]
      change (word width (state.sp.val-1)).val≤state.sp.val
      rw [word_value width _ (by have h:=state.sp.isLt;omega)]
      omega
  | rememberCursor | write | wordCode | decrementFuel => rw [WordHashPhysicalStack.execute_eq_direct];exact Nat.le_refl _

theorem code_peak_bound {width : Nat} (base : Nat) (code : List Instruction) (state : State width) :
    codePeak base code state≤state.sp.val+WordHashInteriorStackPeak.pushCount code := by
  induction code generalizing state with
  | nil => exact Nat.le_refl _
  | cons head rest ih =>
    have ht:=ih (WordHashPhysicalStack.execute base head state)
    have hi:=instruction_sp_bound base head state
    simp only [codePeak,WordHashInteriorStackPeak.pushCount]
    apply Nat.max_le.mpr
    constructor <;> omega

theorem code_final_le_peak {width : Nat} (base : Nat) (code : List Instruction) (state : State width) :
    (WordHashPhysicalStack.run base code state).sp.val≤codePeak base code state := by
  induction code generalizing state with
  | nil => exact Nat.le_refl _
  | cons head rest ih => exact Nat.le_trans (ih _) (Nat.le_max_right _ _)

def continuePeak {width : Nat} (base : Nat) (state : State width) : Nat :=
  codePeak base WordHashInteriorUnlinkCost.pushCode state

theorem continue_peak_bound {width : Nat} (base : Nat) (state : State width) : continuePeak base state≤state.sp.val+4 :=
  code_peak_bound base WordHashInteriorUnlinkCost.pushCode state

theorem continue_final_le_peak {width : Nat} (base : Nat) (state : State width) :
    (continueLoaded base state).sp.val≤continuePeak base state := by
  simpa only [continuePeak,continueLoaded,kernelRaw,WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute] using code_final_le_peak base WordHashInteriorUnlinkCost.pushCode state

def resumePeak {width : Nat} (base : Nat) (tail : State width) : Nat :=
  let popped:=WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.popCode tail
  let later:=if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then
    codePeak base WordHashInteriorUnlinkCost.backCode popped
  else max (codePeak base WordHashInteriorUnlinkCost.restoreCode popped)
    (kernelRaw base .unlinkWrite (WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.restoreCode popped)).sp.val
  max (codePeak base WordHashInteriorUnlinkCost.popCode tail) later

theorem resume_peak_bound {width : Nat} (base : Nat) (tail : State width) : resumePeak base tail≤tail.sp.val := by
  let popped:=WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.popCode tail
  have hp:=code_peak_bound base WordHashInteriorUnlinkCost.popCode tail
  have hf:=code_final_le_peak base WordHashInteriorUnlinkCost.popCode tail
  have hb:=code_peak_bound base WordHashInteriorUnlinkCost.backCode popped
  have hr:=code_peak_bound base WordHashInteriorUnlinkCost.restoreCode popped
  have he:=code_final_le_peak base WordHashInteriorUnlinkCost.restoreCode popped
  change popped.sp.val≤codePeak base WordHashInteriorUnlinkCost.popCode tail at hf
  change codePeak base WordHashInteriorUnlinkCost.popCode tail≤tail.sp.val+0 at hp
  change codePeak base WordHashInteriorUnlinkCost.backCode popped≤popped.sp.val+0 at hb
  change codePeak base WordHashInteriorUnlinkCost.restoreCode popped≤popped.sp.val+0 at hr
  unfold resumePeak
  change max (codePeak base WordHashInteriorUnlinkCost.popCode tail) (if _ then _ else _)≤_
  apply Nat.max_le.mpr
  refine ⟨by omega,?_⟩
  split
  · exact Nat.le_trans hb (by change popped.sp.val+0≤tail.sp.val;omega)
  · apply Nat.max_le.mpr
    constructor
    · exact Nat.le_trans hr (by change popped.sp.val+0≤tail.sp.val;omega)
    · simp only [kernelRaw,WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute]
      change (WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.restoreCode popped).sp.val≤_
      exact Nat.le_trans he (by omega)

theorem resume_final_le_peak {width : Nat} (base : Nat) (tail : State width) : (resume base tail).sp.val≤resumePeak base tail := by
  let popped:=WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.popCode tail
  have hb:=code_final_le_peak base WordHashInteriorUnlinkCost.backCode popped
  unfold resume resumePeak
  try dsimp only
  split
  · exact Nat.le_trans hb (Nat.le_max_right _ _)
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

def trace {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  if _hz : (fuel state.store).val=0 then (state,state.sp.val) else
    if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state.store then (state,state.sp.val) else
      let loaded:=kernelRaw base .recordLoad state
      if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store then (loaded,state.sp.val) else
        if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.store then (kernelRaw base .unlinkClear loaded,state.sp.val) else
          let tail:=trace base (continueLoaded base loaded)
          (resume base tail.1,max state.sp.val (max (continuePeak base loaded) (max tail.2 (resumePeak base tail.1))))
termination_by (fuel state.store).val
decreasing_by
  rw [WordHashPhysicalLoops.continue_fuel,WordHashPhysicalLoops.kernel_fuel,word_value width _ (by have h:=(fuel state.store).isLt;omega)]
  omega

theorem trace_erasure {width : Nat} (base : Nat) (state : State width) : (trace base state).1=unlink base state := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state.store).val=0
    · rw [trace,WordHashPhysicalLoops.unlink_eq]
      simp only [hz,dite_true]
    · have hd : (fuel (continueLoaded base (kernelRaw base .recordLoad state)).store).val<(fuel state.store).val := by
        rw [WordHashPhysicalLoops.continue_fuel,WordHashPhysicalLoops.kernel_fuel,word_value width _ (by have h:=(fuel state.store).isLt;omega)];omega
      have hi:=ih _ hd (continueLoaded base (kernelRaw base .recordLoad state)) rfl
      rw [trace,WordHashPhysicalLoops.unlink_eq]
      simp only [hz,dite_false]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exact congrArg (resume base) hi

theorem trace_stack_bound {width : Nat} (base : Nat) (state : State width) :
    (trace base state).1.sp.val≤(trace base state).2 ∧
      (trace base state).2≤state.sp.val+4*(fuel state.store).val := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state.store).val=0
    · rw [trace]
      simp only [hz,dite_true]
      constructor <;> omega
    · let loaded:=kernelRaw base .recordLoad state
      let next:=continueLoaded base loaded
      have hd : (fuel next.store).val<(fuel state.store).val := by
        dsimp only [next,loaded]
        rw [WordHashPhysicalLoops.continue_fuel,WordHashPhysicalLoops.kernel_fuel,word_value width _ (by have h:=(fuel state.store).isLt;omega)];omega
      have hi:=ih _ hd next rfl
      have hp:=continue_peak_bound base loaded
      have hnsp:=continue_final_le_peak base loaded
      have hr:=resume_peak_bound base (trace base next).1
      have he:=resume_final_le_peak base (trace base next).1
      have hnf : (fuel next.store).val=(fuel state.store).val-1 := by
        dsimp only [next,loaded]
        rw [WordHashPhysicalLoops.continue_fuel,WordHashPhysicalLoops.kernel_fuel,word_value width _ (by have h:=(fuel state.store).isLt;omega)]
      have hloaded : loaded.sp.val=state.sp.val := by
        simp only [loaded,kernelRaw,WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute]
      rw [hnf] at hi
      change next.sp.val≤continuePeak base loaded at hnsp
      rw [trace]
      simp only [hz,dite_false]
      split
      · exact ⟨Nat.le_refl _,by omega⟩
      · split
        · refine ⟨?_,by omega⟩
          simp only [kernelRaw,WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute]
          exact Nat.le_refl _
        · split
          · refine ⟨?_,by omega⟩
            simp only [kernelRaw,WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute]
            exact Nat.le_refl _
          · change (resume base (trace base next).1).sp.val≤max state.sp.val (max (continuePeak base loaded) (max (trace base next).2 (resumePeak base (trace base next).1))) ∧ _
            constructor
            · exact Nat.le_trans he (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            · change max state.sp.val (max (continuePeak base loaded) (max (trace base next).2 (resumePeak base (trace base next).1)))≤state.sp.val+4*(fuel state.store).val
              apply Nat.max_le.mpr
              constructor
              · omega
              · apply Nat.max_le.mpr
                constructor
                · omega
                · exact Nat.max_le.mpr ⟨by omega,by omega⟩

theorem unlink_reserved_sp_bound {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4*(fuel logical.store).val≤capacity) :
    Rep base capacity (WordHashInteriorUnlinkCost.unlinkRaw logical) (trace base physical).1 ∧
      (trace base physical).2≤base+capacity := by
  have hr:=WordHashPhysicalLoops.unlink_refines base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  have hp:=(trace_stack_bound base physical).2
  have hfu : fuel physical.store=fuel logical.store := congrArg (fun regs=>regs (.argument .initialized)) h.registers
  rw [h.height,hfu] at hp
  exact ⟨by rw [trace_erasure];exact hr,by omega⟩
end DynamicLexBFS.WordHashPhysicalLoopTrace
