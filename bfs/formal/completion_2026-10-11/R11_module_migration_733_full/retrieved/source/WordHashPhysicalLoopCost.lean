module
public import WordHashPhysicalHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalLoopCost
open WordHashLookupPacket
open WordHashPhysicalStack (State)
open WordHashInteriorLookup (fuel)
open WordHashBankFootprint (Kernel)

-- A finite source inventory, independent of width, graph and execution.
def programBudget : List Kernel → Nat
  | [] => 1
  | head::rest => WordHashWordProgram.bound (WordHashBankFootprint.code head)+programBudget rest

theorem member_budget (entries : List Kernel) (entry : Kernel) (h : entry∈entries) :
    WordHashWordProgram.bound (WordHashBankFootprint.code entry)≤programBudget entries := by
  induction entries with
  | nil => cases h
  | cons head rest ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst entry;unfold programBudget;omega
    · have hr:=ih ht;unfold programBudget;omega

def bankBudget : Nat := programBudget WordHashBankFootprint.inventory

theorem kernel_budget (entry : Kernel) :
    WordHashWordProgram.bound (WordHashBankFootprint.code entry)≤bankBudget :=
  member_budget _ entry (WordHashBankFootprint.inventory_complete entry)

def guards : Nat := WordHashWordProgram.testWork WordHashWordLookupLoop.active+
  WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isNull+
  WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isMissing+
  WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isMatch+100

def unit : Nat := 512*(bankBudget+100)+guards+100

attribute [local irreducible] bankBudget

theorem unit_lower : 100≤unit := by unfold unit;omega

theorem guard_budget :
    20+WordHashWordProgram.testWork WordHashWordLookupLoop.active+
      WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isNull+
      WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isMissing+
      WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isMatch≤unit := by
  unfold unit guards;omega

theorem kernel_allowance : 512*bankBudget+2≤unit := by
  unfold unit;omega

def kernelProfile {width : Nat} (base : Nat) (entry : Kernel) (state : State width) : State width × Nat :=
  let result:=WordHashStackPhase.instructionProfile base (.wordCode (WordHashBankFootprint.code entry)) state
  (result.1,result.2+2)

theorem kernel_erasure {width : Nat} (base : Nat) (entry : Kernel) (state : State width) :
    (kernelProfile base entry state).1=WordHashUnlinkMachine.kernel base entry state := by
  simp only [kernelProfile,WordHashStackPhase.instruction_erasure,WordHashUnlinkMachine.kernel,WordHashPhysicalStack.execute]

theorem kernel_work {width : Nat} (base : Nat) (entry : Kernel) (state : State width) (hw : 6<2^width) :
    (kernelProfile base entry state).2≤512*bankBudget+2 := by
  have h:=WordHashStackPhase.instruction_work_bound base (.wordCode (WordHashBankFootprint.code entry)) state hw
  have hb:=Nat.mul_le_mul_left 512 (kernel_budget entry)
  change (WordHashStackPhase.instructionProfile base (.wordCode (WordHashBankFootprint.code entry)) state).2+2≤_
  simp only [WordHashInteriorUnlinkCost.instructionBound] at h
  omega

attribute [local irreducible] kernelProfile

def stepProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let first:=kernelProfile base .packetStep state
  let last:=WordHashStackPhase.instructionProfile base .decrementFuel first.1
  (last.1,first.2+last.2+4)

theorem step_erasure {width : Nat} (base : Nat) (state : State width) :
    (stepProfile base state).1=WordHashPhysicalLoops.stepRaw base state := by
  simp only [stepProfile,WordHashStackPhase.instruction_erasure,kernel_erasure,
    WordHashPhysicalLoops.stepRaw,WordHashPhysicalLoops.kernelRaw,WordHashUnlinkMachine.kernel,WordHashPhysicalStack.execute]

theorem step_work {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (stepProfile base state).2≤unit := by
  have hk:=kernel_work base .packetStep state hw
  have hd:=WordHashStackPhase.instruction_work_bound base .decrementFuel (kernelProfile base .packetStep state).1 hw
  simp only [WordHashInteriorUnlinkCost.instructionBound] at hd
  change (kernelProfile base .packetStep state).2+
    (WordHashStackPhase.instructionProfile base .decrementFuel (kernelProfile base .packetStep state).1).2+4≤_
  unfold unit;omega

def continueProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let pushed:=WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.pushCode state
  let moved:=kernelProfile base .unlinkMove pushed.1
  let last:=WordHashStackPhase.instructionProfile base .decrementFuel moved.1
  (last.1,pushed.2+moved.2+last.2+6)

theorem continue_erasure {width : Nat} (base : Nat) (state : State width) :
    (continueProfile base state).1=WordHashUnlinkMachine.continueLoaded base state := by
  simp only [continueProfile,WordHashStackPhase.instruction_erasure,kernel_erasure,
    WordHashPhysicalStack.run_phase_erasure,WordHashUnlinkMachine.continueLoaded,WordHashPhysicalStack.execute]

theorem continue_work {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (continueProfile base state).2≤unit := by
  have hp:=WordHashStackPhase.run_work_bound base WordHashInteriorUnlinkCost.pushCode state hw
  have hk:=kernel_work base .unlinkMove (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.pushCode state).1 hw
  have hd:=WordHashStackPhase.instruction_work_bound base .decrementFuel
    (kernelProfile base .unlinkMove (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.pushCode state).1).1 hw
  change (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.pushCode state).2+
    (kernelProfile base .unlinkMove (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.pushCode state).1).2+
    (WordHashStackPhase.instructionProfile base .decrementFuel
      (kernelProfile base .unlinkMove (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.pushCode state).1).1).2+6≤_
  change (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.pushCode state).2≤512*17 at hp
  simp only [WordHashInteriorUnlinkCost.instructionBound] at hd
  unfold unit;omega

def resumeProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let popped:=WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode state
  if (popped.1.store.registers (.packet false .cursor)).val=popped.1.saved.next.val then
    let last:=WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.backCode popped.1
    (last.1,popped.2+last.2+8)
  else
    let restored:=WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.restoreCode popped.1
    let last:=kernelProfile base .unlinkWrite restored.1
    (last.1,popped.2+restored.2+last.2+10)

theorem resume_erasure {width : Nat} (base : Nat) (state : State width) :
    (resumeProfile base state).1=WordHashUnlinkMachine.resume base state := by
  simp only [resumeProfile,WordHashPhysicalStack.run_phase_erasure,kernel_erasure,WordHashUnlinkMachine.resume]
  split <;> rfl

theorem resume_work {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (resumeProfile base state).2≤unit := by
  have hp:=WordHashStackPhase.run_work_bound base WordHashInteriorUnlinkCost.popCode state hw
  change (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode state).2≤512*25 at hp
  unfold resumeProfile
  dsimp only
  split
  · have hb:=WordHashStackPhase.run_work_bound base WordHashInteriorUnlinkCost.backCode
      (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode state).1 hw
    change (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.backCode
      (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode state).1).2≤512*4 at hb
    dsimp only
    unfold unit;omega
  · have hr:=WordHashStackPhase.run_work_bound base WordHashInteriorUnlinkCost.restoreCode
      (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode state).1 hw
    change (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.restoreCode
      (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode state).1).2≤512*34 at hr
    have hk:=kernel_work base .unlinkWrite
      (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.restoreCode
        (WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode state).1).1 hw
    dsimp only
    unfold unit;omega

def advanceProfile {width : Nat} (base : Nat) (state : State width) : WordHashUnlinkMachine.Decision width × Nat :=
  if (fuel state.store).val=0 then (.halt state,4) else
    if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state.store then
      (.halt state,4+WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isNull+1)
    else
      let loaded:=kernelProfile base .recordLoad state
      let subtotal:=4+WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isNull+1+loaded.2+
        WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isMissing+1
      if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.1.store then (.halt loaded.1,subtotal)
      else
        let subtotal:=subtotal+WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isMatch+1
        if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.1.store then
          let last:=kernelProfile base .unlinkClear loaded.1
          (.halt last.1,subtotal+last.2+2)
        else
          let last:=continueProfile base loaded.1
          (.more last.1,subtotal+last.2+2)

theorem advance_erasure {width : Nat} (base : Nat) (state : State width) :
    (advanceProfile base state).1=WordHashUnlinkMachine.advance base state := by
  simp only [advanceProfile,kernel_erasure,continue_erasure,WordHashUnlinkMachine.advance]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

theorem advance_work {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (advanceProfile base state).2≤4*unit := by
  have hg:=guard_budget
  have hu:=unit_lower
  have hk:=kernel_work base .recordLoad state hw
  have hk' : (kernelProfile base .recordLoad state).2≤unit := Nat.le_trans hk kernel_allowance
  unfold advanceProfile
  split
  · omega
  · split
    · omega
    · dsimp only
      split
      · omega
      · split
        · have hc:=kernel_work base .unlinkClear (kernelProfile base .recordLoad state).1 hw
          have hc' : (kernelProfile base .unlinkClear (kernelProfile base .recordLoad state).1).2≤unit := Nat.le_trans hc kernel_allowance
          dsimp only;omega
        · have hc:=continue_work base (kernelProfile base .recordLoad state).1 hw
          dsimp only;omega

def descendProfile {width : Nat} (base : Nat) (depth : Word width) (state : State width) : (State width × Word width) × Nat :=
  let first:=advanceProfile base state
  match _h : first.1 with
  | .halt result => ((result,depth),first.2+4)
  | .more next =>
    let tail:=descendProfile base (word width (depth.val+1)) next
    (tail.1,first.2+tail.2+8)
termination_by (fuel state.store).val
decreasing_by
  have he : WordHashUnlinkMachine.advance base state=.more next := (advance_erasure base state).symm.trans _h
  have hd:=WordHashUnlinkMachine.more_fuel base state next he;omega

theorem descend_erasure {width : Nat} (base : Nat) (depth : Word width) (state : State width) :
    (descendProfile base depth state).1=WordHashUnlinkMachine.descend base depth state := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    rw [descendProfile,WordHashUnlinkMachine.descend]
    generalize ha : (advanceProfile base state).1=decision
    have he : WordHashUnlinkMachine.advance base state=decision := (advance_erasure base state).symm.trans ha
    rw [he]
    cases decision with
    | halt result => rfl
    | more next =>
      have hd:=WordHashUnlinkMachine.more_fuel base state next he
      exact ih _ (by omega) (word width (depth.val+1)) next rfl

theorem descend_work {width : Nat} (base : Nat) (depth : Word width) (state : State width) (hw : 6<2^width) :
    (descendProfile base depth state).2≤(4*unit+8)*WordHashUnlinkMachine.visits base state := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    have hc:=advance_work base state hw
    rw [descendProfile,WordHashUnlinkMachine.visits]
    generalize ha : (advanceProfile base state).1=decision
    have he : WordHashUnlinkMachine.advance base state=decision := (advance_erasure base state).symm.trans ha
    rw [he]
    cases decision with
    | halt result => simp only [Nat.mul_one];omega
    | more next =>
      have hd:=WordHashUnlinkMachine.more_fuel base state next he
      have ht:=ih _ (by omega) (word width (depth.val+1)) next rfl
      simp only [Nat.mul_add,Nat.mul_one]
      omega

def unwindProfile {width : Nat} (base : Nat) (depth : Word width) (state : State width) : State width × Nat :=
  if _hz : depth.val=0 then (state,4) else
    let first:=resumeProfile base state
    let tail:=unwindProfile base (word width (depth.val-1)) first.1
    (tail.1,first.2+tail.2+8)
termination_by depth.val
decreasing_by rw [word_value width _ (by have h:=depth.isLt;omega)];omega

theorem unwind_erasure {width : Nat} (base : Nat) (depth : Word width) (state : State width) :
    (unwindProfile base depth state).1=WordHashUnlinkMachine.unwind base depth state := by
  generalize hn : depth.val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    by_cases hz : depth.val=0
    · rw [unwindProfile,WordHashUnlinkMachine.unwind];simp only [hz,dite_true]
    · have hd : (word width (depth.val-1)).val<depth.val := by
        rw [word_value width _ (by have h:=depth.isLt;omega)];omega
      have ht:=ih _ hd (word width (depth.val-1)) (resumeProfile base state).1 rfl
      rw [unwindProfile,WordHashUnlinkMachine.unwind]
      simpa only [hz,dite_false,resume_erasure] using ht

theorem unwind_work {width : Nat} (base : Nat) (depth : Word width) (state : State width) (hw : 6<2^width) :
    (unwindProfile base depth state).2≤(unit+8)*depth.val+4 := by
  generalize hn : depth.val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    by_cases hz : depth.val=0
    · rw [unwindProfile];simp only [hz,dite_true];omega
    · have hp : (word width (depth.val-1)).val+1=depth.val := by
        rw [word_value width _ (by have h:=depth.isLt;omega)];omega
      have ht:=ih _ (by omega) (word width (depth.val-1)) (resumeProfile base state).1 rfl
      have hc:=resume_work base state hw
      have he : (unit+8)*depth.val=(unit+8)*(word width (depth.val-1)).val+(unit+8) := by
        calc
          (unit+8)*depth.val=(unit+8)*((word width (depth.val-1)).val+1) := congrArg (fun n=>(unit+8)*n) hp.symm
          _ = _ := by rw [Nat.mul_add,Nat.mul_one]
      rw [unwindProfile]
      simp only [hz,dite_false]
      omega

def unlinkProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let down:=descendProfile base (word width 0) state
  let up:=unwindProfile base down.1.2 down.1.1
  (up.1,down.2+up.2+4)

theorem unlink_erasure {width : Nat} (base : Nat) (state : State width) :
    (unlinkProfile base state).1=WordHashPhysicalLoops.unlink base state := by
  simp only [unlinkProfile,unwind_erasure,descend_erasure,WordHashPhysicalLoops.unlink,WordHashUnlinkMachine.run]

theorem unlink_work {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (unlinkProfile base state).2≤(5*unit+16)*WordHashUnlinkMachine.visits base state+8 := by
  have hd:=descend_work base (word width 0) state hw
  have hu:=unwind_work base (descendProfile base (word width 0) state).1.2
    (descendProfile base (word width 0) state).1.1 hw
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have hv:=WordHashUnlinkMachine.depth_visits base (word width 0) state (by rw [h0,Nat.zero_add];exact (fuel state.store).isLt)
  have he : (descendProfile base (word width 0) state).1.2.val≤WordHashUnlinkMachine.visits base state := by
    rw [descend_erasure]
    rw [h0] at hv;omega
  have hm:=Nat.mul_le_mul_left (unit+8) he
  have hc : 5*unit+16=(4*unit+8)+(unit+8) := by omega
  rw [hc,Nat.add_mul]
  change (descendProfile base (word width 0) state).2+
    (unwindProfile base (descendProfile base (word width 0) state).1.2
      (descendProfile base (word width 0) state).1.1).2+4≤_
  omega

theorem unlink_fuel_work {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (unlinkProfile base state).2≤(5*unit+16)*((fuel state.store).val+1)+8 := by
  have h:=unlink_work base state hw
  have hm:=Nat.mul_le_mul_left (5*unit+16) (WordHashUnlinkMachine.visits_bound base state)
  omega

def lookupVisits {width : Nat} (base : Nat) (state : State width) : Nat :=
  if _hz : (fuel state.store).val=0 then 0 else
    if WordHashInteriorStore.test WordHashWordLookupLoop.active state.store then
      1+lookupVisits base (WordHashPhysicalLoops.stepRaw base state) else 0
termination_by (fuel state.store).val
decreasing_by rw [WordHashPhysicalLoops.step_fuel,word_value width _ (by have h:=(fuel state.store).isLt;omega)];omega

def lookupProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  if _hz : (fuel state.store).val=0 then (state,4) else
    if WordHashInteriorStore.test WordHashWordLookupLoop.active state.store then
      let first:=stepProfile base state
      let tail:=lookupProfile base first.1
      (tail.1,4+WordHashWordProgram.testWork WordHashWordLookupLoop.active+1+first.2+tail.2+4)
    else (state,4+WordHashWordProgram.testWork WordHashWordLookupLoop.active+1)
termination_by (fuel state.store).val
decreasing_by rw [step_erasure,WordHashPhysicalLoops.step_fuel,word_value width _ (by have h:=(fuel state.store).isLt;omega)];omega

theorem lookup_erasure {width : Nat} (base : Nat) (state : State width) :
    (lookupProfile base state).1=WordHashPhysicalLoops.lookup base state := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state.store).val=0
    · rw [lookupProfile,WordHashPhysicalLoops.lookup];simp only [hz,dite_true]
    · have hd : (fuel (WordHashPhysicalLoops.stepRaw base state).store).val<(fuel state.store).val := by
        rw [WordHashPhysicalLoops.step_fuel,word_value width _ (by have h:=(fuel state.store).isLt;omega)];omega
      have ht:=ih _ hd (WordHashPhysicalLoops.stepRaw base state) rfl
      rw [lookupProfile,WordHashPhysicalLoops.lookup]
      simp only [hz,dite_false,step_erasure]
      split
      · exact ht
      · rfl

theorem lookup_work {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (lookupProfile base state).2≤(2*unit+8)*(lookupVisits base state+1) := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    have hg:=guard_budget
    have hu:=unit_lower
    by_cases hz : (fuel state.store).val=0
    · rw [lookupProfile,lookupVisits];simp only [hz,dite_true,Nat.zero_add,Nat.mul_one];omega
    · have hd : (fuel (WordHashPhysicalLoops.stepRaw base state).store).val<(fuel state.store).val := by
        rw [WordHashPhysicalLoops.step_fuel,word_value width _ (by have h:=(fuel state.store).isLt;omega)];omega
      have ht:=ih _ hd (WordHashPhysicalLoops.stepRaw base state) rfl
      have hc:=step_work base state hw
      rw [lookupProfile,lookupVisits]
      simp only [hz,dite_false,step_erasure]
      split
      · simp only [Nat.mul_add,Nat.mul_one] at ht ⊢
        omega
      · simp only [Nat.zero_add,Nat.mul_one];omega

theorem lookup_visits_bound {width : Nat} (base : Nat) (state : State width) :
    lookupVisits base state≤(fuel state.store).val := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state.store).val=0
    · rw [lookupVisits];simp only [hz,dite_true];omega
    · have hd : (fuel (WordHashPhysicalLoops.stepRaw base state).store).val+1=(fuel state.store).val := by
        rw [WordHashPhysicalLoops.step_fuel,word_value width _ (by have h:=(fuel state.store).isLt;omega)];omega
      have ht:=ih _ (by omega) (WordHashPhysicalLoops.stepRaw base state) rfl
      rw [lookupVisits];simp only [hz,dite_false]
      split <;> omega

theorem step_store {width : Nat} (base : Nat) (state : State width) :
    (WordHashPhysicalLoops.stepRaw base state).store=WordHashInteriorLookup.step state.store := by
  simp only [WordHashPhysicalLoops.stepRaw,WordHashPhysicalLoops.kernelRaw,
    WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute,WordHashInteriorLookup.step,WordHashBankFootprint.code]
  rw [show fuel (WordHashInteriorStore.run WordHashWordPacketStep.code state.store)=fuel state.store from
    WordHashInteriorKernels.word_argument _ _ .initialized]

theorem lookup_reference_work {width : Nat} (base : Nat) (state : State width) :
    lookupVisits base state+1≤(WordHashInteriorLookup.profile state.store).2 := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state.store).val=0
    · rw [lookupVisits,WordHashInteriorLookup.profile];simp only [hz,dite_true];omega
    · have hd : (fuel (WordHashPhysicalLoops.stepRaw base state).store).val<(fuel state.store).val := by
        rw [WordHashPhysicalLoops.step_fuel,word_value width _ (by have h:=(fuel state.store).isLt;omega)];omega
      have ht:=ih _ hd (WordHashPhysicalLoops.stepRaw base state) rfl
      rw [step_store] at ht
      rw [lookupVisits,WordHashInteriorLookup.profile]
      simp only [hz,dite_false]
      split <;> omega

theorem lookup_reference_charge {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (lookupProfile base state).2≤(2*unit+8)*(WordHashInteriorLookup.profile state.store).2 := by
  have h:=lookup_work base state hw
  have hm:=Nat.mul_le_mul_left (2*unit+8) (lookup_reference_work base state)
  omega

theorem query_expression_budget : WordHashWordProgram.expressionWork WordHashWordQueryProgram.budgetCode≤100 := by decide

def prepareQueryProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let first:=kernelProfile base .querySetup state
  let ready:=WordHashPhysicalCaller.compute (.argument .initialized) WordHashWordQueryProgram.budgetCode first.1
  (ready,first.2+WordHashWordProgram.expressionWork WordHashWordQueryProgram.budgetCode+1+4)

theorem prepare_query_erasure {width : Nat} (base : Nat) (state : State width) :
    (prepareQueryProfile base state).1=WordHashPhysicalKernels.prepareQuery base state := by
  simp only [prepareQueryProfile,kernel_erasure,WordHashPhysicalKernels.prepareQuery,
    WordHashUnlinkMachine.kernel,WordHashPhysicalLoops.kernelRaw]

theorem prepare_query_work {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (prepareQueryProfile base state).2≤unit := by
  have hk:=kernel_work base .querySetup state hw
  have he:=query_expression_budget
  change (kernelProfile base .querySetup state).2+
    WordHashWordProgram.expressionWork WordHashWordQueryProgram.budgetCode+1+4≤_
  generalize (kernelProfile base .querySetup state).2=c at hk ⊢
  unfold unit;omega

theorem prepare_query_store {width : Nat} (base : Nat) (state : State width) :
    (WordHashPhysicalKernels.prepareQuery base state).store=WordHashInteriorLookup.prepared state.store := by
  simp only [WordHashPhysicalKernels.prepareQuery,WordHashPhysicalLoops.kernelRaw,
    WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute,
    WordHashPhysicalCaller.compute,WordHashPhysicalCaller.write,WordHashInteriorLookup.prepared]
  rfl

def queryProfile {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let first:=prepareQueryProfile base state
  let last:=lookupProfile base first.1
  (last.1,first.2+last.2+2)

theorem query_erasure {width : Nat} (base : Nat) (state : State width) :
    (queryProfile base state).1=WordHashPhysicalKernels.query base state := by
  simp only [queryProfile,lookup_erasure,prepare_query_erasure,WordHashPhysicalKernels.query]

theorem query_work {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (queryProfile base state).2≤unit+(2*unit+8)*(lookupVisits base (prepareQueryProfile base state).1+1)+2 := by
  have hp:=prepare_query_work base state hw
  have hl:=lookup_work base (prepareQueryProfile base state).1 hw
  change (prepareQueryProfile base state).2+(lookupProfile base (prepareQueryProfile base state).1).2+2≤_
  omega

theorem query_tail_bound {width : Nat} (state : WordHashFlatCaller.Store width) :
    (WordHashInteriorLookup.profile (WordHashInteriorLookup.prepared state)).2+1≤WordHashInteriorLookup.queryCharge state := by
  unfold WordHashInteriorLookup.queryCharge
  generalize (WordHashInteriorStore.charged WordHashWordQueryProgram.setupCode state).2=c
  generalize (WordHashInteriorLookup.profile (WordHashInteriorLookup.prepared state)).2=t
  omega

theorem query_reference_charge {width : Nat} (base : Nat) (state : State width) (hw : 6<2^width) :
    (queryProfile base state).2≤(2*unit+8)*WordHashInteriorLookup.queryCharge state.store := by
  have hp:=prepare_query_work base state hw
  have hl:=lookup_reference_charge base (prepareQueryProfile base state).1 hw
  have hs : (prepareQueryProfile base state).1.store=WordHashInteriorLookup.prepared state.store :=
    (congrArg (fun s : State width=>s.store) (prepare_query_erasure base state)).trans (prepare_query_store base state)
  rw [hs] at hl
  have ht:=Nat.mul_le_mul_left (2*unit+8) (query_tail_bound state.store)
  simp only [Nat.mul_add,Nat.mul_one] at ht
  change (prepareQueryProfile base state).2+(lookupProfile base (prepareQueryProfile base state).1).2+2≤_
  omega

theorem history_unlink_charge {width : Nat} (base capacity : Nat) (limit : Word width)
    (layout : WordHashPhysicalHistory.Layout base capacity limit) (state : State width) :
    (unlinkProfile base state).2≤(5*unit+16)*WordHashUnlinkMachine.visits base state+8 :=
  unlink_work base state (WordHashPhysicalHistory.phase_word_fits base capacity limit layout)

theorem history_lookup_charge {width : Nat} (base capacity : Nat) (limit : Word width)
    (layout : WordHashPhysicalHistory.Layout base capacity limit) (state : State width) :
    (lookupProfile base state).2≤(2*unit+8)*(lookupVisits base state+1) :=
  lookup_work base state (WordHashPhysicalHistory.phase_word_fits base capacity limit layout)

theorem history_lookup_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width)
    (layout : WordHashPhysicalHistory.Layout base capacity limit) (state : State width) :
    (lookupProfile base state).2≤(2*unit+8)*(WordHashInteriorLookup.profile state.store).2 :=
  lookup_reference_charge base state (WordHashPhysicalHistory.phase_word_fits base capacity limit layout)

theorem history_query_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width)
    (layout : WordHashPhysicalHistory.Layout base capacity limit) (state : State width) :
    (queryProfile base state).2≤(2*unit+8)*WordHashInteriorLookup.queryCharge state.store :=
  query_reference_charge base state (WordHashPhysicalHistory.phase_word_fits base capacity limit layout)

end DynamicLexBFS.WordHashPhysicalLoopCost
