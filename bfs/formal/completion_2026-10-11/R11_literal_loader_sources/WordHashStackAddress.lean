import WordHashMachineStackTrace
set_option autoImplicit false
namespace DynamicLexBFS.WordHashStackAddress
open WordHashLookupPacket
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (Instruction StackState)
open WordHashInteriorStackPeak (pushes pushCount)
open WordHashInteriorLookup (fuel)
open WordHashUnlinkMachine (advance descend unwind)

-- Guards refer to the actual SP used by execute. WordCode changes Store only;
-- its bank accesses retain the separate, already explicit footprint obligation.
def InstructionLegal {width : Nat} (base bound : Nat) (instruction : Instruction) (state : State width) : Prop :=
  base≤state.sp.val ∧ state.sp.val≤bound ∧
    match instruction with
    | .push _ => state.sp.val<bound ∧ (WordHashPhysicalStack.execute base instruction state).sp.val=state.sp.val+1
    | .pop _ => if state.sp.val=base then True else
      base≤(WordHashPhysicalStack.execute base instruction state).sp.val ∧
      (WordHashPhysicalStack.execute base instruction state).sp.val<bound ∧
      (WordHashPhysicalStack.execute base instruction state).sp.val+1=state.sp.val
    | _ => True

theorem instruction_admitted {width : Nat} (base bound : Nat) (instruction : Instruction) (state : State width)
    (hw : bound<2^width) (hb : base≤state.sp.val) (hs : state.sp.val+pushes instruction≤bound) :
    InstructionLegal base bound instruction state ∧ base≤(WordHashPhysicalStack.execute base instruction state).sp.val ∧
      (WordHashPhysicalStack.execute base instruction state).sp.val≤state.sp.val+pushes instruction := by
  cases instruction with
  | push source =>
    change state.sp.val+1≤bound at hs
    have hp : (WordHashPhysicalStack.execute base (.push source) state).sp.val=state.sp.val+1 := by
      rw [WordHashPhysicalStack.execute_eq_direct]
      change (word width (state.sp.val+1)).val=state.sp.val+1
      exact word_value width _ (by omega)
    refine ⟨⟨hb,by omega,by exact ⟨by omega,hp⟩⟩,?_,?_⟩
    · rw [hp];omega
    · rw [hp];exact Nat.le_refl _
  | pop field =>
    change state.sp.val≤bound at hs
    by_cases hz : state.sp.val=base
    · have hp : (WordHashPhysicalStack.execute base (.pop field) state).sp.val=state.sp.val := by
        simp only [WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute,hz,ite_true]
      refine ⟨⟨hb,hs,?_⟩,?_,?_⟩
      · change (if state.sp.val=base then True else _) ;rw [ite_eq_left hz];trivial
      · rw [hp];exact hb
      · rw [hp];exact Nat.le_refl _
    · have hp : (WordHashPhysicalStack.execute base (.pop field) state).sp.val=state.sp.val-1 := by
        simp only [WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute,hz,ite_false]
        exact word_value width _ (by have hh:=state.sp.isLt;omega)
      refine ⟨⟨hb,hs,?_⟩,?_,?_⟩
      · change (if state.sp.val=base then True else _)
        rw [ite_eq_right hz,hp]
        exact ⟨by omega,by omega,by omega⟩
      · rw [hp];omega
      · rw [hp];omega
  | rememberCursor | write | wordCode | decrementFuel =>
    rw [WordHashPhysicalStack.execute_eq_direct]
    change state.sp.val≤bound at hs
    exact ⟨⟨hb,hs,True.intro⟩,hb,Nat.le_refl _⟩

def CodeLegal {width : Nat} (base bound : Nat) : List Instruction → State width → Prop
  | [],state => base≤state.sp.val ∧ state.sp.val≤bound
  | instruction::rest,state => InstructionLegal base bound instruction state ∧
    CodeLegal base bound rest (WordHashPhysicalStack.execute base instruction state)

theorem code_admitted {width : Nat} (base bound : Nat) (code : List Instruction) (state : State width)
    (hw : bound<2^width) (hb : base≤state.sp.val) (hs : state.sp.val+pushCount code≤bound) :
    CodeLegal base bound code state ∧ base≤(WordHashPhysicalStack.run base code state).sp.val ∧
      (WordHashPhysicalStack.run base code state).sp.val≤state.sp.val+pushCount code := by
  induction code generalizing state with
  | nil => exact ⟨⟨hb,hs⟩,hb,Nat.le_refl _⟩
  | cons instruction rest ih =>
    change state.sp.val+(pushes instruction+pushCount rest)≤bound at hs
    have hi:=instruction_admitted base bound instruction state hw hb (by omega)
    have ht:=ih (WordHashPhysicalStack.execute base instruction state) hi.2.1 (by have hp:=hi.2.2;omega)
    refine ⟨⟨hi.1,ht.1⟩,ht.2.1,?_⟩
    have hp:=hi.2.2;have hr:=ht.2.2
    change (WordHashPhysicalStack.run base rest (WordHashPhysicalStack.execute base instruction state)).sp.val≤state.sp.val+(pushes instruction+pushCount rest)
    omega

theorem push_outside {width : Nat} (base capacity : Nat) (source : WordHashInteriorUnlinkCost.Source) (state : State width)
    (h : InstructionLegal base (base+capacity) (.push source) state) :
    ∀ a,WordHashPhysicalStack.outside base capacity a → (WordHashPhysicalStack.execute base (.push source) state).store.heap a=state.store.heap a := by
  rcases h with ⟨hl,_,hp,_⟩
  intro a ha
  have hn : a≠state.sp := by
    intro he
    have hv:=congrArg (fun x : Word width=>x.val) he
    unfold WordHashPhysicalStack.outside at ha
    omega
  rw [WordHashPhysicalStack.execute_eq_direct]
  change WordHashPhysicalStack.write state.store.heap state.sp _ a=state.store.heap a
  simp only [WordHashPhysicalStack.write,hn,ite_false]

theorem pop_read_address {width : Nat} (base bound : Nat) (field : WordHashInteriorUnlinkCost.SavedField) (state : State width)
    (h : InstructionLegal base bound (.pop field) state) (hne : state.sp.val≠base) :
    base≤(word width (state.sp.val-1)).val ∧ (word width (state.sp.val-1)).val<bound ∧
      (word width (state.sp.val-1)).val+1=state.sp.val := by
  have hg:=h.2.2
  change (if state.sp.val=base then True else _) at hg
  rw [ite_eq_right hne] at hg
  simpa only [WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute,hne,ite_false] using hg

theorem more_push_sp {width : Nat} (base : Nat) (state next : State width) (h : advance base state=.more next) :
    next.sp=(WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.pushCode (WordHashUnlinkMachine.kernel base .recordLoad state)).sp := by
  unfold advance at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · split at h <;> cases h <;> exact WordHashUnlinkMachine.continue_sp base _

theorem more_admitted {width : Nat} (base bound : Nat) (state next : State width) (h : advance base state=.more next)
    (hw : bound<2^width) (hb : base≤state.sp.val) (hs : state.sp.val+4*(fuel state.store).val≤bound) :
    CodeLegal base bound WordHashInteriorUnlinkCost.pushCode (WordHashUnlinkMachine.kernel base .recordLoad state) ∧
      base≤next.sp.val ∧ next.sp.val+4*(fuel next.store).val≤bound := by
  have hd:=WordHashUnlinkMachine.more_fuel base state next h
  have hp:=code_admitted base bound WordHashInteriorUnlinkCost.pushCode (WordHashUnlinkMachine.kernel base .recordLoad state) hw (by rw [WordHashUnlinkMachine.kernel_sp];exact hb) (by
    rw [WordHashUnlinkMachine.kernel_sp]
    change state.sp.val+4≤bound;omega)
  have he:=more_push_sp base state next h
  refine ⟨hp.1,?_,?_⟩
  · rw [he];exact hp.2.1
  · have hu:=hp.2.2
    rw [WordHashUnlinkMachine.kernel_sp] at hu
    change (WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.pushCode (WordHashUnlinkMachine.kernel base .recordLoad state)).sp.val≤state.sp.val+4 at hu
    rw [he];omega

def DownLegal {width : Nat} (base bound : Nat) (state : State width) : Prop :=
  base≤state.sp.val ∧ state.sp.val≤bound ∧
    match _h : advance base state with
    | .halt result => base≤result.sp.val ∧ result.sp.val≤bound
    | .more next => CodeLegal base bound WordHashInteriorUnlinkCost.pushCode (WordHashUnlinkMachine.kernel base .recordLoad state) ∧
      DownLegal base bound next
termination_by (fuel state.store).val
decreasing_by have hd:=WordHashUnlinkMachine.more_fuel base state next _h;omega

theorem down_admitted {width : Nat} (base bound : Nat) (depth : Word width) (state : State width)
    (hw : bound<2^width) (hb : base≤state.sp.val) (hs : state.sp.val+4*(fuel state.store).val≤bound) :
    DownLegal base bound state ∧ base≤(descend base depth state).1.sp.val ∧ (descend base depth state).1.sp.val≤bound := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    rw [DownLegal,descend]
    cases ha : advance base state with
    | halt result =>
      dsimp only
      have he:=WordHashMachineStackTrace.halt_sp base state result ha
      rw [he]
      exact ⟨⟨hb,by omega,hb,by omega⟩,hb,by omega⟩
    | more next =>
      dsimp only
      have hd:=WordHashUnlinkMachine.more_fuel base state next ha
      have hm:=more_admitted base bound state next ha hw hb hs
      have ht:=ih _ (by omega) (word width (depth.val+1)) next hm.2.1 hm.2.2 rfl
      exact ⟨⟨hb,by omega,hm.1,ht.1⟩,ht.2.1,ht.2.2⟩

def ResumeLegal {width : Nat} (base bound : Nat) (state : State width) : Prop :=
  CodeLegal base bound WordHashInteriorUnlinkCost.popCode state ∧
    let popped:=WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.popCode state
    if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then
      CodeLegal base bound WordHashInteriorUnlinkCost.backCode popped
    else CodeLegal base bound WordHashInteriorUnlinkCost.restoreCode popped

theorem resume_admitted {width : Nat} (base bound : Nat) (state : State width)
    (hw : bound<2^width) (hb : base≤state.sp.val) (hs : state.sp.val≤bound) :
    ResumeLegal base bound state ∧ base≤(WordHashUnlinkMachine.resume base state).sp.val ∧
      (WordHashUnlinkMachine.resume base state).sp.val≤state.sp.val := by
  let popped:=WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.popCode state
  have hp:=code_admitted base bound WordHashInteriorUnlinkCost.popCode state hw hb hs
  have hl : base≤popped.sp.val := hp.2.1
  have hu : popped.sp.val≤state.sp.val := hp.2.2
  by_cases hc : (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val
  · have ht:=code_admitted base bound WordHashInteriorUnlinkCost.backCode popped hw hl (by change popped.sp.val≤bound;omega)
    have he : WordHashUnlinkMachine.resume base state=WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.backCode popped := by
      unfold WordHashUnlinkMachine.resume
      change (if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then _ else _)=_
      rw [ite_eq_left hc]
    refine ⟨?_,?_,?_⟩
    · change CodeLegal base bound WordHashInteriorUnlinkCost.popCode state ∧ (if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then _ else _)
      rw [ite_eq_left hc];exact ⟨hp.1,ht.1⟩
    · rw [he];exact ht.2.1
    · rw [he];exact Nat.le_trans ht.2.2 hu
  · have ht:=code_admitted base bound WordHashInteriorUnlinkCost.restoreCode popped hw hl (by change popped.sp.val≤bound;omega)
    have he : WordHashUnlinkMachine.resume base state=WordHashUnlinkMachine.kernel base .unlinkWrite (WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.restoreCode popped) := by
      unfold WordHashUnlinkMachine.resume
      change (if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then _ else _)=_
      rw [ite_eq_right hc]
    refine ⟨?_,?_,?_⟩
    · change CodeLegal base bound WordHashInteriorUnlinkCost.popCode state ∧ (if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then _ else _)
      rw [ite_eq_right hc];exact ⟨hp.1,ht.1⟩
    · rw [he,WordHashUnlinkMachine.kernel_sp];exact ht.2.1
    · rw [he,WordHashUnlinkMachine.kernel_sp];exact Nat.le_trans ht.2.2 hu

def UpLegal {width : Nat} (base bound : Nat) (depth : Word width) (state : State width) : Prop :=
  base≤state.sp.val ∧ state.sp.val≤bound ∧ if hz : depth.val=0 then True else
    ResumeLegal base bound state ∧ UpLegal base bound (word width (depth.val-1)) (WordHashUnlinkMachine.resume base state)
termination_by depth.val
decreasing_by rw [word_value width _ (by have hh:=depth.isLt;omega)];omega

theorem up_admitted {width : Nat} (base bound : Nat) (depth : Word width) (state : State width)
    (hw : bound<2^width) (hb : base≤state.sp.val) (hs : state.sp.val≤bound) :
    UpLegal base bound depth state ∧ base≤(unwind base depth state).sp.val ∧ (unwind base depth state).sp.val≤state.sp.val := by
  generalize hn : depth.val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    rw [UpLegal,unwind]
    by_cases hz : depth.val=0
    · simp only [hz,dite_true]
      exact ⟨⟨hb,hs,True.intro⟩,hb,Nat.le_refl _⟩
    · simp only [hz,dite_false]
      have hd : (word width (depth.val-1)).val<depth.val := by
        rw [word_value width _ (by have hh:=depth.isLt;omega)];omega
      have hr:=resume_admitted base bound state hw hb hs
      have ht:=ih _ hd (word width (depth.val-1)) (WordHashUnlinkMachine.resume base state) hr.2.1 (Nat.le_trans hr.2.2 hs) rfl
      exact ⟨⟨hb,hs,hr.1,ht.1⟩,ht.2.1,Nat.le_trans ht.2.2 hr.2.2⟩

def RunLegal {width : Nat} (base bound : Nat) (state : State width) : Prop :=
  DownLegal base bound state ∧ UpLegal base bound (descend base (word width 0) state).2 (descend base (word width 0) state).1

theorem run_admitted {width : Nat} (base bound : Nat) (state : State width)
    (hw : bound<2^width) (hb : base≤state.sp.val) (hs : state.sp.val+4*(fuel state.store).val≤bound) :
    RunLegal base bound state ∧ base≤(WordHashUnlinkMachine.run base state).sp.val ∧ (WordHashUnlinkMachine.run base state).sp.val≤bound := by
  have hd:=down_admitted base bound (word width 0) state hw hb hs
  have hu:=up_admitted base bound (descend base (word width 0) state).2 (descend base (word width 0) state).1 hw hd.2.1 hd.2.2
  exact ⟨⟨hd.1,hu.1⟩,hu.2.1,Nat.le_trans hu.2.2 hd.2.2⟩

theorem reserved_all {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4*(fuel logical.store).val≤capacity) :
    RunLegal base (base+capacity) physical ∧
      (WordHashMachineStackTrace.run base physical).2≤base+capacity ∧
      Rep base capacity (WordHashInteriorUnlinkCost.unlinkRaw logical) (WordHashUnlinkMachine.run base physical) := by
  have hfu : fuel physical.store=fuel logical.store := congrArg (fun regs=>regs (.argument .initialized)) h.registers
  have hl : base≤physical.sp.val := by rw [h.height];omega
  have hr:=run_admitted base (base+capacity) physical hw hl (by rw [h.height,hfu];omega)
  have hp:=WordHashMachineStackTrace.reserved_stack base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  exact ⟨hr.1,hp.2.1,by simpa only [WordHashMachineStackTrace.run_erasure] using hp.1⟩

end DynamicLexBFS.WordHashStackAddress
