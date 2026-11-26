import WordHashPhysicalHistory
set_option autoImplicit false
namespace DynamicLexBFS.WordHashMachineStackTrace
open WordHashLookupPacket
open WordHashPhysicalStack (State Rep)
open WordHashInteriorLookup (fuel)
open WordHashInteriorUnlinkCost (StackState Instruction)
open WordHashUnlinkMachine (advance descend unwind)
open WordHashPhysicalLoopTrace (codePeak continuePeak resumePeak)

-- These are proof observers, never extra runtime lists or stacks. Kernel
-- bodies update Store only, so their internal instructions cannot change SP.
def CodeWithin {width : Nat} (bound base : Nat) : List Instruction → State width → Prop
  | [],state => state.sp.val≤bound
  | instruction::rest,state => state.sp.val≤bound ∧
    CodeWithin bound base rest (WordHashPhysicalStack.execute base instruction state)

theorem code_initial_le {width : Nat} (base : Nat) (code : List Instruction) (state : State width) : state.sp.val≤codePeak base code state := by
  cases code
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _

theorem code_within {width : Nat} (bound base : Nat) (code : List Instruction) (state : State width)
    (h : codePeak base code state≤bound) : CodeWithin bound base code state := by
  induction code generalizing state with
  | nil => exact h
  | cons instruction rest ih =>
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) h,ih _ (Nat.le_trans (Nat.le_max_right _ _) h)⟩

theorem halt_sp {width : Nat} (base : Nat) (state result : State width) (h : advance base state=.halt result) : result.sp=state.sp := by
  unfold advance at h
  split at h
  · cases h;rfl
  · split at h
    · cases h;rfl
    · dsimp only at h
      split at h
      · cases h;simp only [WordHashUnlinkMachine.kernel_sp]
      · split at h <;> cases h <;> simp only [WordHashUnlinkMachine.kernel_sp]

theorem more_sp {width : Nat} (base : Nat) (state next : State width) (h : advance base state=.more next) :
    next.sp.val≤continuePeak base (WordHashUnlinkMachine.kernel base .recordLoad state) := by
  unfold advance at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact WordHashPhysicalLoopTrace.continue_final_le_peak base _

def advancePeak {width : Nat} (base : Nat) (state : State width) : Nat :=
  match advance base state with
  | .halt _ => state.sp.val
  | .more _ => max state.sp.val (continuePeak base (WordHashUnlinkMachine.kernel base .recordLoad state))

theorem advance_peak_bound {width : Nat} (base : Nat) (state : State width) :
    state.sp.val≤advancePeak base state ∧ advancePeak base state≤state.sp.val+4 := by
  unfold advancePeak
  split
  · constructor <;> omega
  · have hp:=WordHashPhysicalLoopTrace.continue_peak_bound base (WordHashUnlinkMachine.kernel base .recordLoad state)
    have hs : (WordHashUnlinkMachine.kernel base .recordLoad state).sp=state.sp := WordHashUnlinkMachine.kernel_sp base .recordLoad state
    rw [hs] at hp
    exact ⟨Nat.le_max_left _ _,Nat.max_le.mpr ⟨by omega,hp⟩⟩

def down {width : Nat} (base : Nat) (depth : Word width) (state : State width) : (State width × Word width) × Nat :=
  match _h : advance base state with
  | .halt result => ((result,depth),advancePeak base state)
  | .more next =>
    let tail:=down base (word width (depth.val+1)) next
    (tail.1,max (advancePeak base state) tail.2)
termination_by (fuel state.store).val
decreasing_by have hd:=WordHashUnlinkMachine.more_fuel base state next _h;omega

theorem down_erasure {width : Nat} (base : Nat) (depth : Word width) (state : State width) : (down base depth state).1=descend base depth state := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    rw [down,descend]
    cases ha : advance base state with
    | halt result => rfl
    | more next =>
      have hd:=WordHashUnlinkMachine.more_fuel base state next ha
      exact ih _ (by omega) (word width (depth.val+1)) next rfl

theorem down_bound {width : Nat} (base : Nat) (depth : Word width) (state : State width) :
    (down base depth state).1.1.sp.val≤(down base depth state).2 ∧
      (down base depth state).2≤state.sp.val+4*(fuel state.store).val ∧ state.sp.val≤(down base depth state).2 := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    rw [down]
    cases ha : advance base state with
    | halt result =>
      have hs:=halt_sp base state result ha
      simp only [advancePeak,ha]
      rw [hs]
      refine ⟨Nat.le_refl _,?_,Nat.le_refl _⟩
      omega
    | more next =>
      have hd:=WordHashUnlinkMachine.more_fuel base state next ha
      have ht:=ih _ (by omega) (word width (depth.val+1)) next rfl
      have hs:=more_sp base state next ha
      have hp:=(advance_peak_bound base state).2
      have hn : next.sp.val≤advancePeak base state := by
        unfold advancePeak
        rw [ha]
        exact Nat.le_trans hs (Nat.le_max_right _ _)
      have he:=(advance_peak_bound base state).1
      change (down base (word width (depth.val+1)) next).1.1.sp.val≤max (advancePeak base state) (down base (word width (depth.val+1)) next).2 ∧ _
      refine ⟨Nat.le_trans ht.1 (Nat.le_max_right _ _),?_,Nat.le_trans he (Nat.le_max_left _ _)⟩
      apply Nat.max_le.mpr
      constructor <;> omega

def ResumeWithin {width : Nat} (bound base : Nat) (state : State width) : Prop :=
  CodeWithin bound base WordHashInteriorUnlinkCost.popCode state ∧
    let popped:=WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.popCode state
    if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then
      CodeWithin bound base WordHashInteriorUnlinkCost.backCode popped
    else CodeWithin bound base WordHashInteriorUnlinkCost.restoreCode popped ∧
      (WordHashUnlinkMachine.kernel base .unlinkWrite (WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.restoreCode popped)).sp.val≤bound

theorem resume_initial_le {width : Nat} (base : Nat) (state : State width) : state.sp.val≤resumePeak base state :=
  Nat.le_trans (code_initial_le base WordHashInteriorUnlinkCost.popCode state) (Nat.le_max_left _ _)

theorem resume_within {width : Nat} (bound base : Nat) (state : State width) (h : resumePeak base state≤bound) : ResumeWithin bound base state := by
  unfold resumePeak at h
  have hp:=Nat.le_trans (Nat.le_max_left _ _) h
  have hl:=Nat.le_trans (Nat.le_max_right _ _) h
  unfold ResumeWithin
  refine ⟨code_within bound base _ state hp,?_⟩
  dsimp only at hl ⊢
  split
  · rename_i hc
    rw [ite_eq_left hc] at hl
    exact code_within bound base _ _ hl
  · rename_i hc
    rw [ite_eq_right hc] at hl
    exact ⟨code_within bound base _ _ (Nat.le_trans (Nat.le_max_left _ _) hl),Nat.le_trans (Nat.le_max_right _ _) hl⟩

def up {width : Nat} (base : Nat) (depth : Word width) (state : State width) : State width × Nat :=
  if hz : depth.val=0 then (state,state.sp.val) else
    let tail:=up base (word width (depth.val-1)) (WordHashUnlinkMachine.resume base state)
    (tail.1,max (resumePeak base state) tail.2)
termination_by depth.val
decreasing_by
  rw [word_value width _ (by have hd:=depth.isLt;omega)];omega

theorem up_erasure {width : Nat} (base : Nat) (depth : Word width) (state : State width) : (up base depth state).1=unwind base depth state := by
  generalize hn : depth.val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    rw [up,unwind]
    by_cases hz : depth.val=0
    · simp only [hz,dite_true]
    · have hd : (word width (depth.val-1)).val<depth.val := by
        rw [word_value width _ (by have hh:=depth.isLt;omega)];omega
      simpa only [hz,dite_false] using ih _ hd (word width (depth.val-1)) (WordHashUnlinkMachine.resume base state) rfl

theorem up_bound {width : Nat} (base : Nat) (depth : Word width) (state : State width) :
    (up base depth state).1.sp.val≤(up base depth state).2 ∧ (up base depth state).2=state.sp.val := by
  generalize hn : depth.val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    rw [up]
    by_cases hz : depth.val=0
    · simp only [hz,dite_true];exact ⟨Nat.le_refl _,True.intro⟩
    · have hd : (word width (depth.val-1)).val<depth.val := by
        rw [word_value width _ (by have hh:=depth.isLt;omega)];omega
      have ht:=ih _ hd (word width (depth.val-1)) (WordHashUnlinkMachine.resume base state) rfl
      have hr:=WordHashPhysicalLoopTrace.resume_peak_bound base state
      have hs:=WordHashPhysicalLoopTrace.resume_final_le_peak base state
      have hi:=resume_initial_le base state
      simp only [hz,dite_false]
      change (up base _ _).1.sp.val≤max (resumePeak base state) (up base _ _).2 ∧ _
      refine ⟨Nat.le_trans ht.1 (Nat.le_max_right _ _),?_⟩
      have he : (WordHashUnlinkMachine.resume base state).sp.val≤state.sp.val := Nat.le_trans hs hr
      rw [ht.2]
      apply Nat.le_antisymm
      · exact Nat.max_le.mpr ⟨hr,he⟩
      · exact Nat.le_trans hi (Nat.le_max_left _ _)

def DownWithin {width : Nat} (bound base : Nat) (state : State width) : Prop :=
  state.sp.val≤bound ∧
    match _h : advance base state with
    | .halt result => result.sp.val≤bound
    | .more next => CodeWithin bound base WordHashInteriorUnlinkCost.pushCode (WordHashUnlinkMachine.kernel base .recordLoad state) ∧
      DownWithin bound base next
termination_by (fuel state.store).val
decreasing_by have hd:=WordHashUnlinkMachine.more_fuel base state next _h;omega

theorem down_within {width : Nat} (bound base : Nat) (depth : Word width) (state : State width) (h : (down base depth state).2≤bound) :
    DownWithin bound base state := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    have he:=(down_bound base depth state).2.2
    have hentry : state.sp.val≤bound := Nat.le_trans he h
    rw [down] at h
    rw [DownWithin]
    refine ⟨hentry,?_⟩
    cases ha : advance base state with
    | halt result =>
      rw [ha] at h
      dsimp only at h ⊢
      have hs:=halt_sp base state result ha
      rw [hs];exact hentry
    | more next =>
      rw [ha] at h
      dsimp only at h ⊢
      have hd:=WordHashUnlinkMachine.more_fuel base state next ha
      have hp:=Nat.le_trans (Nat.le_max_left _ _) h
      have ht:=Nat.le_trans (Nat.le_max_right _ _) h
      have hc : continuePeak base (WordHashUnlinkMachine.kernel base .recordLoad state)≤bound := by
        unfold advancePeak at hp
        rw [ha] at hp
        exact Nat.le_trans (Nat.le_max_right _ _) hp
      exact ⟨code_within bound base _ _ hc,ih _ (by omega) (word width (depth.val+1)) next ht rfl⟩

def UpWithin {width : Nat} (bound base : Nat) (depth : Word width) (state : State width) : Prop :=
  state.sp.val≤bound ∧ if hz : depth.val=0 then True else ResumeWithin bound base state ∧
    UpWithin bound base (word width (depth.val-1)) (WordHashUnlinkMachine.resume base state)
termination_by depth.val
decreasing_by rw [word_value width _ (by have hd:=depth.isLt;omega)];omega

theorem up_within {width : Nat} (bound base : Nat) (depth : Word width) (state : State width) (h : (up base depth state).2≤bound) :
    UpWithin bound base depth state := by
  generalize hn : depth.val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    have hi : state.sp.val≤bound := by rw [←(up_bound base depth state).2];exact h
    rw [up] at h
    rw [UpWithin]
    refine ⟨hi,?_⟩
    by_cases hz : depth.val=0
    · simp only [hz,dite_true]
    · simp only [hz,dite_false] at h ⊢
      have hd : (word width (depth.val-1)).val<depth.val := by
        rw [word_value width _ (by have hh:=depth.isLt;omega)];omega
      exact ⟨resume_within bound base state (Nat.le_trans (Nat.le_max_left _ _) h),
        ih _ hd (word width (depth.val-1)) (WordHashUnlinkMachine.resume base state) (Nat.le_trans (Nat.le_max_right _ _) h) rfl⟩

def run {width : Nat} (base : Nat) (state : State width) : State width × Nat :=
  let terminal:=down base (word width 0) state
  let returned:=up base terminal.1.2 terminal.1.1
  (returned.1,max terminal.2 returned.2)

theorem run_erasure {width : Nat} (base : Nat) (state : State width) : (run base state).1=WordHashUnlinkMachine.run base state := by
  simp only [run,WordHashUnlinkMachine.run,up_erasure,down_erasure]

theorem run_bound {width : Nat} (base : Nat) (state : State width) :
    (run base state).1.sp.val≤(run base state).2 ∧ (run base state).2≤state.sp.val+4*(fuel state.store).val := by
  have hd:=down_bound base (word width 0) state
  have hu:=up_bound base (down base (word width 0) state).1.2 (down base (word width 0) state).1.1
  change (up base _ _).1.sp.val≤max (down base (word width 0) state).2 (up base _ _).2 ∧ _
  refine ⟨Nat.le_trans hu.1 (Nat.le_max_right _ _),?_⟩
  change max (down base (word width 0) state).2 (up base (down base (word width 0) state).1.2 (down base (word width 0) state).1.1).2≤_
  rw [hu.2]
  exact Nat.max_le.mpr ⟨hd.2.1,Nat.le_trans hd.1 hd.2.1⟩

theorem run_within {width : Nat} (bound base : Nat) (state : State width) (h : (run base state).2≤bound) :
    DownWithin bound base state ∧
      UpWithin bound base (descend base (word width 0) state).2 (descend base (word width 0) state).1 := by
  have hd:=Nat.le_trans (Nat.le_max_left _ _) h
  have hu:=Nat.le_trans (Nat.le_max_right _ _) h
  have hr:=up_within bound base (down base (word width 0) state).1.2 (down base (word width 0) state).1.1 hu
  rw [down_erasure] at hr
  exact ⟨down_within bound base (word width 0) state hd,hr⟩

theorem reserved_stack {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width) (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hword : 7<2^width)
    (hs : logical.words.length+4*(fuel logical.store).val≤capacity) :
    Rep base capacity (WordHashInteriorUnlinkCost.unlinkRaw logical) (run base physical).1 ∧
      (run base physical).2≤base+capacity ∧ DownWithin (base+capacity) base physical ∧
      UpWithin (base+capacity) base (descend base (word width 0) physical).2 (descend base (word width 0) physical).1 := by
  have hr:=WordHashPhysicalLoops.unlink_refines base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  have hp:=(run_bound base physical).2
  have hfu : fuel physical.store=fuel logical.store := congrArg (fun regs=>regs (.argument .initialized)) h.registers
  rw [h.height,hfu] at hp
  have hp' : (run base physical).2≤base+capacity := by omega
  have ht:=run_within (base+capacity) base physical hp'
  exact ⟨by rw [run_erasure];exact hr,hp',ht.1,ht.2⟩

end DynamicLexBFS.WordHashMachineStackTrace
