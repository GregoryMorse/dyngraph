import WordHashPhysicalProducerCost
set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalPreparationCost
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State)

attribute [local irreducible] WordHashStackPhase.runProfile

def liftState {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width) : State width :=
  {physical with store:=logical.store}
def liftPair {width : Nat} {α : Type} (physical : State width) (out : WordHashInteriorUnlinkCost.StackState width × α) : State width × α :=
  (liftState physical out.1,out.2)

theorem lift_store {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width) :
    (liftState physical logical).store=logical.store := rfl
theorem lift_fst {width : Nat} {α : Type} (physical : State width) (out : WordHashInteriorUnlinkCost.StackState width × α) :
    (liftPair physical out).1=liftState physical out.1 := rfl
theorem lift_snd {width : Nat} {α : Type} (physical : State width) (out : WordHashInteriorUnlinkCost.StackState width × α) :
    (liftPair physical out).2=out.2 := rfl

theorem lift_ite {width : Nat} {α : Type} (physical : State width) (p : Prop) [Decidable p]
    (left right : WordHashInteriorUnlinkCost.StackState width × α) :
    liftPair physical (if p then left else right)=(if p then liftPair physical left else liftPair physical right) := by
  split <;> rfl

theorem frame_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width)
    (context : WordHashWordProgram.Context width) (code : WordHashResidentIR.Code) (frame : Frame width) :
    (⟨liftState physical (WordHashInteriorFrame.raw context code frame logical).1,
      (WordHashInteriorFrame.raw context code frame logical).2⟩ : WordHashPhysicalFrame.Outcome width)=
      WordHashPhysicalFrame.raw context code frame (liftState physical logical) := by
  simp only [WordHashPhysicalFrame.raw,WordHashPhysicalCaller.raw_reference] <;> rfl

theorem normalize_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width) (frame : Frame width) :
    (⟨liftState physical (WordHashInteriorFrame.normalizeRaw frame logical).1,
      (WordHashInteriorFrame.normalizeRaw frame logical).2⟩ : WordHashPhysicalFrame.Outcome width)=
      WordHashPhysicalFrame.normalize frame (liftState physical logical) := frame_lift _ _ _ _ _

theorem execute_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width)
    (destination requested limit : Word width) (instruction : WordHashInteriorPreparation.Instruction) :
    WordHashPhysicalPreparation.execute destination requested limit instruction (liftState physical logical)=
      liftState physical (WordHashInteriorPreparation.execute destination requested limit instruction logical) := by
  cases instruction <;> rfl
theorem primitive_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width)
    (instruction : WordHashInteriorPreparation.Instruction) :
    WordHashPhysicalPreparation.primitive instruction (liftState physical logical)=
      liftState physical (WordHashInteriorPreparation.primitive instruction logical) := execute_lift _ _ _ _ _ _
theorem test_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width)
    (test : WordHashInteriorPreparation.Test) :
    WordHashPhysicalPreparation.test (liftState physical logical).store test=WordHashInteriorPreparation.test logical test := by
  cases test <;> rfl
theorem inputs_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width)
    (destination requested limit : Word width) :
    WordHashPhysicalPreparation.loadInputs destination requested limit (liftState physical logical)=
      liftState physical (WordHashInteriorPreparation.loadInputs destination requested limit logical) := by
  simp only [WordHashPhysicalPreparation.loadInputs,WordHashInteriorPreparation.loadInputs,execute_lift]
theorem view_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width) :
    WordHashPhysicalPreparation.reservationView (liftState physical logical)=WordHashInteriorPreparation.reservationView logical := rfl
theorem frame_view_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width) :
    (WordHashFlatABI.view (liftState physical logical).store).frame=WordHashInteriorPreparation.frame logical := rfl

theorem target_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width) :
    WordHashPhysicalPreparation.target (liftState physical logical)=liftPair physical (WordHashInteriorPreparation.targetRaw logical) := by
  unfold WordHashPhysicalPreparation.target WordHashInteriorPreparation.targetRaw
  simp only [primitive_lift,test_lift,lift_ite]
  by_cases hf : WordHashInteriorPreparation.test logical .full=true
  · simp only [hf,ite_true]
    by_cases hs : WordHashInteriorPreparation.test (WordHashInteriorPreparation.primitive .twice logical) .smallDouble=true
    · simp only [hs,ite_true];all_goals rfl
    · simp only [hs,Bool.false_eq_true,ite_false];all_goals rfl
  · simp only [hf,Bool.false_eq_true,ite_false]
    by_cases hl : WordHashInteriorPreparation.test logical .low=true
    · simp only [hl,ite_true];all_goals rfl
    · simp only [hl,Bool.false_eq_true,ite_false]
      by_cases hd : WordHashInteriorPreparation.test logical .dense=true
      · simp only [hd,ite_true];all_goals rfl
      · simp only [hd,Bool.false_eq_true,ite_false];all_goals rfl

theorem reserve_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width) :
    WordHashPhysicalPreparation.reserve (liftState physical logical)=liftPair physical (WordHashInteriorPreparation.reserveRaw logical) := by
  unfold WordHashPhysicalPreparation.reserve WordHashInteriorPreparation.reserveRaw
  simp only [primitive_lift,test_lift,view_lift,lift_ite]
  repeat' first | rfl | (split <;> simp_all only [Bool.false_eq_true,ite_false,ite_true])

theorem finish_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width)
    (limit : Word width) (supply selected : Option (Word width)) :
    WordHashPhysicalPreparation.finish limit supply selected (liftState physical logical)=
      liftPair physical (WordHashInteriorPreparation.finishRaw limit supply selected logical) := by
  cases selected with
  | none => rfl
  | some destination => cases supply with
    | none => rfl
    | some requested =>
      unfold WordHashPhysicalPreparation.finish WordHashInteriorPreparation.finishRaw
      simp only [inputs_lift,test_lift,reserve_lift,lift_fst,lift_snd,frame_view_lift,←frame_lift,lift_ite]
      by_cases hs : WordHashInteriorPreparation.test (WordHashInteriorPreparation.loadInputs destination requested limit logical) .same=true
      · simp only [hs,ite_true]
        cases hr : (WordHashInteriorPreparation.reserveRaw (WordHashInteriorPreparation.loadInputs destination requested limit logical)).2
        all_goals first | rfl | simp only [hr,liftPair]
      · simp only [hs,Bool.false_eq_true,ite_false,liftPair]

theorem inner_lift {width : Nat} (physical : State width) (logical : WordHashInteriorUnlinkCost.StackState width)
    (limit : Word width) (frame : Frame width) (supply : Option (Word width)) :
    WordHashPhysicalPreparation.inner limit frame supply (liftState physical logical)=
      liftPair physical (WordHashInteriorPreparation.innerRaw limit frame supply logical) := by
  unfold WordHashPhysicalPreparation.inner WordHashInteriorPreparation.innerRaw
  simp only [←normalize_lift,lift_store,target_lift,lift_fst,lift_snd,finish_lift,lift_ite]
  split <;> rfl

-- The inner program only changes the shared flat store. Its existing observer
-- executes those same store instructions; the physical stack is handled below.
def innerProfile {width : Nat} (limit : Word width) (frame : Frame width) (supply : Option (Word width)) (physical : State width) :=
  let out:=WordHashInteriorPreparation.innerProfile limit frame supply (WordHashPhysicalStack.snapshot physical)
  (liftPair physical out.1,out.2)

theorem inner_erasure {width : Nat} (limit : Word width) (frame : Frame width) (supply : Option (Word width)) (physical : State width) :
    (innerProfile limit frame supply physical).1=WordHashPhysicalPreparation.inner limit frame supply physical := by
  unfold innerProfile
  dsimp only
  rw [←WordHashInteriorPreparation.inner_erasure]
  exact (inner_lift physical (WordHashPhysicalStack.snapshot physical) limit frame supply).symm

theorem inner_work {width : Nat} (limit : Word width) (frame : Frame width) (supply : Option (Word width)) (physical : State width) :
    (innerProfile limit frame supply physical).2≤512 :=
  WordHashInteriorPreparation.inner_work limit frame supply (WordHashPhysicalStack.snapshot physical)

def allowance : Nat := 512*WordHashInteriorUnlinkCost.bound (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations)+512+
  512*WordHashInteriorUnlinkCost.bound (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations)+16

def prepareProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (supply : Option (Word width)) (physical : State width) :=
  let saved:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let chosen:=innerProfile limit frame supply saved.1
  let restored:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1
  ((restored.1,chosen.1.2),saved.2+chosen.2+restored.2+16)

theorem prepare_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (supply : Option (Word width)) (physical : State width) :
    (prepareProfile base limit frame supply physical).1=WordHashPhysicalPreparation.prepare base limit frame supply physical := by
  simp only [prepareProfile,WordHashPhysicalPreparation.prepare,WordHashPhysicalStack.run_phase_erasure,inner_erasure]

theorem prepare_work {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (supply : Option (Word width)) (physical : State width)
    (hw : 6<2^width) : (prepareProfile base limit frame supply physical).2≤allowance := by
  let saved:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let chosen:=innerProfile limit frame supply saved.1
  have hs:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical hw
  have hc:=inner_work limit frame supply saved.1
  have hr:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1 hw
  change saved.2+chosen.2+(WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1).2+16≤_
  change saved.2≤_ at hs
  change chosen.2≤_ at hc
  unfold allowance;omega

end DynamicLexBFS.WordHashPhysicalPreparationCost
