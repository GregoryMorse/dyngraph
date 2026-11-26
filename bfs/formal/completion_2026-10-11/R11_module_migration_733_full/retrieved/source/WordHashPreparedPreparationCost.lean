module
public import WordHashPreparedProducerCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedPreparationCost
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

-- The target/reservation routines execute only their explicit field primitives.
-- Their frame calls are composed separately using actual prepared dispatch.
def targetProfile {width : Nat} (physical : State width) :=
  let out:=WordHashInteriorPreparation.targetProfile (WordHashPhysicalStack.snapshot physical)
  (liftPair physical out.1,out.2)

theorem target_erasure {width : Nat} (physical : State width) :
    (targetProfile physical).1=WordHashPhysicalPreparation.target physical := by
  simp only [targetProfile,←WordHashInteriorPreparation.target_erasure]
  exact (target_lift physical (WordHashPhysicalStack.snapshot physical)).symm

theorem target_work {width : Nat} (physical : State width) : (targetProfile physical).2≤32 :=
  WordHashInteriorPreparation.target_work _

def reserveProfile {width : Nat} (physical : State width) :=
  let out:=WordHashInteriorPreparation.reserveProfile (WordHashPhysicalStack.snapshot physical)
  (liftPair physical out.1,out.2)

theorem reserve_erasure {width : Nat} (physical : State width) :
    (reserveProfile physical).1=WordHashPhysicalPreparation.reserve physical := by
  simp only [reserveProfile,←WordHashInteriorPreparation.reserve_erasure]
  exact (reserve_lift physical (WordHashPhysicalStack.snapshot physical)).symm

theorem reserve_work {width : Nat} (physical : State width) : (reserveProfile physical).2≤64 :=
  WordHashInteriorPreparation.reserve_work _

def finishAllowance : Nat := WordHashPreparedFrameCost.budget WordHashInteriorPreparation.enteredCode+128

def finishProfile {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (physical : State width) :=
  match selected with
  | none => ((physical,some (WordHashFlatABI.view physical.store).frame),17)
  | some destination => match supply with
    | none => ((physical,none),2)
    | some requested =>
      let loaded:=WordHashPhysicalPreparation.loadInputs destination requested limit physical
      if WordHashPhysicalPreparation.test loaded.store .same then
        let reserved:=reserveProfile loaded
        match reserved.1.2 with
        | none => ((reserved.1.1,none),16+reserved.2+2)
        | some context =>
          let entered:=WordHashPreparedFrameCost.rawProfile context WordHashInteriorPreparation.enteredCode
            (WordHashFlatABI.view reserved.1.1.store).frame reserved.1.1
          ((entered.1.core,some entered.1.frame),16+reserved.2+15+entered.2+2)
      else ((loaded,none),17)

theorem finish_erasure {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (physical : State width) :
    (finishProfile limit supply selected physical).1=WordHashPhysicalPreparation.finish limit supply selected physical := by
  cases selected with
  | none => rfl
  | some destination =>
    cases supply with
    | none => rfl
    | some requested =>
      simp only [finishProfile,WordHashPhysicalPreparation.finish]
      split
      · simp only [reserve_erasure]
        split
        · rename_i heq
          simp only [heq]
        · rename_i context heq
          simp only [heq,WordHashPreparedFrameCost.raw_erasure]
      · rfl

theorem finish_work {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (physical : State width) :
    (finishProfile limit supply selected physical).2≤finishAllowance := by
  cases selected with
  | none => change 17≤finishAllowance;unfold finishAllowance;omega
  | some destination =>
    cases supply with
    | none => change 2≤finishAllowance;unfold finishAllowance;omega
    | some requested =>
      let loaded:=WordHashPhysicalPreparation.loadInputs destination requested limit physical
      have hr:=reserve_work loaded
      dsimp only [loaded] at hr
      simp only [finishProfile]
      split
      · generalize he : (reserveProfile loaded).1.2=context
        cases context with
        | none => dsimp only;unfold finishAllowance;omega
        | some context =>
          have hf:=WordHashPreparedFrameCost.raw_work context WordHashInteriorPreparation.enteredCode
            (WordHashFlatABI.view (reserveProfile loaded).1.1.store).frame (reserveProfile loaded).1.1
          dsimp only [loaded] at hf
          dsimp only;unfold finishAllowance;omega
      · dsimp only;unfold finishAllowance;omega

def innerAllowance : Nat := WordHashPreparedFrameCost.budget WordHashResidentLifecycle.normalizeCode+finishAllowance+64

def innerProfile {width : Nat} (limit : Word width) (frame : Frame width) (supply : Option (Word width)) (physical : State width) :=
  let normalized:=WordHashPreparedFrameCost.normalizeProfile frame physical
  if WordHashInteriorSelector.test normalized.1.core.store .migrating then
    ((normalized.1.core,some normalized.1.frame),normalized.2+6)
  else
    let selected:=targetProfile normalized.1.core
    let out:=finishProfile limit supply selected.1.2 selected.1.1
    (out.1,normalized.2+4+selected.2+out.2+2)

theorem inner_erasure {width : Nat} (limit : Word width) (frame : Frame width) (supply : Option (Word width)) (physical : State width) :
    (innerProfile limit frame supply physical).1=WordHashPhysicalPreparation.inner limit frame supply physical := by
  simp only [innerProfile,WordHashPreparedFrameCost.normalize_erasure,WordHashPhysicalPreparation.inner]
  split
  · rfl
  · simp only [target_erasure,finish_erasure]

theorem inner_work {width : Nat} (limit : Word width) (frame : Frame width) (supply : Option (Word width)) (physical : State width) :
    (innerProfile limit frame supply physical).2≤innerAllowance := by
  have hn:=WordHashPreparedFrameCost.normalize_work frame physical
  simp only [innerProfile]
  split
  · dsimp only;unfold innerAllowance;omega
  · have ht:=target_work (WordHashPreparedFrameCost.normalizeProfile frame physical).1.core
    have hf:=finish_work limit supply (targetProfile (WordHashPreparedFrameCost.normalizeProfile frame physical).1.core).1.2
      (targetProfile (WordHashPreparedFrameCost.normalizeProfile frame physical).1.core).1.1
    dsimp only;unfold innerAllowance;omega

def allowance : Nat := 512*WordHashInteriorUnlinkCost.bound (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations)+innerAllowance+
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

end DynamicLexBFS.WordHashPreparedPreparationCost
