module
public import WordHashCommonBackendCPUUnlinkDescentStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnlinkDescent
open WordHashLookupPacket (Word word)
open WordHashCommonBackendCPULookupRound (Live fuel)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (Typed)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  WordHashCommonBackendCPUFuelLoop.run (WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base)
    (fun current=>fuel dataWidth current.val) (WordHashCommonBackendCPUUnlinkDescentStep.profile_decreases dataWidth base) state

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUStateLoop.run (WordHashCommonBackendCPUUnlinkDescentStep.run dataWidth base)
    (fun current=>fuel dataWidth current.val) (WordHashCommonBackendCPUUnlinkDescentStep.decreases dataWidth base) state

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnlinkDescentStep.profile
  WordHashCommonBackendCPUUnlinkDescentStep.run

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (profile dataWidth base state).1=run dataWidth base state :=
  WordHashCommonBackendCPUStateLoop.erasure (WordHashCommonBackendCPUUnlinkDescentStep.run dataWidth base)
    (WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base) (fun current=>fuel dataWidth current.val)
    (WordHashCommonBackendCPUUnlinkDescentStep.profile_decreases dataWidth base)
    (WordHashCommonBackendCPUUnlinkDescentStep.erasure dataWidth base) state

theorem profile_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (initial : Typed dataWidth state.val depth) :
    ∃ following, Rep dataWidth (profile dataWidth base state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.descend base.val depth reference).1 ∧
      Cache dataWidth (backend dataWidth following) ∧
      Typed dataWidth (profile dataWidth base state).1.val (WordHashUnlinkMachine.descend base.val depth reference).2 ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (profile dataWidth base state).2≤(2*WordHashCommonROMNativeCall.allowance+2748)*WordHashUnlinkMachine.visits base.val reference := by
  have loop {S R : Type} (step : S → (S × Bool) × Nat) (measure : S → Nat)
      (decreases : ∀ current,¬(step current).1.2=true → measure (step current).1.1<measure current)
      (more : R → Bool) (next finish : R → R) (visits : R → Nat) (relation : S → R → Prop) (budget : Nat)
      (one : ∀ current target,relation current target → relation (step current).1.1 (next target) ∧
        (step current).1.2= !more target ∧ (step current).2≤budget)
      (finished : ∀ target,finish target=if more target then finish (next target) else next target)
      (counted : ∀ target,visits target=if more target then 1+visits (next target) else 1)
      (current : S) (target : R) (related : relation current target) :
      relation (WordHashCommonBackendCPUFuelLoop.run step measure decreases current).1 (finish target) ∧
      (WordHashCommonBackendCPUFuelLoop.run step measure decreases current).2≤budget*visits target := by
    as_aux_lemma =>
      generalize bound : measure current=n
      induction n using Nat.strongRecOn generalizing current target with
      | ind n ih =>
        subst n
        have actual:=one current target related
        rw [WordHashCommonBackendCPUFuelLoop.equation,finished target,counted target]
        dsimp only
        cases selected : more target with
        | false =>
          have stopped : (step current).1.2=true := actual.2.1.trans (by rw [selected];rfl)
          simp only [stopped,ite_true,Bool.false_eq_true,ite_false,Nat.mul_one]
          exact ⟨actual.1,actual.2.2⟩
        | true =>
          have running : (step current).1.2=false := actual.2.1.trans (by rw [selected];rfl)
          have returned:=ih _ (decreases current (by rw [running];decide)) (step current).1.1 (next target) actual.1 rfl
          simp only [running,Bool.false_eq_true,ite_false,ite_true]
          refine ⟨returned.1,?_⟩
          rw [Nat.mul_add,Nat.mul_one]
          exact Nat.add_le_add actual.2.2 returned.2
  let relation : Live dataWidth → (WordHashPhysicalStack.State dataWidth × Word dataWidth) → Prop := fun current target=>
    ∃ view,Rep dataWidth current.val.core.memory view ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target.1 ∧ Cache dataWidth (backend dataWidth view) ∧
      Typed dataWidth current.val target.2 ∧ WordHashCommonBackendCPUDepthFields.frame dataWidth view=WordHashCommonBackendCPUDepthFields.frame dataWidth logical
  let more := fun target : WordHashPhysicalStack.State dataWidth × Word dataWidth =>
    (WordHashCommonBackendCPUUnlinkAdvance.decisionPair (WordHashUnlinkMachine.advance base.val target.1)).2
  let next := fun target : WordHashPhysicalStack.State dataWidth × Word dataWidth =>
    ((WordHashCommonBackendCPUUnlinkAdvance.decisionPair (WordHashUnlinkMachine.advance base.val target.1)).1,
      WordHashCommonBackendCPUUnlinkDescentStep.nextDepth target.2 (WordHashUnlinkMachine.advance base.val target.1))
  let finish := fun target : WordHashPhysicalStack.State dataWidth × Word dataWidth =>WordHashUnlinkMachine.descend base.val target.2 target.1
  let visits := fun target : WordHashPhysicalStack.State dataWidth × Word dataWidth =>WordHashUnlinkMachine.visits base.val target.1
  have one (current : Live dataWidth) (target : WordHashPhysicalStack.State dataWidth × Word dataWidth) (related : relation current target) :
      relation (WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base current).1.1 (next target) ∧
      (WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base current).1.2= !more target ∧
      (WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base current).2≤2*WordHashCommonROMNativeCall.allowance+2748 := by
    obtain ⟨view,b,c,k,t,f⟩:=related
    obtain ⟨following,fb,fc,fk,ft,ff,flag,bounded⟩:=WordHashCommonBackendCPUUnlinkDescentStep.correct_cost dataWidth base current view target.1 target.2 b c k t
    exact ⟨⟨following,fb,fc,fk,ft,ff.trans f⟩,flag,bounded⟩
  have finished (target : WordHashPhysicalStack.State dataWidth × Word dataWidth) :
      finish target=if more target then finish (next target) else next target := by
    cases outcome : WordHashUnlinkMachine.advance base.val target.1 with
    | halt result =>
      dsimp only [finish,more,next]
      conv => lhs;rw [WordHashUnlinkMachine.descend]
      simp only [outcome,WordHashCommonBackendCPUUnlinkAdvance.decisionPair,WordHashCommonBackendCPUUnlinkDescentStep.nextDepth,Bool.false_eq_true,ite_false]
      split
      · rename_i stopped equation
        have same:=WordHashUnlinkMachine.Decision.halt.inj (outcome.symm.trans equation)
        cases same
        rfl
      · rename_i following equation
        have impossible:=outcome.symm.trans equation
        cases impossible
    | more following =>
      dsimp only [finish,more,next]
      conv => lhs;rw [WordHashUnlinkMachine.descend]
      simp only [outcome,WordHashCommonBackendCPUUnlinkAdvance.decisionPair,WordHashCommonBackendCPUUnlinkDescentStep.nextDepth,ite_true]
      split
      · rename_i result equation
        have impossible:=outcome.symm.trans equation
        cases impossible
      · rename_i nextState equation
        have same:=WordHashUnlinkMachine.Decision.more.inj (outcome.symm.trans equation)
        cases same
        rfl
  have counted (target : WordHashPhysicalStack.State dataWidth × Word dataWidth) :
      visits target=if more target then 1+visits (next target) else 1 := by
    cases outcome : WordHashUnlinkMachine.advance base.val target.1 with
    | halt result =>
      dsimp only [visits,more,next]
      conv => lhs;rw [WordHashUnlinkMachine.visits]
      simp only [outcome,WordHashCommonBackendCPUUnlinkAdvance.decisionPair,Bool.false_eq_true,ite_false]
      split
      · rfl
      · rename_i following equation
        have impossible:=outcome.symm.trans equation
        cases impossible
    | more following =>
      dsimp only [visits,more,next]
      conv => lhs;rw [WordHashUnlinkMachine.visits]
      simp only [outcome,WordHashCommonBackendCPUUnlinkAdvance.decisionPair,ite_true]
      split
      · rename_i result equation
        have impossible:=outcome.symm.trans equation
        cases impossible
      · rename_i nextState equation
        have same:=WordHashUnlinkMachine.Decision.more.inj (outcome.symm.trans equation)
        cases same
        rfl
  have actual:=loop (WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base) (fun current=>fuel dataWidth current.val)
    (WordHashCommonBackendCPUUnlinkDescentStep.profile_decreases dataWidth base) more next finish visits relation
    (2*WordHashCommonROMNativeCall.allowance+2748) one finished counted state (reference,depth) ⟨logical,bank,core,cache,initial,rfl⟩
  obtain ⟨following,b,c,k,t,f⟩:=actual.1
  exact ⟨following,b,c,k,t,f,actual.2⟩

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (initial : Typed dataWidth state.val depth) :
    ∃ following, Rep dataWidth (run dataWidth base state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.descend base.val depth reference).1 ∧
      Cache dataWidth (backend dataWidth following) ∧
      Typed dataWidth (run dataWidth base state).val (WordHashUnlinkMachine.descend base.val depth reference).2 ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (profile dataWidth base state).2≤(2*WordHashCommonROMNativeCall.allowance+2748)*WordHashUnlinkMachine.visits base.val reference := by
  have actual:=profile_correct_cost dataWidth base state logical reference depth bank core cache initial
  rw [erasure] at actual
  exact actual

theorem initialized_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state)).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.descend base.val (word dataWidth 0) reference).1 ∧
      Cache dataWidth (backend dataWidth following) ∧
      Typed dataWidth (run dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state)).val
        (WordHashUnlinkMachine.descend base.val (word dataWidth 0) reference).2 ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUDepthInitialize.code dataWidth))) state.val).2+
        (profile dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state)).2≤
          (2*WordHashCommonROMNativeCall.allowance+2748)*WordHashUnlinkMachine.visits base.val reference+7 := by
  generalize started_eq : WordHashCommonBackendCPUDepthInitialize.run dataWidth state=started
  have initialized:=WordHashCommonBackendCPUDepthInitialize.correct_cost dataWidth state logical reference bank core cache
  rw [started_eq] at initialized
  have descended:=correct_cost dataWidth base started (WordHashCommonBackendCPUDepthInitialize.after dataWidth logical)
    reference (word dataWidth 0) initialized.1 initialized.2.1 initialized.2.2.1 initialized.2.2.2.1
  obtain ⟨following,b,c,k,t,f,bounded⟩:=descended
  exact ⟨following,b,c,k,t,f.trans initialized.2.2.2.2.1,by have seven:=initialized.2.2.2.2.2;omega⟩

theorem initialized_depth_visits (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ((run dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state)).val.core.memory
      (WordHashCommonBackendCPUStorage.address dataWidth WordHashCommonBackendCPUDepthFields.register)).val+1=
        WordHashUnlinkMachine.visits base.val reference := by
  generalize terminal_eq : run dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state)=terminal
  have actual:=initialized_correct_cost dataWidth base state logical reference bank core cache
  rw [terminal_eq] at actual
  have typed:=actual.choose_spec.2.2.2.1
  have actualValue:=WordHashCommonBackendRepresentation.data_value_eq
    (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) _ _ typed
  have zero : (word dataWidth 0).val=0 := WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _)
  have counted:=WordHashUnlinkMachine.depth_visits base.val (word dataWidth 0) reference
    (by rw [zero,Nat.zero_add];exact (WordHashInteriorLookup.fuel reference.store).isLt)
  rw [zero,Nat.zero_add] at counted
  exact (congrArg (fun n : Nat=>n+1) actualValue).trans counted

end DynamicLexBFS.WordHashCommonBackendCPUUnlinkDescent
