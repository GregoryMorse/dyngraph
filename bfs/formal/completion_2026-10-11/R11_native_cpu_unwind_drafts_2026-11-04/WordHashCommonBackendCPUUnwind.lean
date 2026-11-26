module
public import WordHashCommonBackendCPUUnwindStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnwind
open WordHashLookupPacket (Word word)
open WordHashCommonBackendCPUUnwindDomain (Live measure)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (Typed)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  WordHashCommonBackendCPUFuelLoop.run (WordHashCommonBackendCPUUnwindStep.profile dataWidth base)
    (measure dataWidth) (WordHashCommonBackendCPUUnwindStep.profile_decreases dataWidth base) state

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUStateLoop.run (WordHashCommonBackendCPUUnwindStep.run dataWidth base)
    (measure dataWidth) (WordHashCommonBackendCPUUnwindStep.decreases dataWidth base) state

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnwindStep.profile
  WordHashCommonBackendCPUUnwindStep.run

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (profile dataWidth base state).1=run dataWidth base state :=
  WordHashCommonBackendCPUStateLoop.erasure (WordHashCommonBackendCPUUnwindStep.run dataWidth base)
    (WordHashCommonBackendCPUUnwindStep.profile dataWidth base) (measure dataWidth)
    (WordHashCommonBackendCPUUnwindStep.profile_decreases dataWidth base)
    (WordHashCommonBackendCPUUnwindStep.erasure dataWidth base) state

theorem profile_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (bank : Rep dataWidth state.val.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (initial : Typed dataWidth state.val.val depth) :
    ∃ following, Rep dataWidth (profile dataWidth base state).1.val.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.unwind base.val depth reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Typed dataWidth (profile dataWidth base state).1.val.val (word dataWidth 0) ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (profile dataWidth base state).2≤(WordHashCommonROMNativeCall.allowance+6934)*(depth.val+1) := by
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
    ∃ view,Rep dataWidth current.val.val.core.memory view ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target.1 ∧ Cache dataWidth (backend dataWidth view) ∧
      Typed dataWidth current.val.val target.2 ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth view=WordHashCommonBackendCPUDepthFields.frame dataWidth logical
  let more := fun target : WordHashPhysicalStack.State dataWidth × Word dataWidth => !decide (target.2.val=0)
  let next := fun target : WordHashPhysicalStack.State dataWidth × Word dataWidth =>
    (if target.2.val=0 then target.1 else WordHashUnlinkMachine.resume base.val target.1,
      if target.2.val=0 then target.2 else word dataWidth (target.2.val-1))
  let finish := fun target : WordHashPhysicalStack.State dataWidth × Word dataWidth =>
    (WordHashUnlinkMachine.unwind base.val target.2 target.1,word dataWidth 0)
  let visits := fun target : WordHashPhysicalStack.State dataWidth × Word dataWidth =>target.2.val+1
  have one (current : Live dataWidth) (target : WordHashPhysicalStack.State dataWidth × Word dataWidth) (related : relation current target) :
      relation (WordHashCommonBackendCPUUnwindStep.profile dataWidth base current).1.1 (next target) ∧
      (WordHashCommonBackendCPUUnwindStep.profile dataWidth base current).1.2= !more target ∧
      (WordHashCommonBackendCPUUnwindStep.profile dataWidth base current).2≤WordHashCommonROMNativeCall.allowance+6934 := by
    obtain ⟨view,b,c,k,t,f⟩:=related
    obtain ⟨following,fb,fc,fk,ft,ff,flag,bounded⟩:=WordHashCommonBackendCPUUnwindStep.correct_cost dataWidth base current view target.1 target.2 b c k t
    refine ⟨⟨following,fb,fc,fk,ft,ff.trans f⟩,?_,bounded⟩
    simpa only [more,Bool.not_not] using flag
  have finished (target : WordHashPhysicalStack.State dataWidth × Word dataWidth) :
      finish target=if more target then finish (next target) else next target := by
    dsimp only [finish,more,next]
    by_cases stopped : target.2.val=0
    · simp only [stopped,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
      conv => lhs;rw [WordHashUnlinkMachine.unwind]
      simp only [stopped,dite_true]
      apply congrArg (fun value : Word dataWidth=>(target.1,value))
      apply Fin.ext
      rw [WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _),stopped]
    · simp only [stopped,decide_false,Bool.not_false,ite_true,ite_false]
      conv => lhs;rw [WordHashUnlinkMachine.unwind]
      simp only [stopped,dite_false]
  have counted (target : WordHashPhysicalStack.State dataWidth × Word dataWidth) :
      visits target=if more target then 1+visits (next target) else 1 := by
    dsimp only [visits,more,next]
    by_cases stopped : target.2.val=0
    · simp only [stopped,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,Nat.zero_add]
    · simp only [stopped,decide_false,Bool.not_false,ite_true,ite_false]
      rw [WordHashLookupPacket.word_value dataWidth _ (by have h:=target.2.isLt;omega)]
      omega
  have actual:=loop (WordHashCommonBackendCPUUnwindStep.profile dataWidth base) (measure dataWidth)
    (WordHashCommonBackendCPUUnwindStep.profile_decreases dataWidth base) more next finish visits relation
    (WordHashCommonROMNativeCall.allowance+6934) one finished counted state (reference,depth) ⟨logical,bank,core,cache,initial,rfl⟩
  obtain ⟨following,b,c,k,t,f⟩:=actual.1
  exact ⟨following,b,c,k,t,f,actual.2⟩

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (bank : Rep dataWidth state.val.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (initial : Typed dataWidth state.val.val depth) :
    ∃ following, Rep dataWidth (run dataWidth base state).val.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.unwind base.val depth reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Typed dataWidth (run dataWidth base state).val.val (word dataWidth 0) ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (profile dataWidth base state).2≤(WordHashCommonROMNativeCall.allowance+6934)*(depth.val+1) := by
  have actual:=profile_correct_cost dataWidth base state logical reference depth bank core cache initial
  rw [erasure] at actual
  exact actual

end DynamicLexBFS.WordHashCommonBackendCPUUnwind
