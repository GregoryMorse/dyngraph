module
public import WordHashCommonBackendCPUUnwindDomain

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnwindStep
open WordHashLookupPacket (Word word)
open WordHashCommonBackendCPUUnwindDomain (Live measure test down resume)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (Typed)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : (Live dataWidth × Bool) × Nat :=
  let checked:=test dataWidth state
  let spent:=(WordHashCommonBackendCPUDepthTest.profile dataWidth state.val.val).2
  if checked.2 then ((checked.1,true),spent) else
    let lowered:=down dataWidth checked.1
    ((resume dataWidth base lowered,false),spent+
      (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile
        (WordHashCommonBackendCPUDepthProgram.code dataWidth false))) checked.1.val.val).2+
      (WordHashCommonBackendCPUResume.profile dataWidth base lowered.val).2)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Bool :=
  let checked:=test dataWidth state
  if checked.2 then (checked.1,true) else (resume dataWidth base (down dataWidth checked.1),false)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (profile dataWidth base state).1=run dataWidth base state := by
  cases selected : (test dataWidth state).2 with
  | true => simp only [profile,run,selected,ite_true]
  | false => simp only [profile,run,selected,Bool.false_eq_true,ite_false]

theorem decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : ¬(run dataWidth base state).2=true) :
    measure dataWidth (run dataWidth base state).1<measure dataWidth state := by
  have observed:=WordHashCommonBackendCPUUnwindDomain.test_observations dataWidth state
  unfold run at continuing ⊢
  cases selected : (test dataWidth state).2 with
  | true =>
    simp only [selected,ite_true] at continuing
    exact False.elim (continuing True.intro)
  | false =>
    simp only [selected,Bool.false_eq_true,ite_false]
    rw [WordHashCommonBackendCPUUnwindDomain.resume_measure,WordHashCommonBackendCPUUnwindDomain.down_measure,observed.1]
    have positive : measure dataWidth state≠0 := by
      intro zero
      have impossible:=observed.2
      rw [selected,zero] at impossible
      cases impossible
    omega

theorem profile_decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : ¬(profile dataWidth base state).1.2=true) :
    measure dataWidth (profile dataWidth base state).1.1<measure dataWidth state := by
  rw [erasure] at continuing ⊢
  exact decreases dataWidth base state continuing

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (bank : Rep dataWidth state.val.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (initial : Typed dataWidth state.val.val depth) :
    ∃ following, Rep dataWidth (profile dataWidth base state).1.1.val.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following)
        (if depth.val=0 then reference else WordHashUnlinkMachine.resume base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧
      Typed dataWidth (profile dataWidth base state).1.1.val.val (if depth.val=0 then depth else word dataWidth (depth.val-1)) ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (profile dataWidth base state).1.2=decide (depth.val=0) ∧
      (profile dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+6934 := by
  have tested:=WordHashCommonBackendCPUDepthTest.correct_cost dataWidth state.val logical reference bank core cache
  have testedDepth:=WordHashCommonBackendCPUDepthTest.typed dataWidth state.val logical reference depth bank core cache initial
  have flag : (test dataWidth state).2=decide (depth.val=0) := by
    have observed:=WordHashCommonBackendCPUUnwindDomain.test_observations dataWidth state
    have actualValue:=WordHashCommonBackendCPUUnwindDomain.value dataWidth state.val depth initial
    exact observed.2.trans (congrArg (fun n : Nat=>decide (n=0)) actualValue)
  unfold profile
  by_cases stopped : depth.val=0
  · simp only [flag,stopped,decide_true,ite_true]
    exact ⟨WordHashCommonBackendCPUDepthTest.after dataWidth logical,tested.1,tested.2.1,tested.2.2.1,
      testedDepth,tested.2.2.2.1,True.intro,by have cost:=tested.2.2.2.2.2;omega⟩
  · simp only [flag,stopped,decide_false,Bool.false_eq_true,ite_false]
    have lowered:=WordHashCommonBackendCPUDepthRuntime.correct_cost dataWidth false
      (WordHashCommonBackendCPUDepthTest.run dataWidth state.val).1
      (WordHashCommonBackendCPUDepthTest.after dataWidth logical) reference tested.1 tested.2.1 tested.2.2.1
    have loweredDepth:=WordHashCommonBackendCPUDepthRuntime.typed dataWidth false
      (WordHashCommonBackendCPUDepthTest.run dataWidth state.val).1
      (WordHashCommonBackendCPUDepthTest.after dataWidth logical) reference depth tested.1 tested.2.1 tested.2.2.1 testedDepth
    obtain ⟨following,b,c,k,stable,bounded⟩:=WordHashCommonBackendCPUResume.correct_cost dataWidth base
      (WordHashCommonBackendCPUDepthRuntime.run dataWidth false (WordHashCommonBackendCPUDepthTest.run dataWidth state.val).1)
      (WordHashCommonBackendCPUDepthProgram.after dataWidth false (WordHashCommonBackendCPUDepthTest.after dataWidth logical))
      reference lowered.1 lowered.2.1 lowered.2.2.1
    have transported:=WordHashCommonBackendCPUResume.typed dataWidth base
      (WordHashCommonBackendCPUDepthRuntime.run dataWidth false (WordHashCommonBackendCPUDepthTest.run dataWidth state.val).1)
      (word dataWidth (depth.val-1)) loweredDepth
    refine ⟨following,b,c,k,transported,
      (WordHashCommonBackendCPUUnlinkDepthFrame.frame dataWidth _ _ stable).trans (lowered.2.2.2.1.trans tested.2.2.2.1),True.intro,?_⟩
    have costTest:=tested.2.2.2.2.2
    have costDown : (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile
      (WordHashCommonBackendCPUDepthProgram.code dataWidth false))) (test dataWidth state).1.val.val).2=30 := lowered.2.2.2.2
    change (WordHashCommonBackendCPUResume.profile dataWidth base (down dataWidth (test dataWidth state).1).val).2≤
      WordHashCommonROMNativeCall.allowance+6892 at bounded
    rw [costTest,costDown]
    omega

end DynamicLexBFS.WordHashCommonBackendCPUUnwindStep
