module
public import WordHashCommonBackendCPUUnlinkDepthFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnlinkDescentStep
open WordHashLookupPacket (Word word)
open WordHashCommonBackendCPULookupRound (Live fuel)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (Typed)
open WordHashCommonBackendCPUUnlinkAdvance (decisionPair)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : (Live dataWidth × Bool) × Nat :=
  let checked:=WordHashCommonBackendCPUUnlinkRound.run dataWidth base state
  let spent:=(WordHashCommonBackendCPUUnlinkAdvance.profile dataWidth base state).2+
    WordHashCommonBackendCPUUnlinkLeaves.testCharge dataWidth (WordHashCommonBackendCPUUnlinkAdvance.run dataWidth base state)
  if checked.2 then ((checked.1,true),spent) else
    ((WordHashCommonBackendCPUDepthRuntime.run dataWidth true checked.1,false),spent+
      (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUDepthProgram.code dataWidth true))) checked.1.val).2)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Bool :=
  let checked:=WordHashCommonBackendCPUUnlinkRound.run dataWidth base state
  if checked.2 then (checked.1,true) else (WordHashCommonBackendCPUDepthRuntime.run dataWidth true checked.1,false)

def nextDepth {dataWidth : Nat} (depth : Word dataWidth) : WordHashUnlinkMachine.Decision dataWidth → Word dataWidth
  | .halt _ => depth
  | .more _ => word dataWidth (depth.val+1)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnlinkRound.run
  WordHashCommonBackendCPUUnlinkAdvance.run WordHashCommonBackendCPUUnlinkAdvance.profile

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (profile dataWidth base state).1=run dataWidth base state := by
  cases selected : (WordHashCommonBackendCPUUnlinkRound.run dataWidth base state).2 with
  | true => simp only [profile,run,selected,ite_true]
  | false => simp only [profile,run,selected,Bool.false_eq_true,ite_false]

theorem decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (continuing : ¬(run dataWidth base state).2=true) :
    fuel dataWidth (run dataWidth base state).1.val<fuel dataWidth state.val := by
  unfold run at continuing ⊢
  cases selected : (WordHashCommonBackendCPUUnlinkRound.run dataWidth base state).2 with
  | true =>
    simp only [selected,ite_true] at continuing
    exact False.elim (continuing True.intro)
  | false =>
    simp only [selected,Bool.false_eq_true,ite_false]
    rw [WordHashCommonBackendCPUDepthRuntime.fuel_unchanged]
    exact WordHashCommonBackendCPUUnlinkRound.decreases dataWidth base state (by rw [selected];decide)

theorem profile_decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : ¬(profile dataWidth base state).1.2=true) :
    fuel dataWidth (profile dataWidth base state).1.1.val<fuel dataWidth state.val := by
  rw [erasure] at continuing ⊢
  exact decreases dataWidth base state continuing

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (initial : Typed dataWidth state.val depth) :
    ∃ following, Rep dataWidth (profile dataWidth base state).1.1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (decisionPair (WordHashUnlinkMachine.advance base.val reference)).1 ∧
      Cache dataWidth (backend dataWidth following) ∧
      Typed dataWidth (profile dataWidth base state).1.1.val (nextDepth depth (WordHashUnlinkMachine.advance base.val reference)) ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (profile dataWidth base state).1.2= !(decisionPair (WordHashUnlinkMachine.advance base.val reference)).2 ∧
      (profile dataWidth base state).2≤2*WordHashCommonROMNativeCall.allowance+2748 := by
  unfold profile
  generalize checked_eq : WordHashCommonBackendCPUUnlinkRound.run dataWidth base state = checked
  have actual:=WordHashCommonBackendCPUUnlinkRound.correct_cost dataWidth base state logical reference bank core cache
  rw [checked_eq] at actual
  obtain ⟨view,b,c,k,s,flag,bounded⟩:=actual
  have typedRound:=WordHashCommonBackendCPUUnlinkDepthFrame.typed dataWidth state.val checked.1.val logical view depth bank b s initial
  have frameRound:=WordHashCommonBackendCPUUnlinkDepthFrame.frame dataWidth logical view s
  cases outcome : WordHashUnlinkMachine.advance base.val reference with
  | halt target =>
    rw [outcome] at c flag
    change checked.2=true at flag
    simp only [flag,ite_true]
    exact ⟨view,b,c,k,typedRound,frameRound,rfl,by omega⟩
  | more target =>
    rw [outcome] at c flag
    change checked.2=false at flag
    simp only [flag,Bool.false_eq_true,ite_false]
    have moved:=WordHashCommonBackendCPUDepthRuntime.correct_cost dataWidth true checked.1 view target b c k
    have movedDepth:=WordHashCommonBackendCPUDepthRuntime.typed dataWidth true checked.1 view target depth b c k typedRound
    exact ⟨WordHashCommonBackendCPUDepthProgram.after dataWidth true view,moved.1,moved.2.1,moved.2.2.1,
      movedDepth,moved.2.2.2.1.trans frameRound,rfl,by
        have cost : (WordHashCommonBackendCPUTarget.execute
          (.core (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUDepthProgram.code dataWidth true))) checked.1.val).2=29 := moved.2.2.2.2
        omega⟩

end DynamicLexBFS.WordHashCommonBackendCPUUnlinkDescentStep
