module
public import WordHashCommonBackendRAMUnlinkRounds
public import WordHashCommonBackendRAMEdgeLoop
public import WordHashCommonBackendCPUUnlink

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMUnlinkController
open WordHashLookupPacket (Word word)
open WordHashCommonBackendCPULookupRound (Live fuel)
open WordHashCommonBackendRAMUnlinkRounds
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (Typed)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def descend (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :=
  WordHashCommonBackendCPUStateLoop.run (descentStep dataWidth base) (fun current=>fuel dataWidth current.val)
    (descent_decreases dataWidth base) state

def descentProfile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :=
  WordHashCommonBackendCPUFuelLoop.run (descentCharged dataWidth base) (fun current=>fuel dataWidth current.val)
    (descent_decreases dataWidth base) state

def unwind (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth) :=
  WordHashCommonBackendCPUStateLoop.run (unwindStep dataWidth base)
    (WordHashCommonBackendCPUUnwindDomain.measure dataWidth) (unwind_decreases dataWidth base) state

def unwindProfile (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth) :=
  WordHashCommonBackendCPUFuelLoop.run (unwindCharged dataWidth base)
    (WordHashCommonBackendCPUUnwindDomain.measure dataWidth) (unwind_decreases dataWidth base) state

theorem descent_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    descend dataWidth base state=WordHashCommonBackendCPUUnlinkDescent.run dataWidth base state := by
  have same : descentStep dataWidth base=WordHashCommonBackendCPUUnlinkDescentStep.run dataWidth base := by
    funext current
    exact descent_step_eq dataWidth base current
  simp only [descend,WordHashCommonBackendCPUUnlinkDescent.run,same]

theorem unwind_eq (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth) :
    unwind dataWidth base state=WordHashCommonBackendCPUUnwind.run dataWidth base state := by
  have same : unwindStep dataWidth base=WordHashCommonBackendCPUUnwindStep.run dataWidth base := by
    funext current
    exact unwind_step_eq dataWidth base current
  simp only [unwind,WordHashCommonBackendCPUUnwind.run,same]

theorem descent_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (descentProfile dataWidth base state).2≤2*(WordHashCommonBackendCPUUnlinkDescent.profile dataWidth base state).2 := by
  exact WordHashCommonBackendRAMEdgeLoop.cost_le (descentCharged dataWidth base)
    (WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base) (fun current=>fuel dataWidth current.val)
    (descent_decreases dataWidth base) (WordHashCommonBackendCPUUnlinkDescentStep.profile_decreases dataWidth base)
    (descent_same dataWidth base) (descent_bound dataWidth base) state

theorem unwind_cost (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth) :
    (unwindProfile dataWidth base state).2≤2*(WordHashCommonBackendCPUUnwind.profile dataWidth base state).2 := by
  exact WordHashCommonBackendRAMEdgeLoop.cost_le (unwindCharged dataWidth base)
    (WordHashCommonBackendCPUUnwindStep.profile dataWidth base) (WordHashCommonBackendCPUUnwindDomain.measure dataWidth)
    (unwind_decreases dataWidth base) (WordHashCommonBackendCPUUnwindStep.profile_decreases dataWidth base)
    (unwind_same dataWidth base) (unwind_bound dataWidth base) state

theorem initialized_ready (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendCPUUnwindDomain.Domain dataWidth
      (descend dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state)) := by
  rw [descent_eq]
  exact WordHashCommonBackendCPUUnwindDomain.initialized_ready dataWidth base state

def initialized (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : WordHashCommonBackendCPUUnwindDomain.Live dataWidth :=
  ⟨descend dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state),initialized_ready dataWidth base state⟩

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  (unwind dataWidth base (initialized dataWidth base state)).val

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth×Nat :=
  (run dataWidth base state,
    (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile
      (WordHashCommonBackendCPUDepthInitialize.code dataWidth))) state.val).2+
    (descentProfile dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state)).2+
    (unwindProfile dataWidth base (initialized dataWidth base state)).2)

theorem initialized_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    initialized dataWidth base state=WordHashCommonBackendCPUUnwindDomain.initialized dataWidth base state := by
  apply Subtype.ext
  exact descent_eq dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state)

theorem run_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state=WordHashCommonBackendCPUUnlink.run dataWidth base state := by
  have compose {A B C : Type} (project : B→C) (first second : B→B) (before after : A→B)
      (tailEq : first=second) (headEq : before=after) :
      (fun current=>project (first (before current)))=(fun current=>project (second (after current))) := by
    cases tailEq
    cases headEq
    rfl
  have composed:=compose Subtype.val (unwind dataWidth base) (WordHashCommonBackendCPUUnwind.run dataWidth base)
    (initialized dataWidth base) (WordHashCommonBackendCPUUnwindDomain.initialized dataWidth base)
    (funext (unwind_eq dataWidth base)) (funext (initialized_eq dataWidth base))
  have whole : run dataWidth base=WordHashCommonBackendCPUUnlink.run dataWidth base := composed
  exact congrFun whole state

theorem profile_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (profile dataWidth base state).2≤2*(WordHashCommonBackendCPUUnlink.profile dataWidth base state).2 := by
  have first:=descent_cost dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state)
  have second:=unwind_cost dataWidth base (initialized dataWidth base state)
  rw [initialized_eq] at second
  simp only [profile,WordHashCommonBackendCPUUnlink.profile,initialized_eq]
  omega

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    run dataWidth base state=WordHashCommonBackendCPUUnlink.run dataWidth base state ∧
      ∃ following,Rep dataWidth (run dataWidth base state).val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalLoops.unlink base.val reference) ∧
        Cache dataWidth (backend dataWidth following) ∧ Typed dataWidth (run dataWidth base state).val (word dataWidth 0) ∧
        WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
        (profile dataWidth base state).2≤2*((3*WordHashCommonROMNativeCall.allowance+9682)*WordHashUnlinkMachine.visits base.val reference+7) := by
  obtain ⟨following,b,c,k,t,f,cost⟩:=WordHashCommonBackendCPUUnlink.correct_cost dataWidth base state logical reference bank core cache
  have bounded:=Nat.le_trans (profile_cost dataWidth base state) (Nat.mul_le_mul_left 2 cost)
  refine ⟨run_eq dataWidth base state,following,?_,?_,?_,?_,?_,bounded⟩
  · simpa only [run_eq] using b
  · simpa only [run_eq] using c
  · exact k
  · simpa only [run_eq] using t
  · exact f

end DynamicLexBFS.WordHashCommonBackendRAMUnlinkController
