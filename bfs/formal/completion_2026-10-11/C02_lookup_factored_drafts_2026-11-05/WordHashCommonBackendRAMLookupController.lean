module
public import WordHashCommonBackendRAMLookupRound

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMLookupController
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live fuel)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendLookupControl (more next)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUStateLoop.run (WordHashCommonBackendRAMLookupRound.step dataWidth base)
    (fun current=>fuel dataWidth current.val)
    (fun current continuing=>WordHashCommonBackendRAMLookupRound.decreases dataWidth base current continuing) state

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  WordHashCommonBackendCPUFuelLoop.run (WordHashCommonBackendRAMLookupRound.charged dataWidth base)
    (fun current=>fuel dataWidth current.val) (WordHashCommonBackendRAMLookupRound.decreases dataWidth base) state

def factor : Nat := WordHashCommonROMNativeCall.allowance+679

theorem measured_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (profile dataWidth base state).1=run dataWidth base state := by
  exact WordHashCommonBackendCPUStateLoop.erasure (WordHashCommonBackendRAMLookupRound.step dataWidth base)
    (WordHashCommonBackendRAMLookupRound.charged dataWidth base) (fun current=>fuel dataWidth current.val)
    (WordHashCommonBackendRAMLookupRound.decreases dataWidth base) (fun _=>rfl) state

theorem run_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state=WordHashCommonBackendCPULookupRuntime.run dataWidth base state := by
  have same : WordHashCommonBackendRAMLookupRound.step dataWidth base=WordHashCommonBackendCPULookupRuntime.step dataWidth base := by
    funext current
    exact (WordHashCommonBackendRAMLookupRound.erasure dataWidth base current).trans
      (WordHashCommonBackendCPULookupRuntime.step_erasure dataWidth base current)
  simp only [run,WordHashCommonBackendCPULookupRuntime.run,same]

theorem profile_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (view : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) reference)
    (cache : Cache dataWidth (backend dataWidth view)) :
    ∃ following, Rep dataWidth (profile dataWidth base state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalLoops.lookup base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧
      (profile dataWidth base state).2≤factor*WordHashCommonBackendLookup.visits base reference := by
  let relation : Live dataWidth→WordHashPhysicalStack.State dataWidth→Prop := fun current target=>
    ∃ logical, Rep dataWidth current.val.core.memory logical ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) target ∧ Cache dataWidth (backend dataWidth logical)
  have one (current : Live dataWidth) (target : WordHashPhysicalStack.State dataWidth) (related : relation current target) :
      relation (WordHashCommonBackendRAMLookupRound.charged dataWidth base current).1.1
        (if more target then WordHashPhysicalLoops.stepRaw base.val target else target) ∧
      (WordHashCommonBackendRAMLookupRound.charged dataWidth base current).1.2= !more target ∧
      (WordHashCommonBackendRAMLookupRound.charged dataWidth base current).2≤factor := by
    obtain ⟨logical,represented,original,cached⟩:=related
    have checked:=WordHashCommonBackendCPULookupRound.ready dataWidth base current.val logical target represented original cached
    have cost:=WordHashCommonBackendRAMLookupRound.bound dataWidth base current logical target represented original cached
    refine ⟨?_,?_,cost⟩
    · rw [WordHashCommonBackendRAMLookupRound.erasure]
      exact ⟨WordHashCommonBackendCPULookupRound.after dataWidth base current.val logical,
        checked.1,checked.2.1,checked.2.2.1⟩
    · rw [WordHashCommonBackendRAMLookupRound.erasure]
      exact checked.2.2.2.1
  have counts (target : WordHashPhysicalStack.State dataWidth) : WordHashCommonBackendLookup.visits base target=
      if more target then 1+WordHashCommonBackendLookup.visits base (WordHashPhysicalLoops.stepRaw base.val target) else 1 := by
    rw [WordHashCommonBackendLookup.visits]
  have actual:=WordHashCommonBackendCPUFuelLoopRefinement.refines
    (WordHashCommonBackendRAMLookupRound.charged dataWidth base) (fun current=>fuel dataWidth current.val)
    (WordHashCommonBackendRAMLookupRound.decreases dataWidth base) more (WordHashPhysicalLoops.stepRaw base.val)
    (WordHashPhysicalLoops.lookup base.val) (WordHashCommonBackendLookup.visits base) relation factor one
    (WordHashCommonBackendLookupControl.physical_lookup_eq dataWidth base) counts state reference ⟨view,bank,core,cache⟩
  obtain ⟨following,represented,original,cached⟩:=actual.1
  exact ⟨following,represented,original,cached,actual.2⟩

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (view : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) reference)
    (cache : Cache dataWidth (backend dataWidth view)) :
    run dataWidth base state=WordHashCommonBackendCPULookupRuntime.run dataWidth base state ∧
      ∃ following, Rep dataWidth (run dataWidth base state).val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalLoops.lookup base.val reference) ∧
        Cache dataWidth (backend dataWidth following) ∧
        (profile dataWidth base state).2≤factor*(WordHashInteriorLookup.profile reference.store).2 := by
  have actual:=profile_refines dataWidth base state view reference bank core cache
  rw [measured_erasure] at actual
  obtain ⟨following,represented,original,cached,cost⟩:=actual
  exact ⟨run_eq dataWidth base state,following,represented,original,cached,Nat.le_trans cost
    (Nat.mul_le_mul_left _ (WordHashCommonBackendLookupCharge.reference_visits_bound dataWidth base reference))⟩

end DynamicLexBFS.WordHashCommonBackendRAMLookupController
