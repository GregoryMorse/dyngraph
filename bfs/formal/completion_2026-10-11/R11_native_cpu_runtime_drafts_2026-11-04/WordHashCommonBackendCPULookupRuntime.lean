module
public import WordHashCommonBackendCPURoundRuntime

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPULookupRuntime
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live fuel)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem ready (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPURoundRuntime.round dataWidth base state.val).1 := by
  have same:=congrArg Prod.fst (WordHashCommonBackendCPURoundRuntime.round_erasure dataWidth base state.val)
  rw [←same]
  exact (WordHashCommonBackendCPULookupRound.round dataWidth base state).1.1.property

def step (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Bool :=
  let checked:=WordHashCommonBackendCPURoundRuntime.round dataWidth base state.val
  (⟨checked.1,ready dataWidth base state⟩,checked.2)

theorem step_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (WordHashCommonBackendCPULookupRound.round dataWidth base state).1=step dataWidth base state := by
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst (WordHashCommonBackendCPURoundRuntime.round_erasure dataWidth base state.val)
  · change (WordHashCommonBackendCPULookupRound.profile dataWidth base state.val).1.2=
      (WordHashCommonBackendCPURoundRuntime.round dataWidth base state.val).2
    exact congrArg Prod.snd (WordHashCommonBackendCPURoundRuntime.round_erasure dataWidth base state.val)

theorem decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : ¬(step dataWidth base state).2=true) :
    fuel dataWidth (step dataWidth base state).1.val<fuel dataWidth state.val :=
  WordHashCommonBackendCPUStateLoop.decreases_of_erasure (step dataWidth base)
    (WordHashCommonBackendCPULookupRound.round dataWidth base) (fun current=>fuel dataWidth current.val)
    (WordHashCommonBackendCPULookupRound.round_decreases dataWidth base) (step_erasure dataWidth base) state continuing

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUStateLoop.run (step dataWidth base) (fun current=>fuel dataWidth current.val)
    (decreases dataWidth base) state

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (WordHashCommonBackendCPULookupLoop.profile dataWidth base state).1=run dataWidth base state :=
  WordHashCommonBackendCPUStateLoop.erasure (step dataWidth base)
    (WordHashCommonBackendCPULookupRound.round dataWidth base) (fun current=>fuel dataWidth current.val)
    (WordHashCommonBackendCPULookupRound.round_decreases dataWidth base) (step_erasure dataWidth base) state

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth base state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalLoops.lookup base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧
      (WordHashCommonBackendCPULookupLoop.profile dataWidth base state).2≤
        WordHashCommonBackendCPULookupLoop.factor*(WordHashInteriorLookup.profile reference.store).2 := by
  have actual:=WordHashCommonBackendCPULookupLoop.profile_refines dataWidth base state logical reference represented original cache
  rw [erasure] at actual
  obtain ⟨following,bank,core,cached,bound⟩:=actual
  exact ⟨following,bank,core,cached,Nat.le_trans bound
    (Nat.mul_le_mul_left _ (WordHashCommonBackendLookupCharge.reference_visits_bound dataWidth base reference))⟩

end DynamicLexBFS.WordHashCommonBackendCPULookupRuntime
