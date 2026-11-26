module
public import WordHashCommonBackendLookupCharge

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendLookupRuntime
open WordHashLookupPacket (Word)
open WordHashCommonBackendLookupControl (Live round)
open WordHashCommonBackendCore (fuel CoreRep)

-- The state-only loop has a tail transition and no operation-count writer.
def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  let checked:=round dataWidth base state
  if checked.1.2 then checked.1.1 else run dataWidth base checked.1.1
termination_by fuel dataWidth state.val
decreasing_by exact WordHashCommonBackendLookupControl.round_decreases dataWidth base state (by assumption)

theorem run_eq_profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state=(WordHashCommonBackendLookup.profile dataWidth base state).1 := by
  rw [run,WordHashCommonBackendLookup.profile]
  split
  · rfl
  · exact run_eq_profile dataWidth base (round dataWidth base state).1.1
termination_by fuel dataWidth state.val
decreasing_by exact WordHashCommonBackendLookupControl.round_decreases dataWidth base state (by assumption)

theorem run_reference_charge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val physical) :
    CoreRep dataWidth (run dataWidth base state).val (WordHashPhysicalLoops.lookup base.val physical) ∧
    (WordHashCommonBackendLookup.profile dataWidth base state).2≤
      WordHashCommonBackendLookup.factor*(WordHashInteriorLookup.profile physical.store).2 := by
  rw [run_eq_profile]
  exact WordHashCommonBackendLookupCharge.profile_reference_charge dataWidth base state physical h

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendCore.Ready dataWidth (run dataWidth base state).val := (run dataWidth base state).property

end DynamicLexBFS.WordHashCommonBackendLookupRuntime
