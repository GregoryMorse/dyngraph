module
public import WordHashCommonBackendDepth

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendDepthTest
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendDepth (State Rep execute)

def profile (dataWidth : Nat) (state : State dataWidth) : (State dataWidth × Bool) × Nat :=
  let loaded:=execute (.read .x) state
  let zeroed:=execute (.core (WordHashCommonBackendActions.atom dataWidth
    (.literal .y (word (width (layout dataWidth budget)) 0)))) loaded.1
  ((zeroed.1,WordHashCommonPrimitive.compare .equal (zeroed.1.backend.machine.core.registers .x)
    (zeroed.1.backend.machine.core.registers .y)),loaded.2+zeroed.2+1)

theorem profile_snapshot (dataWidth : Nat) (state : State dataWidth) :
    WordHashCommonBackendSnapshot.snapshot (profile dataWidth state).1.1.backend=
      WordHashCommonBackendSnapshot.snapshot state.backend := rfl

theorem profile_depth (dataWidth : Nat) (state : State dataWidth) :
    (profile dataWidth state).1.1.depth=state.depth := rfl

theorem profile_count (dataWidth : Nat) (state : State dataWidth) : (profile dataWidth state).2=3 := rfl

theorem profile_flag (dataWidth : Nat) (state : State dataWidth) :
    (profile dataWidth state).1.2=decide (state.depth.val=0) := by
  change decide (state.depth.val=(word (width (layout dataWidth budget)) 0).val)=_
  rw [WordHashCommonCode.small_value (layout dataWidth budget) 0 (by decide)]

theorem profile_refines (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (h : Rep dataWidth state physical depth)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth state.backend) :
    Rep dataWidth (profile dataWidth state).1.1 physical depth ∧
    WordHashCommonBackendRepresentation.Cache dataWidth (profile dataWidth state).1.1.backend ∧
    (profile dataWidth state).1.2=decide (depth.val=0) := by
  have hs:=profile_snapshot dataWidth state
  refine ⟨⟨WordHashCommonBackendCore.snapshot_core physical h.1 hs,h.2⟩,
    WordHashCommonBackendSnapshot.transport_cache cache hs,?_⟩
  rw [profile_flag]
  exact congrArg (fun n : Nat=>decide (n=0))
    (WordHashCommonBackendRepresentation.data_value_eq (layout dataWidth budget) state.depth depth h.2)

end DynamicLexBFS.WordHashCommonBackendDepthTest
