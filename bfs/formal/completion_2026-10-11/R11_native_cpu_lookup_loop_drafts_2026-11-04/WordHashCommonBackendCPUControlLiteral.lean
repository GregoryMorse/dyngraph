module
public import WordHashCommonBackendCPUGuard
public import WordHashCommonBackendLookup

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUControlLiteral
open WordHashLookupPacket (word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUPrimitive (ordinary)

def write (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (value : Nat)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :=
  WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
    (WordHashCommonBackendActions.atom dataWidth (.literal destination (word (width (layout dataWidth budget)) value)))) physical

def afterWrite (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (value : Nat)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  lift dataWidth logical (WordHashCommonBackendMachine.execute
    (WordHashCommonBackendActions.atom dataWidth (.literal destination (word (width (layout dataWidth budget)) value)))
    (backend dataWidth logical)).1

def test (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (WordHashCommonMetadataMachine.State (layout dataWidth budget) × Bool) × Nat :=
  let loaded:=write dataWidth .next 0 physical
  let staged:=WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
    (ordinary .tag) (ordinary .next))) loaded.1
  ((staged.1,WordHashCommonPrimitive.compare .equal (staged.1.core.registers .y) (staged.1.core.registers .z)),loaded.2+staged.2+1)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem write_ready (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (value : Nat)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (write dataWidth destination value physical).1.core.memory (afterWrite dataWidth destination value logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (afterWrite dataWidth destination value logical)) reference ∧
    Cache dataWidth (backend dataWidth (afterWrite dataWidth destination value logical)) ∧
    (write dataWidth destination value physical).2≤8 := by
  have safe : WordHashCommonBackendCPUProgram.Safe (WordHashCommonBackendCPUMetadata.translate
      (.core (.atom (.literal destination (word (width (layout dataWidth budget)) value))))) logical := True.intro
  have actual:=WordHashCommonBackendCPUTarget.core_correct_cost dataWidth _ physical logical represented safe
  refine ⟨actual.1,?_,?_,?_⟩
  · rw [afterWrite,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact WordHashCommonBackendCore.snapshot_core reference original rfl
  · rw [afterWrite,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact WordHashCommonBackendSnapshot.transport_cache cache rfl
  · exact actual.2

theorem write_register (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (value : Nat)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    (backend dataWidth (afterWrite dataWidth destination value logical)).machine.core.registers destination=
      word (width (layout dataWidth budget)) value := by
  simp only [afterWrite,WordHashCommonBackendCPUSetupLowering.backend_lift,WordHashCommonBackendActions.atom,
    WordHashCommonBackendMachine.execute,WordHashCommonMetadataMachine.execute,WordHashCommonPrimitive.execute,
    WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,ite_true]

theorem test_ready (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (test dataWidth physical).1.1.core.memory (afterWrite dataWidth .next 0 logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (afterWrite dataWidth .next 0 logical)) reference ∧
    Cache dataWidth (backend dataWidth (afterWrite dataWidth .next 0 logical)) ∧
    (test dataWidth physical).1.2=decide (((backend dataWidth logical).machine.core.registers .tag).val=0) ∧
    (test dataWidth physical).2≤13 := by
  have loaded:=write_ready dataWidth .next 0 physical logical represented reference original cache
  have staged:=WordHashCommonBackendCPUTarget.branch_prefix dataWidth .equal .tag .next
    (write dataWidth .next 0 physical).1 (afterWrite dataWidth .next 0 logical) loaded.1
  have bank : Rep dataWidth (test dataWidth physical).1.1.core.memory (afterWrite dataWidth .next 0 logical) := by
    dsimp only [test]
    rw [staged.1]
    exact loaded.1
  refine ⟨bank,loaded.2.1,loaded.2.2.1,?_,?_⟩
  · change WordHashCommonPrimitive.compare .equal _ _=_
    rw [staged.2.2]
    exact WordHashCommonBackendLookupControl.test_flag dataWidth (backend dataWidth logical)
  · change (write dataWidth .next 0 physical).2+_+1≤13
    rw [staged.2.1]
    have scalar (n : Nat) (hn : n≤8) : n+4+1≤13 := by omega
    exact scalar _ loaded.2.2.2

end DynamicLexBFS.WordHashCommonBackendCPUControlLiteral
