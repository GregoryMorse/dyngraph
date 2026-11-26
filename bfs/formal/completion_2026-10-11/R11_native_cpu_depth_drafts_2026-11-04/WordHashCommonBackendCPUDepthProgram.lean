module
public import WordHashCommonBackendCPUDepthFields

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUDepthProgram
open WordHashLookupPacket (word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (project lift readCode captureCode)

def code (dataWidth : Nat) (up : Bool) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (readCode dataWidth .x)
    (.sequence (WordHashCommonBackendCPUMetadata.translate (.core (.atom (.literal .z (word (width (layout dataWidth budget)) 1)))))
      (.sequence (WordHashCommonBackendCPUMetadata.translate (.core (.atom (.binary (if up then .add else .subtract) .x .x .z))))
        (.sequence (WordHashCommonBackendCPUMetadata.translate (.readMask .z))
          (.sequence (WordHashCommonBackendCPUMetadata.translate (.core (.atom (.binary .bitAnd .x .x .z))))
            (captureCode dataWidth .x)))))

def after (dataWidth : Nat) (up : Bool) (logical : State dataWidth) : State dataWidth :=
  lift dataWidth logical (WordHashCommonBackendDepth.execute (WordHashCommonBackendDepth.bump dataWidth up) (project dataWidth logical)).1

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem effects (dataWidth : Nat) (up : Bool) (logical : State dataWidth) :
    (WordHashCommonBackendCPUProgram.logical (code dataWidth up) logical).1=after dataWidth up logical := by
  cases up <;> rfl

theorem safe (dataWidth : Nat) (up : Bool) (logical : State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth up) logical :=
  ⟨True.intro,True.intro,True.intro,True.intro,True.intro,True.intro⟩

theorem logical_count (dataWidth : Nat) (up : Bool) (logical : State dataWidth) :
    (WordHashCommonBackendCPUProgram.logical (code dataWidth up) logical).2=6 := rfl

theorem count (dataWidth : Nat) (up : Bool) (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (code dataWidth up)) physical).2.length=
      if up then 29 else 30 := by
  cases up with
  | true => rfl
  | false =>
    simp only [code,readCode,captureCode,WordHashCommonBackendCPUProgram.compile,
      WordHashCommonBackendCPUMetadata.translate,WordHashCommonBackendCPUPrimitive.translate,
      WordHashCommonBackendCPUPrimitive.atom,WordHashCommonBackendCPUInstructions.program,
      WordHashCommonPrimitive.block,WordHashCommonPrimitive.execute,List.length_append,List.length_nil,
      WordHashCommonPrimitive.events_length,WordHashCommonPrimitive.atomBound,Bool.false_eq_true,ite_false]

theorem bank_correct_cost (dataWidth : Nat) (up : Bool) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : State dataWidth) (bank : Rep dataWidth physical.core.memory logical) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth up))) physical).1.core.memory
      (after dataWidth up logical) ∧
    (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth up))) physical).2=(if up then 29 else 30) := by
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (code dataWidth up) physical.core logical bank (safe dataWidth up logical)
  rw [effects] at actual
  exact ⟨actual.1,count dataWidth up physical.core⟩

theorem core_cache (dataWidth : Nat) (up : Bool) (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth up logical)) reference ∧
      Cache dataWidth (backend dataWidth (after dataWidth up logical)) := by
  have snapshot:=WordHashCommonBackendDepth.bump_snapshot dataWidth up (project dataWidth logical)
  rw [after,WordHashCommonBackendCPUDepthFields.backend_lift]
  exact ⟨WordHashCommonBackendCore.snapshot_core reference core snapshot,
    WordHashCommonBackendSnapshot.transport_cache cache snapshot⟩

theorem frame (dataWidth : Nat) (up : Bool) (logical : State dataWidth) :
    WordHashCommonBackendCPUDepthFields.frame dataWidth (after dataWidth up logical)=WordHashCommonBackendCPUDepthFields.frame dataWidth logical :=
  WordHashCommonBackendCPUDepthFields.frame_lift _ _ _

theorem typed_after (dataWidth : Nat) (up : Bool) (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (depth : WordHashLookupPacket.Word dataWidth)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical))
    (typed : (project dataWidth logical).depth=WordHashCommonRAM.data (layout dataWidth budget) depth) :
    (project dataWidth (after dataWidth up logical)).depth=
      WordHashCommonRAM.data (layout dataWidth budget) (word dataWidth (if up then depth.val+1 else depth.val-1)) := by
  have actual:=WordHashCommonBackendDepth.bump_refines dataWidth up (project dataWidth logical) reference depth ⟨core,typed⟩ cache
  rw [after,WordHashCommonBackendCPUDepthFields.project_lift]
  exact actual.1.2

end DynamicLexBFS.WordHashCommonBackendCPUDepthProgram
