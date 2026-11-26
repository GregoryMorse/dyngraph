module
public import WordHashCommonBackendCPUFrameLeaves

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFieldBump
open WordHashLookupPacket (word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary)
open WordHashCommonBackendCPUInstructions (Rep)

def code (dataWidth : Nat) (up : Bool) (destination : WordHashCommonBackendMachine.Field) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (.instruction (.move (ordinary .x) (register (.extra destination))))
    (.sequence (WordHashCommonBackendCPUMetadata.translate (.core (.atom (.literal .z (word (width (layout dataWidth budget)) 1)))))
      (.sequence (WordHashCommonBackendCPUMetadata.translate (.core (.atom (.binary (if up then .add else .subtract) .x .x .z))))
        (.sequence (WordHashCommonBackendCPUMetadata.translate (.readMask .z))
          (.sequence (WordHashCommonBackendCPUMetadata.translate (.core (.atom (.binary .bitAnd .x .x .z))))
            (.instruction (.move (register (.extra destination)) (ordinary .x)))))))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem lowered (dataWidth : Nat) (up : Bool) (destination : WordHashCommonBackendMachine.Field) :
    WordHashCommonBackendCPUSetupLowering.Lowered dataWidth (WordHashCommonBackendActions.bump dataWidth up destination)
      (code dataWidth up destination) :=
  .sequence (.read destination .x) (.sequence (.core _) (.sequence (.core _) (.sequence (.core _) (.sequence (.core _) (.capture destination .x)))))

theorem safe (dataWidth : Nat) (up : Bool) (destination : WordHashCommonBackendMachine.Field) (logical : State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth up destination) logical :=
  ⟨True.intro,True.intro,True.intro,True.intro,True.intro,True.intro⟩

theorem count (dataWidth : Nat) (up : Bool) (destination : WordHashCommonBackendMachine.Field)
    (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (code dataWidth up destination)) physical).2.length=
      if up then 29 else 30 := by
  cases up with
  | true => rfl
  | false =>
    simp only [code,WordHashCommonBackendCPUProgram.compile,WordHashCommonBackendCPUMetadata.translate,
      WordHashCommonBackendCPUPrimitive.translate,WordHashCommonBackendCPUPrimitive.atom,
      WordHashCommonBackendCPUInstructions.program,WordHashCommonPrimitive.block,WordHashCommonPrimitive.execute,
      List.length_append,List.length_nil,WordHashCommonPrimitive.events_length,WordHashCommonPrimitive.atomBound,
      Bool.false_eq_true,ite_false]

theorem correct_cost (dataWidth : Nat) (up : Bool) (destination : WordHashCommonBackendMachine.Field)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : State dataWidth)
    (bank : Rep dataWidth physical.core.memory logical) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendActions.bump dataWidth up destination)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.bump dataWidth up destination) (backend dataWidth logical)).1) ∧
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
        (WordHashCommonBackendActions.bump dataWidth up destination)) physical).2=(if up then 29 else 30) := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth up destination) physical logical bank (safe dataWidth up destination logical)
  refine ⟨actual.1,?_⟩
  rw [WordHashCommonBackendCPUSetupLowering.execution dataWidth (lowered dataWidth up destination)]
  exact count dataWidth up destination physical.core

theorem stable (dataWidth : Nat) (up : Bool) (destination : WordHashCommonBackendMachine.Field) (logical : State dataWidth) :
    WordHashCommonBackendCPUUnlinkLeaves.Stable dataWidth logical
      (lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.bump dataWidth up destination) (backend dataWidth logical)).1) := rfl

end DynamicLexBFS.WordHashCommonBackendCPUFieldBump
