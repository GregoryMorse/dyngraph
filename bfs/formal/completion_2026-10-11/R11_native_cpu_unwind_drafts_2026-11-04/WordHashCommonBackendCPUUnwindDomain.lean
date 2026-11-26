module
public import WordHashCommonBackendCPUResume

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnwindDomain
open WordHashLookupPacket (Word word)
open WordHashCommonBackendCPUDepthFields (Typed)

def Domain (dataWidth : Nat) (state : WordHashCommonBackendCPULookupRound.Live dataWidth) : Prop :=
  ∃ depth : Word dataWidth, Typed dataWidth state.val depth

abbrev Live (dataWidth : Nat) := {state : WordHashCommonBackendCPULookupRound.Live dataWidth // Domain dataWidth state}

def depthValue (dataWidth : Nat) (state : WordHashCommonBackendCPULookupRound.Live dataWidth) : Nat :=
  (state.val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth WordHashCommonBackendCPUDepthFields.register)).val

def measure (dataWidth : Nat) (state : Live dataWidth) : Nat := depthValue dataWidth state.val

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem value (dataWidth : Nat) (state : WordHashCommonBackendCPULookupRound.Live dataWidth) (depth : Word dataWidth)
    (typed : Typed dataWidth state.val depth) : depthValue dataWidth state=depth.val :=
  WordHashCommonBackendRepresentation.data_value_eq
    (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) _ _ typed

theorem initialized_ready (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPULookupRound.Live dataWidth) :
    Domain dataWidth (WordHashCommonBackendCPUUnlinkDescent.run dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state)) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=WordHashCommonBackendCPUUnlinkDescent.initialized_correct_cost dataWidth base state logical reference bank core cache
  exact ⟨(WordHashUnlinkMachine.descend base.val (word dataWidth 0) reference).2,actual.choose_spec.2.2.2.1⟩

def initialized (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPULookupRound.Live dataWidth) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUUnlinkDescent.run dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state),
    initialized_ready dataWidth base state⟩

theorem test_ready (dataWidth : Nat) (state : Live dataWidth) :
    Domain dataWidth (WordHashCommonBackendCPUDepthTest.run dataWidth state.val).1 := by
  obtain ⟨depth,typed⟩:=state.property
  obtain ⟨logical,reference,bank,core,cache⟩:=state.val.property
  exact ⟨depth,WordHashCommonBackendCPUDepthTest.typed dataWidth state.val logical reference depth bank core cache typed⟩

def test (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Bool :=
  (⟨(WordHashCommonBackendCPUDepthTest.run dataWidth state.val).1,test_ready dataWidth state⟩,
    (WordHashCommonBackendCPUDepthTest.run dataWidth state.val).2)

theorem test_observations (dataWidth : Nat) (state : Live dataWidth) :
    measure dataWidth (test dataWidth state).1=measure dataWidth state ∧
      (test dataWidth state).2=decide (measure dataWidth state=0) := by
  obtain ⟨depth,typed⟩:=state.property
  obtain ⟨logical,reference,bank,core,cache⟩:=state.val.property
  have actual:=WordHashCommonBackendCPUDepthTest.correct_cost dataWidth state.val logical reference bank core cache
  have transported:=WordHashCommonBackendCPUDepthTest.typed dataWidth state.val logical reference depth bank core cache typed
  exact ⟨(value dataWidth _ depth transported).trans (value dataWidth _ depth typed).symm,actual.2.2.2.2.1⟩

theorem down_ready (dataWidth : Nat) (state : Live dataWidth) :
    Domain dataWidth (WordHashCommonBackendCPUDepthRuntime.run dataWidth false state.val) := by
  obtain ⟨depth,typed⟩:=state.property
  obtain ⟨logical,reference,bank,core,cache⟩:=state.val.property
  exact ⟨word dataWidth (depth.val-1),WordHashCommonBackendCPUDepthRuntime.typed dataWidth false state.val logical reference depth bank core cache typed⟩

def down (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUDepthRuntime.run dataWidth false state.val,down_ready dataWidth state⟩

theorem down_measure (dataWidth : Nat) (state : Live dataWidth) :
    measure dataWidth (down dataWidth state)=measure dataWidth state-1 := by
  obtain ⟨depth,typed⟩:=state.property
  obtain ⟨logical,reference,bank,core,cache⟩:=state.val.property
  have transported:=WordHashCommonBackendCPUDepthRuntime.typed dataWidth false state.val logical reference depth bank core cache typed
  have following:=value dataWidth _ (word dataWidth (depth.val-1)) transported
  change depthValue dataWidth (WordHashCommonBackendCPUDepthRuntime.run dataWidth false state.val)=depthValue dataWidth state.val-1
  rw [following,value dataWidth _ depth typed,WordHashLookupPacket.word_value dataWidth _ (by have h:=depth.isLt;omega)]

theorem resume_ready (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    Domain dataWidth (WordHashCommonBackendCPUResume.run dataWidth base state.val) := by
  obtain ⟨depth,typed⟩:=state.property
  exact ⟨depth,WordHashCommonBackendCPUResume.typed dataWidth base state.val depth typed⟩

def resume (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUResume.run dataWidth base state.val,resume_ready dataWidth base state⟩

theorem resume_measure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    measure dataWidth (resume dataWidth base state)=measure dataWidth state := by
  obtain ⟨depth,typed⟩:=state.property
  exact (value dataWidth _ depth (WordHashCommonBackendCPUResume.typed dataWidth base state.val depth typed)).trans
    (value dataWidth _ depth typed).symm

end DynamicLexBFS.WordHashCommonBackendCPUUnwindDomain
