module
public import WordHashCommonBackendCPUInitialCaptureCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitialCapture
open WordHashCommonROMLayout (layout budget)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def raw (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) :=
  {state.val with core:=WordHashCommonPrimitive.run (WordHashCommonBackendCPUProgram.compile
    (WordHashCommonBackendCPUInitialCaptureCode.code dataWidth)) state.val.core}

def profile (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) × Nat :=
  let actual:=WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile
    (WordHashCommonBackendCPUInitialCaptureCode.code dataWidth)) state.val.core
  ({state.val with core:=actual.1},actual.2.length)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendOwnedFrameCapture.run WordHashCommonBackendCPUInitialCaptureCode.code

theorem profile_correct_cost (dataWidth : Nat) (state : Live dataWidth) (view : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) physical) (cache : Cache dataWidth (backend dataWidth view)) :
    let following:=(WordHashCommonBackendOwnedFrameCapture.run dataWidth view).1
    Rep dataWidth (profile dataWidth state).1.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) physical ∧
      Cache dataWidth (backend dataWidth following) ∧ (profile dataWidth state).2≤840 := by
  have effects:=WordHashCommonBackendCPUInitialCaptureCode.effect_cost dataWidth view
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (WordHashCommonBackendCPUInitialCaptureCode.code dataWidth)
    state.val.core view bank (WordHashCommonBackendCPUInitialCaptureCode.safe dataWidth view physical core cache)
  rw [effects.1] at actual
  have current:=WordHashCommonBackendOwnedCaller.copies_current dataWidth WordHashCommonBackendOwnedFrameCapture.sources
    (WordHashCommonBackendCPUInitialInputCode.lift dataWidth view
      (WordHashCommonBackendIncomingBuild.profile dataWidth WordHashCommonBackendOwnedFrameCapture.sources view.current.control.bank.bank).1)
  have incoming:=WordHashCommonBackendIncomingBuild.profile_refines dataWidth WordHashCommonBackendOwnedFrameCapture.sources
    view.current.control.bank.bank physical core cache
  have followingCore : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (WordHashCommonBackendOwnedFrameCapture.run dataWidth view).1) physical := by
    unfold WordHashCommonBackendOwnedFrameCapture.run
    change WordHashCommonBackendCore.CoreRep dataWidth
      (WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendOwnedFrameCapture.sources
        (WordHashCommonBackendCPUInitialInputCode.lift dataWidth view
          (WordHashCommonBackendIncomingBuild.profile dataWidth WordHashCommonBackendOwnedFrameCapture.sources view.current.control.bank.bank).1)).1.current.control.bank.bank.backend physical
    rw [current]
    exact incoming.1
  have followingCache : Cache dataWidth (backend dataWidth (WordHashCommonBackendOwnedFrameCapture.run dataWidth view).1) := by
    unfold WordHashCommonBackendOwnedFrameCapture.run
    change Cache dataWidth
      (WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendOwnedFrameCapture.sources
        (WordHashCommonBackendCPUInitialInputCode.lift dataWidth view
          (WordHashCommonBackendIncomingBuild.profile dataWidth WordHashCommonBackendOwnedFrameCapture.sources view.current.control.bank.bank).1)).1.current.control.bank.bank.backend
    rw [current]
    exact incoming.2.1
  have count : (WordHashCommonBackendOwnedFrameCapture.run dataWidth view).2≤105 := by
    unfold WordHashCommonBackendOwnedFrameCapture.run
    change (WordHashCommonBackendIncomingBuild.profile dataWidth WordHashCommonBackendOwnedFrameCapture.sources view.current.control.bank.bank).2+
      (WordHashCommonBackendOwnedCaller.copies dataWidth WordHashCommonBackendOwnedFrameCapture.sources _).2≤105
    rw [WordHashCommonBackendOwnedCaller.copies_count,WordHashCommonBackendOwnedFrameCapture.sources_length]
    have bounded:=incoming.2.2.2
    rw [WordHashCommonBackendOwnedFrameCapture.sources_length] at bounded
    omega
  have bounded:=Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 (Nat.le_trans effects.2 count))
  have scalar (count : Nat) (h : count≤8*105) : count≤840 := by as_aux_lemma => omega
  exact ⟨actual.1,followingCore,followingCache,scalar _ bounded⟩

theorem erasure (dataWidth : Nat) (state : Live dataWidth) : (profile dataWidth state).1=raw dataWidth state := by
  simp only [profile,raw,WordHashCommonPrimitive.execute_erasure]

theorem ready (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth state) := by
  obtain ⟨view,physical,bank,core,cache⟩:=state.property
  have actual:=profile_correct_cost dataWidth state view physical bank core cache
  rw [erasure] at actual
  exact ⟨(WordHashCommonBackendOwnedFrameCapture.run dataWidth view).1,physical,actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth := ⟨raw dataWidth state,ready dataWidth state⟩

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view))
    (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth state) (WordHashCommonBackendOwnedFrameCapture.output input physical.core) physical ∧
      (profile dataWidth state).2≤840 := by
  have actual:=profile_correct_cost dataWidth state view physical.core bank control.1 cache
  rw [erasure] at actual
  have specification:=WordHashCommonBackendOwnedFrameCapture.run_correct_cost dataWidth view input physical.core control.1 cache owned
  have followingControl : WordHashCommonBackendControlState.Rep (WordHashCommonBackendOwnedFrameCapture.run dataWidth view).1.current.control physical := by
    refine ⟨actual.2.1,?_⟩
    intro counter
    rw [WordHashCommonBackendCPUInitialCaptureCode.counters_same]
    exact control.2 counter
  exact ⟨⟨(WordHashCommonBackendOwnedFrameCapture.run dataWidth view).1,actual.1,followingControl,actual.2.2.1,specification.2.2.1⟩,actual.2.2.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _
    (correct_cost dataWidth state view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUInitialCapture
