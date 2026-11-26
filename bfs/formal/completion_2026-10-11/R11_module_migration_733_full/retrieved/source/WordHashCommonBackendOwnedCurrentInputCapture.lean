module
public import WordHashCommonBackendOwnedFrameCapture
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCurrentInputCapture
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

attribute [local irreducible] WordHashCommonBackendIncomingBuild.profile WordHashCommonBackendOwnedCaller.copies

theorem run_counters (width : Nat) (state : State width) :
    (WordHashCommonBackendOwnedFrameCapture.run width state).1.current.control.counters=state.current.control.counters := by
  let fetched:=WordHashCommonBackendIncomingBuild.profile width WordHashCommonBackendOwnedFrameCapture.sources state.current.control.bank.bank
  let staged:=WordHashCommonBackendOwnedCaller.withIngress width state fetched
  have same:=WordHashCommonBackendOwnedCaller.copies_current width WordHashCommonBackendOwnedFrameCapture.sources staged.1
  change (WordHashCommonBackendOwnedCaller.copies width WordHashCommonBackendOwnedFrameCapture.sources staged.1).1.current.control.counters=state.current.control.counters
  rw [same]
  rfl

theorem run_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (WordHashCommonBackendOwnedFrameCapture.run width state).1.current.control physical ∧
    Cache width (WordHashCommonBackendOwnedFrameCapture.run width state).1.current.control.bank.bank.backend ∧
    OwnedRep (WordHashCommonBackendOwnedFrameCapture.run width state).1
      (WordHashCommonBackendOwnedFrameCapture.output input physical.core) ∧
    (WordHashCommonBackendOwnedFrameCapture.run width state).2≤105 := by
  have result:=WordHashCommonBackendOwnedFrameCapture.run_correct_cost width state input physical.core h.1 cache owned
  refine ⟨⟨result.1,?_⟩,result.2.1,result.2.2.1,result.2.2.2⟩
  intro counter
  exact (congrFun (run_counters width state) counter).trans (h.2 counter)

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) :
    Ready width (WordHashCommonBackendOwnedFrameCapture.run width state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width state input physical h cache owned
  exact ⟨result.2.1,WordHashCommonBackendOwnedFrameCapture.output input physical.core,physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCurrentInputCapture
