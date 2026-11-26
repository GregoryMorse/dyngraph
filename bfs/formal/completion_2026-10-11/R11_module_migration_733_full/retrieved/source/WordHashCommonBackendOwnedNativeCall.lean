module
public import WordHashCommonBackendOwnedNativeStepObservation
public import WordHashCommonBackendOwnedFrameRead
public import WordHashCommonBackendCoreUnique

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedNativeCall
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedCoreResult (Spec)
open WordHashCallerIngress (Input)

def join {S F : Type} (stepped : (S×Bool)×Nat) (copied : (S×F)×Nat) : (S×(F×Bool))×Nat :=
  ((copied.1.1,(copied.1.2,stepped.1.2)),stepped.2+copied.2+1)

theorem join_fields {S F : Type} (stepped : (S×Bool)×Nat) (copied : (S×F)×Nat) :
    (join stepped copied).1.1=copied.1.1 ∧ (join stepped copied).1.2.1=copied.1.2 ∧
    (join stepped copied).1.2.2=stepped.1.2 ∧ (join stepped copied).2=stepped.2+copied.2+1 := ⟨rfl,rfl,rfl,rfl⟩

def asStep {width : Nat} (actual : (State width×(Frame width×Bool))×Nat) : (State width×Bool)×Nat :=
  ((actual.1.1,actual.1.2.2),actual.2)

def run (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) : (State width×(Frame width×Bool))×Nat :=
  let stepped:=WordHashCommonBackendOwnedNativeStep.run width base limit frame scratch edit raw state ready hword
  join stepped (WordHashCommonBackendOwnedFrameRead.run width stepped.1.1)

def bound {width : Nat} (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedNativeStep.bound base limit frame scratch edit raw physical+348

attribute [local irreducible] WordHashCommonBackendOwnedNativeStep.run WordHashCommonBackendOwnedFrameRead.run

theorem reference_frame (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (physical : WordHashPhysicalControl.State width) :
    (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical).frame=
      (WordHashFlatABI.view (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical).core.store).frame := by
  unfold WordHashCommonBackendOwnedNativeStep.reference WordHashCommonBackendOwnedDispatch.reference
  dsimp only
  split <;> rfl

theorem read_correct (width : Nat) (stepped : (State width×Bool)×Nat) (ready : Ready width stepped.1.1)
    (expected : WordHashPhysicalCore.Outcome width) (input : Input width) (budget : Nat)
    (spec : Spec width stepped expected input budget)
    (published : expected.frame=(WordHashFlatABI.view expected.core.store).frame) :
    let actual:=join stepped (WordHashCommonBackendOwnedFrameRead.run width stepped.1.1)
    Spec width (asStep actual) expected input (budget+348) ∧ actual.1.2.1=expected.frame ∧ Ready width actual.1.1 := by
  obtain ⟨_,physical,h,_,same⟩:=WordHashCommonBackendCoreUnique.ready_for_core width stepped.1.1 expected.core ready spec.represented
  let copied:=WordHashCommonBackendOwnedFrameRead.run width stepped.1.1
  have result:=WordHashCommonBackendOwnedFrameRead.run_correct_cost width stepped.1.1 input physical h spec.cached spec.owned
  have core:=result.1.1
  rw [same] at core
  have frame:=result.2.2.2.1
  rw [same] at frame
  refine ⟨⟨core,result.2.1,result.2.2.1,spec.frame,spec.heap,spec.accepted,?_⟩,
    frame.trans published.symm,WordHashCommonBackendOwnedFrameRead.run_ready width stepped.1.1 ready⟩
  change stepped.2+copied.2+1≤budget+348
  have first:=spec.charged
  have last : copied.2≤347 := result.2.2.2.2
  omega

theorem run_fields (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    let stepped:=WordHashCommonBackendOwnedNativeStep.run width base limit frame scratch edit raw state ready hword
    let copied:=WordHashCommonBackendOwnedFrameRead.run width stepped.1.1
    (run width base limit frame scratch edit raw state ready hword).1.1=copied.1.1 ∧
    (run width base limit frame scratch edit raw state ready hword).1.2.1=copied.1.2 ∧
    (run width base limit frame scratch edit raw state ready hword).1.2.2=stepped.1.2 ∧
    (run width base limit frame scratch edit raw state ready hword).2=stepped.2+copied.2+1 :=
  join_fields _ _

theorem run_ready (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width base limit frame scratch edit raw state ready hword).1.1 := by
  have fields:=run_fields width base limit frame scratch edit raw state ready hword
  rw [fields.1]
  exact WordHashCommonBackendOwnedFrameRead.run_ready width _
    (WordHashCommonBackendOwnedNativeStep.run_ready width base limit frame scratch edit raw state ready hword)

theorem run_correct_cost (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    let actual:=run width base limit frame scratch edit raw state ready hword
    let expected:=WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical
    Spec width (asStep actual) expected (WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical)
      (bound base limit frame scratch edit raw physical) ∧ actual.1.2.1=expected.frame := by
  have stepped:=WordHashCommonBackendOwnedNativeStep.run_correct_cost width base limit frame scratch edit raw state ready hword input physical h cache owned
  have copied:=read_correct width _ (WordHashCommonBackendOwnedNativeStep.run_ready width base limit frame scratch edit raw state ready hword)
    _ _ _ stepped (reference_frame width base limit frame scratch edit raw physical)
  exact ⟨copied.1,copied.2.1⟩

theorem run_frame_actual (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
    (frame : Frame width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (heap : Word width→Word width) (stack : WordHashInteriorUnlinkCost.StackState width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit frame)
    (limits : WordHashPhysicalAdmission.Limits limit frame)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (run width base limit frame scratch edit raw state ready hword).1.2.1=
      (WordHashPhysicalStep.execute base.val limit frame scratch edit raw physical.core).frame := by
  have called:=run_correct_cost width base limit frame scratch edit raw state ready hword input physical h cache owned
  have stepped:=WordHashCommonBackendOwnedNativeStep.run_correct_cost width base limit frame scratch edit raw state ready hword input physical h cache owned
  have observed:=WordHashCommonBackendOwnedNativeStepObservation.run_observes_step width base capacity limit frame scratch edit raw state ready hword
    input physical h cache owned heap stack represented memory geometry limits space
  exact called.2.trans (stepped.frame.symm.trans observed.1)

end DynamicLexBFS.WordHashCommonBackendOwnedNativeCall
