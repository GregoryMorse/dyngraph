module
public import WordHashPhysicalAdmission

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalStep
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)

-- Only returned words enter the registers. The existing shared RAM is retained.
def output {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (frame : Frame width) (physical : State width) : State width :=
  WordHashPhysicalCaller.ingress
    (WordHashMaterializedSetup.source limit frame physical.store.heap scratch (word width 0) raw (word width 0))
    WordHashCallerIngress.returnProgram physical

theorem output_refines {width : Nat} (base capacity : Nat) (limit : Word width) (scratch : Packet width) (raw : Word width)
    (expected : WordHashErasedResidentCore.Outcome width) (frame : Frame width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) (hf : frame=expected.frame) :
    Rep base capacity (WordHashInteriorStepCost.outputRaw limit scratch raw expected stack) (output limit scratch raw frame physical) := by
  have hr:=WordHashPhysicalCaller.ingress_refines base capacity (WordHashInteriorStep.outputSource limit scratch raw expected)
    WordHashCallerIngress.returnProgram stack physical h
  unfold output
  rw [hf]
  change Rep base capacity (WordHashInteriorStepCost.outputRaw limit scratch raw expected stack)
    (WordHashPhysicalCaller.ingress {WordHashInteriorStep.outputSource limit scratch raw expected with heap:=physical.store.heap}
      WordHashCallerIngress.returnProgram physical)
  rw [WordHashPhysicalCaller.ingress_source_heap_unused]
  exact hr

theorem output_retains_ram {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (frame : Frame width) (physical : State width) : (output limit scratch raw frame physical).store.heap=physical.store.heap :=
  WordHashPhysicalCaller.ingress_retains_physical_ram _ _ _

def finish {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (frame : Frame width) (physical : State width) : State width :=
  WordHashPhysicalCaller.raw WordHashCallerIR.commitCode (output limit scratch raw frame physical)

theorem finish_refines {width : Nat} (base capacity : Nat) (limit : Word width) (scratch : Packet width) (raw : Word width)
    (expected : WordHashErasedResidentCore.Outcome width) (frame : Frame width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) (hf : frame=expected.frame) :
    Rep base capacity (WordHashInteriorStepCost.finishRaw limit scratch raw expected stack) (finish limit scratch raw frame physical) :=
  WordHashPhysicalCaller.raw_refines base capacity WordHashCallerIR.commitCode _ _
    (output_refines base capacity limit scratch raw expected frame stack physical h hf)

theorem finish_retains_ram {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (frame : Frame width) (physical : State width) : (finish limit scratch raw frame physical).store.heap=physical.store.heap := by
  unfold finish WordHashPhysicalCaller.raw
  simp only [WordHashCompiledDispatch.caller_erasure]
  rw [WordHashPhysicalCaller.run_heap,output_retains_ram]

def publish {width : Nat} (physical : State width) (accepted : Bool) : WordHashPhysicalCore.Outcome width :=
  ⟨physical,(WordHashFlatABI.view physical.store).frame,accepted⟩

theorem publish_refines {width : Nat} (base capacity : Nat) (stack : StackState width) (physical : State width)
    (left right : Bool) (h : Rep base capacity stack physical) (ha : right=left) :
    WordHashPhysicalCore.ResultRep base capacity (stack,WordHashInteriorStepCost.outcome stack left) (publish physical right) :=
  ⟨h,WordHashPhysicalErase.frame_equal base capacity stack physical h,ha,h.heap⟩

def dispatch {width : Nat} (base : Nat) (limit : Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (prepared : WordHashPhysicalLifecycle.Ready width) : WordHashPhysicalCore.Outcome width :=
  match prepared.next with
  | none => publish (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode prepared.core) false
  | some next =>
    let called:=WordHashPhysicalStepEntry.protectedCore base limit next scratch edit prepared.core
    publish (finish limit scratch raw called.frame called.core) called.accepted

def execute {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (physical : State width) : WordHashPhysicalCore.Outcome width :=
  dispatch base limit scratch edit raw (WordHashPhysicalLifecycle.front base limit frame scratch raw physical)

theorem execute_dispatch_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (heap : Word width → Word width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (limits : WordHashPhysicalAdmission.Limits limit frame)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    WordHashPhysicalCore.ResultRep base capacity
      (WordHashPhysicalLifecycle.dispatchRaw limit heap scratch edit raw (WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack))
      (execute base limit frame scratch edit raw physical) := by
  have hr:=WordHashPhysicalLifecycle.front_refines base capacity limit frame heap scratch raw stack physical h hm geo.fits (by omega)
  have hh:=WordHashPhysicalAdmission.front_heap limit heap frame scratch raw stack
  have had : ∀ next,(WordHashPhysicalLifecycle.front base limit frame scratch raw physical).next=some next →
      WordHashPhysicalCore.Geometry base capacity limit next ∧
        WordHashPhysicalStepEntry.Budget capacity (WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack).core.words next := by
    intro next hn
    have hb:=WordHashPhysicalAdmission.front_admits_core base capacity limit heap frame next scratch raw stack physical h hm geo limits hs hn
    exact ⟨hb.1,hb.2.1⟩
  unfold execute
  generalize el : WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack=expected at hr hh had ⊢
  generalize ep : WordHashPhysicalLifecycle.front base limit frame scratch raw physical=actual at hr had ⊢
  unfold dispatch WordHashPhysicalLifecycle.dispatchRaw
  rw [hr.2]
  cases hn : expected.next with
  | none =>
    exact publish_refines base capacity _ _ false false
      (WordHashPhysicalCaller.raw_refines base capacity WordHashCallerIR.restoreCode expected.core actual.core hr.1) rfl
  | some next =>
    have hb:=had next (hr.2.trans hn)
    have hc:=WordHashPhysicalStepEntry.protected_core_refines base capacity limit next heap scratch edit expected.core actual.core hr.1
      (by intro a _;exact congrArg (fun memory=>memory a) hh) hb.1 hb.2
    have hf:=finish_refines base capacity limit scratch raw _ _ _ _ hc.stack hc.frame
    exact publish_refines base capacity _ _ _ _ hf hc.accepted

theorem execute_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (heap : Word width → Word width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (limits : WordHashPhysicalAdmission.Limits limit frame)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    WordHashPhysicalCore.ResultRep base capacity (WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack)
      (execute base limit frame scratch edit raw physical) := by
  rw [WordHashPhysicalLifecycle.step_front_factor]
  exact execute_dispatch_refines base capacity limit frame heap scratch edit raw stack physical h hm geo limits hs

theorem execute_returns_sp {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (heap : Word width → Word width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (limits : WordHashPhysicalAdmission.Limits limit frame)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (execute base limit frame scratch edit raw physical).core.sp=physical.sp := by
  have hr:=execute_refines base capacity limit frame heap scratch edit raw stack physical h hm geo limits hs
  apply Fin.ext
  rw [hr.stack.height,WordHashInteriorStepCost.execute_words,h.height]

theorem execute_preserves_saved_prefix {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (heap : Word width → Word width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (limits : WordHashPhysicalAdmission.Limits limit frame)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    WordHashPhysicalStack.StackRep base stack.words (execute base limit frame scratch edit raw physical).core.store.heap := by
  have hr:=execute_refines base capacity limit frame heap scratch edit raw stack physical h hm geo limits hs
  have hw:=WordHashInteriorStepCost.execute_words limit frame heap scratch edit raw stack
  generalize he : WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack=expected at hr hw
  generalize ha : execute base limit frame scratch edit raw physical=actual at hr
  have hp:=hr.stack.stack
  rw [hw] at hp
  exact hp

theorem execute_agrees {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (heap : Word width → Word width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (limits : WordHashPhysicalAdmission.Limits limit frame)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let expected:=WordHashInteriorStep.execute limit frame heap scratch edit raw
    let actual:=execute base limit frame scratch edit raw physical
    actual.frame=expected.frame ∧ actual.accepted=expected.accepted ∧
      ∀ a,WordHashPhysicalStack.outside base capacity a → actual.core.store.heap a=expected.heap a := by
  have hr:=execute_refines base capacity limit frame heap scratch edit raw stack physical h hm geo limits hs
  have hb : 1+7*limit.val<2^width := by have hp:=geo.pastBanks;have hf:=geo.fits;omega
  have he:=WordHashInteriorStepCost.execute_result limit frame heap scratch edit raw stack geo.literals hb
  exact ⟨hr.frame.trans (congrArg WordHashErasedResidentCore.Outcome.frame he),
    hr.accepted.trans (congrArg WordHashErasedResidentCore.Outcome.accepted he),
    fun a ha=>(hr.heap a ha).trans (congrArg (fun out=>out.heap a) he)⟩

end DynamicLexBFS.WordHashPhysicalStep
