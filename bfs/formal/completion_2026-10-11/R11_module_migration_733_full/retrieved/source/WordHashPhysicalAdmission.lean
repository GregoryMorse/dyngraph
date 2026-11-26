module
public import WordHashPhysicalLifecycle

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalAdmission
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)
open WordHashWordProgram (Context)

structure Limits {width : Nat} (limit : Word width) (frame : Frame width) : Prop where
  oldCapacity : frame.oldCapacity.val≤limit.val
  newCapacity : frame.newCapacity.val≤limit.val
  count : frame.count.val≤limit.val
  otherCount : frame.tag.val=1 → frame.otherCount.val≤limit.val

theorem normalize_limits {width : Nat} (limit : Word width) (frame : Frame width) (h : Limits limit frame) :
    Limits limit (WordHashFlatNormalize.normalize frame) := by
  unfold WordHashFlatNormalize.normalize
  split
  · rename_i ht
    refine ⟨h.newCapacity,?_,h.otherCount ht.1,?_⟩
    · change (word width 0).val≤limit.val
      rw [word_value width 0 (Nat.two_pow_pos width)];exact Nat.zero_le _
    · intro impossible
      change (word width 0).val=1 at impossible
      rw [word_value width 0 (Nat.two_pow_pos width)] at impossible
      contradiction
  · exact h

theorem enter_limits {width : Nat} (limit : Word width) (frame : Frame width) (context : Context width)
    (h : Limits limit frame) (hc : context.start.val≤limit.val) :
    Limits limit (WordHashErasedResidentIR.run context WordHashResidentLifecycle.enterCode frame) := by
  refine ⟨h.oldCapacity,hc,h.count,?_⟩
  intro _
  change (word width 0).val≤limit.val
  rw [word_value width 0 (Nat.two_pow_pos width)];exact Nat.zero_le _

theorem entered_limits {width : Nat} (limit : Word width) (frame : Frame width) (context : Context width)
    (h : Limits limit frame) (hc : context.start.val≤limit.val) (hw : 0<width) :
    Limits limit (WordHashErasedResidentIR.run context WordHashInteriorPreparation.enteredCode frame) := by
  change Limits limit (WordHashErasedResidentIR.run context WordHashResidentLifecycle.normalizeCode
    (WordHashErasedResidentIR.run context WordHashResidentLifecycle.enterCode frame))
  rw [WordHashErasedResidentIR.run_erasure,WordHashResidentLifecycle.normalize_output hw]
  exact normalize_limits limit _ (enter_limits limit frame context h hc)

theorem reservation_bound {width : Nat} (limit requested : Word width) (frame : Frame width) (context : Context width)
    (h : WordHashInteriorPreparation.reservationDecision limit requested frame=some context) : context.start.val≤limit.val := by
  unfold WordHashInteriorPreparation.reservationDecision at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h;dsimp only;omega
      · split at h <;> cases h <;> dsimp only <;> omega
  · cases h

theorem finish_limits {width : Nat} (limit : Word width) (frame output : Frame width) (supply selected : Option (Word width))
    (h : Limits limit frame) (ho : WordHashInteriorPreparation.finishDecision limit frame supply selected=some output)
    (hw : 0<width) : Limits limit output := by
  cases selected with
  | none => cases ho;exact h
  | some destination => cases supply with
    | none => cases ho
    | some requested =>
      simp only [WordHashInteriorPreparation.finishDecision] at ho
      split at ho
      · cases hr : WordHashInteriorPreparation.reservationDecision limit requested frame with
        | none => rw [hr] at ho;cases ho
        | some context =>
          rw [hr] at ho
          cases ho
          exact entered_limits limit frame context h (reservation_bound limit requested frame context hr) hw
      · cases ho

theorem preparation_limits {width : Nat} (limit : Word width) (heap : Word width → Word width) (frame output : Frame width)
    (supply : Option (Word width)) (stack : StackState width) (h : Limits limit frame)
    (ho : (WordHashInteriorPreparation.raw limit heap frame supply stack).2=some output) (hw : 0<width) : Limits limit output := by
  unfold WordHashInteriorPreparation.raw at ho
  dsimp only at ho
  generalize es : WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) stack=saved at ho
  change (WordHashInteriorPreparation.innerRaw limit frame supply saved).2=some output at ho
  have hn : (WordHashInteriorFrame.normalizeRaw frame saved).2=WordHashFlatNormalize.normalize frame := by
    rw [WordHashInteriorFrame.normalize_result,WordHashErasedResidentIR.run_erasure,WordHashResidentLifecycle.normalize_output hw]
  have hf : WordHashInteriorPreparation.frame (WordHashInteriorFrame.normalizeRaw frame saved).1=(WordHashInteriorFrame.normalizeRaw frame saved).2 := rfl
  unfold WordHashInteriorPreparation.innerRaw at ho
  dsimp only at ho
  generalize en : WordHashInteriorFrame.normalizeRaw frame saved=normalized at ho hn hf
  have hl : Limits limit normalized.2 := by rw [hn];exact normalize_limits limit frame h
  split at ho
  · cases ho;exact hl
  · rw [WordHashInteriorPreparation.finish_result] at ho
    apply finish_limits limit _ output supply _ _ ho hw
    rw [WordHashInteriorPreparation.target_frame,hf]
    exact hl

theorem metadata_limits {width : Nat} (limit : Word width) (frame : Frame width) (context : Context width) (lane : Bool)
    (h : Limits limit frame) : Limits limit (WordHashErasedResidentIR.run context (WordHashResidentLifecycle.metadataCode lane) frame) := by
  cases lane <;> exact ⟨h.oldCapacity,h.newCapacity,h.count,h.otherCount⟩

theorem install_limits {width : Nat} (limit : Word width) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width))
    (creation : Option Bool) (stack : StackState width) (h : Limits limit frame) :
    Limits limit (WordHashInteriorLifecycle.installRaw frame made creation stack).2 := by
  rw [WordHashInteriorLifecycle.install_result]
  cases creation with
  | none => cases made <;> exact h
  | some lane => cases made with
    | none => exact h
    | some pair => exact metadata_limits limit frame _ lane h

theorem ready_limits {width : Nat} (limit : Word width) (heap : Word width → Word width) (made : Option (WordHashResidentProducer.Made width))
    (stack : StackState width) (output : Frame width) (h : Limits limit (WordHashFlatABI.view stack.store).frame)
    (ho : (WordHashPhysicalLifecycle.readyRaw limit heap made stack).next=some output) (hw : 0<width) : Limits limit output := by
  unfold WordHashPhysicalLifecycle.readyRaw at ho
  dsimp only at ho
  generalize ep : WordHashInteriorPreparation.raw limit heap (WordHashFlatABI.view stack.store).frame (made.map Prod.snd) stack=prepared at ho
  generalize en : WordHashInteriorKernelCost.callerRaw WordHashCallerIR.normalizeCode prepared.1=normalized at ho
  generalize eb : WordHashInteriorLifecycle.birthRaw (WordHashFlatABI.view normalized.store).frame prepared.2 normalized=born at ho
  cases hc : prepared.2 with
  | none => simp only [hc] at ho;cases ho
  | some next =>
    have hp : Limits limit next := preparation_limits limit heap _ next (made.map Prod.snd) stack h ((congrArg Prod.snd ep).trans hc) hw
    simp only [hc] at ho
    cases ho
    exact install_limits limit next made born.2 born.1 hp

theorem front_limits {width : Nat} (limit : Word width) (heap : Word width → Word width) (frame output : Frame width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) (h : Limits limit frame)
    (ho : (WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack).next=some output) (hw : 0<width) : Limits limit output := by
  have hf : (WordHashFlatABI.view (WordHashPhysicalProducer.startRaw limit frame heap scratch raw stack).1.store).frame=frame := by
    unfold WordHashPhysicalProducer.startRaw
    rw [WordHashInteriorProducer.produce_store]
    exact WordHashInteriorStepCost.saved_frame limit frame heap scratch raw stack
  unfold WordHashPhysicalLifecycle.frontRaw at ho
  generalize es : WordHashPhysicalProducer.startRaw limit frame heap scratch raw stack=started at ho hf
  exact ready_limits limit heap started.2 started.1 output (by rw [hf];exact h) ho hw

theorem ready_heap {width : Nat} (limit : Word width) (heap : Word width → Word width) (made : Option (WordHashResidentProducer.Made width))
    (stack : StackState width) : (WordHashPhysicalLifecycle.readyRaw limit heap made stack).core.store.heap=stack.store.heap := by
  unfold WordHashPhysicalLifecycle.readyRaw
  dsimp only
  split
  · rw [WordHashInteriorLifecycle.birth_store,WordHashInteriorStepCost.caller_store,WordHashPhysicalCaller.run_heap,WordHashInteriorPreparation.store]
  · rw [WordHashInteriorLifecycle.install_store,WordHashInteriorLifecycle.birth_store,WordHashInteriorStepCost.caller_store,WordHashPhysicalCaller.run_heap,WordHashInteriorPreparation.store]

theorem front_heap {width : Nat} (limit : Word width) (heap : Word width → Word width) (frame : Frame width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) :
    (WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack).core.store.heap=heap := by
  unfold WordHashPhysicalLifecycle.frontRaw
  rw [ready_heap]
  unfold WordHashPhysicalProducer.startRaw
  rw [WordHashInteriorProducer.produce_store,WordHashInteriorStepCost.caller_store,WordHashPhysicalCaller.run_heap]
  unfold WordHashInteriorStepCost.enterRaw
  rw [WordHashCallerIngress.heap_output]

theorem front_admits_core {width : Nat} (base capacity : Nat) (limit : Word width) (heap : Word width → Word width) (frame next : Frame width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) (physical : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (limits : Limits limit frame)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity)
    (ho : (WordHashPhysicalLifecycle.front base limit frame scratch raw physical).next=some next) :
    WordHashPhysicalCore.Geometry base capacity limit next ∧
      WordHashPhysicalStepEntry.Budget capacity (WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack).core.words next ∧
      (WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack).core.store.heap=heap := by
  have hr:=WordHashPhysicalLifecycle.front_refines base capacity limit frame heap scratch raw stack physical h hm geo.fits (by omega)
  have hw : 0<width := by have hh:=geo.literals;cases width <;> simp_all
  have hl:=front_limits limit heap frame next scratch raw stack limits (hr.2.symm.trans ho) hw
  refine ⟨⟨geo.fits,geo.pastBanks,geo.literals,hl.oldCapacity,hl.newCapacity⟩,?_,front_heap limit heap frame scratch raw stack⟩
  unfold WordHashPhysicalLifecycle.frontRaw
  rw [WordHashPhysicalLifecycle.ready_words,WordHashPhysicalProducer.start_words]
  constructor
  · have hc:=hl.count;omega
  · intro active;have hc:=hl.otherCount active;omega

end DynamicLexBFS.WordHashPhysicalAdmission
