module
public import WordHashPhysicalInvariant

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalHistory
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)

-- Use the already proved Step interfaces during history induction.
attribute [local irreducible] WordHashInteriorStepCost.executeRaw WordHashPhysicalStep.execute

structure Layout {width : Nat} (base capacity : Nat) (limit : Word width) : Prop where
  fits : base+capacity<2^width
  pastBanks : 1+14*limit.val≤base
  literals : 14<2^width

theorem phase_word_fits {width : Nat} (base capacity : Nat) (limit : Word width)
    (layout : Layout base capacity limit) : 6<2^width := by
  have h:=layout.literals;omega

theorem stack_instruction_phase {width : Nat} (base capacity : Nat) (limit : Word width)
    (layout : Layout base capacity limit) (instruction : WordHashInteriorUnlinkCost.Instruction) (physical : State width) :
    WordHashPhysicalStack.execute base instruction physical=
      (WordHashStackPhase.run base instruction (word width 6) (WordHashStackPrimitive.initial physical)).core := by
  simp only [WordHashPhysicalStack.execute,WordHashStackPhase.execute,
    phase_word_fits base capacity limit layout,ite_true]

theorem stack_instruction_charge {width : Nat} (base capacity : Nat) (limit : Word width)
    (layout : Layout base capacity limit) (instruction : WordHashInteriorUnlinkCost.Instruction) (physical : State width) :
    (WordHashStackPhase.instructionProfile base instruction physical).2≤
      512*WordHashInteriorUnlinkCost.instructionBound instruction :=
  WordHashStackPhase.instruction_work_bound base instruction physical (phase_word_fits base capacity limit layout)

theorem stack_code_charge {width : Nat} (base capacity : Nat) (limit : Word width)
    (layout : Layout base capacity limit) (code : List WordHashInteriorUnlinkCost.Instruction) (physical : State width) :
    (WordHashStackPhase.runProfile base code physical).2≤512*WordHashInteriorUnlinkCost.bound code :=
  WordHashPhysicalStack.run_phase_work_bound base code physical (phase_word_fits base capacity limit layout)

theorem geometry {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (layout : Layout base capacity limit) (h : WordHashPhysicalInvariant.Sound limit frame heap) :
    WordHashPhysicalCore.Geometry base capacity limit frame := by
  have hl:=WordHashPhysicalInvariant.sound_limits limit frame heap h
  exact ⟨layout.fits,layout.pastBanks,layout.literals,hl.oldCapacity,hl.newCapacity⟩

structure Result (width : Nat) where
  core : State width
  frame : Frame width

structure ResultRep {width : Nat} (base capacity : Nat)
    (expected : StackState width × WordHashInteriorHistoryCost.Result width) (actual : Result width) : Prop where
  stack : Rep base capacity expected.1 actual.core
  frame : actual.frame=expected.2.frame
  heap : ∀ a,WordHashPhysicalStack.outside base capacity a → actual.core.store.heap a=expected.2.heap a

-- The initial frame is used on the empty history; every successor frame is
-- produced by the actual preceding physical update. No admission trace is input.
def run {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) :
    List (WordHashSeedProducerHistory.Input width) → State width → Result width
  | [],physical => ⟨physical,frame⟩
  | (edit,raw)::rest,physical =>
    let next:=WordHashPhysicalStep.execute base limit frame scratch edit raw physical
    run base limit next.frame scratch rest next.core

theorem run_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (sound : WordHashPhysicalInvariant.Sound limit frame heap) (layout : Layout base capacity limit)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    ResultRep base capacity (WordHashInteriorHistoryCost.runRaw limit frame heap scratch inputs stack)
      (run base limit frame scratch inputs physical) := by
  have hw : 0<width := by have hh:=layout.literals;cases width <;> simp_all
  have hb : 1+7*limit.val<2^width := by have hh:=layout.pastBanks;have hf:=layout.fits;omega
  induction inputs generalizing frame heap stack physical with
  | nil => exact ⟨h,rfl,fun a ha=>(h.heap a ha).trans (hm a ha)⟩
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hr:=WordHashPhysicalStep.execute_refines base capacity limit frame heap scratch edit raw stack physical h hm
      (geometry base capacity limit frame heap layout sound) (WordHashPhysicalInvariant.sound_limits limit frame heap sound) hs
    have hn:=WordHashPhysicalInvariant.step_sound hw limit frame heap scratch edit raw stack sound layout.literals hb
    have hs':=WordHashInteriorStepCost.execute_words limit frame heap scratch edit raw stack
    generalize el : WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack=expected at hr hn hs'
    generalize ep : WordHashPhysicalStep.execute base limit frame scratch edit raw physical=actual at hr
    have hm' : ∀ a,WordHashPhysicalStack.outside base capacity a → expected.1.store.heap a=expected.2.heap a :=
      fun a ha=>(hr.stack.heap a ha).symm.trans (hr.heap a ha)
    have ht:=ih expected.2.frame expected.2.heap expected.1 actual.core hr.stack hm' hn (by rw [hs'];exact hs)
    simp only [WordHashInteriorHistoryCost.runRaw,run,el,ep]
    rw [hr.frame]
    exact ht

theorem run_returns_sp {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (sound : WordHashPhysicalInvariant.Sound limit frame heap) (layout : Layout base capacity limit)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (run base limit frame scratch inputs physical).core.sp=physical.sp := by
  have hr:=run_refines base capacity limit frame heap scratch inputs stack physical h hm sound layout hs
  apply Fin.ext
  rw [hr.stack.height,WordHashInteriorHistoryCost.run_words,h.height]

theorem run_preserves_saved_prefix {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (sound : WordHashPhysicalInvariant.Sound limit frame heap) (layout : Layout base capacity limit)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    WordHashPhysicalStack.StackRep base stack.words (run base limit frame scratch inputs physical).core.store.heap := by
  have hr:=run_refines base capacity limit frame heap scratch inputs stack physical h hm sound layout hs
  have hw:=WordHashInteriorHistoryCost.run_words limit frame heap scratch inputs stack
  generalize he : WordHashInteriorHistoryCost.runRaw limit frame heap scratch inputs stack=expected at hr hw
  generalize ha : run base limit frame scratch inputs physical=actual at hr
  have hp:=hr.stack.stack
  rw [hw] at hp;exact hp

def start {width : Nat} (base : Nat) (limit draw : Word width) (frame : Frame width) (scratch : Packet width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (physical : State width) : Result width :=
  let initialized:=WordHashPhysicalInitialize.initial base limit draw frame scratch physical
  run base limit (WordHashFlatABI.view initialized.store).frame scratch inputs initialized

theorem start_refines {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (layout : Layout base capacity limit) (hl : 4≤limit.val) (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    ResultRep base capacity (WordHashInteriorHistoryCost.startRaw limit heap draw frame scratch inputs stack)
      (start base limit draw frame scratch inputs physical) := by
  have hw : 0<width := by have hh:=layout.literals;cases width <;> simp_all
  have hspace : 14*limit.val+7<2^width := by have hp:=layout.pastBanks;have hf:=layout.fits;omega
  have hi:=WordHashPhysicalInitialize.initial_refines base capacity limit draw frame heap scratch stack physical h hm layout.fits (by omega)
  have hv:=WordHashInteriorHistoryCost.initial_view limit heap draw frame scratch stack
  have hf:=WordHashPhysicalErase.frame_equal base capacity _ _ hi
  have hn:=WordHashPhysicalInvariant.initial_sound hw limit draw frame heap hl hspace
  have hs':=WordHashInteriorHistoryCost.initial_words limit heap draw frame scratch stack
  unfold start WordHashInteriorHistoryCost.startRaw
  generalize el : WordHashInteriorHistoryCost.initialRaw limit heap draw frame scratch stack=expected at hi hv hf hs' ⊢
  generalize ep : WordHashPhysicalInitialize.initial base limit draw frame scratch physical=actual at hi hf ⊢
  dsimp only
  rw [hf]
  exact run_refines base capacity limit _ expected.store.heap scratch inputs expected actual hi (fun _ _=>rfl)
    (by rw [hv.1,hv.2];exact hn) layout (by rw [hs'];exact hs)

theorem start_returns_sp {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (layout : Layout base capacity limit) (hl : 4≤limit.val) (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (start base limit draw frame scratch inputs physical).core.sp=physical.sp := by
  have hr:=start_refines base capacity limit draw frame heap scratch inputs stack physical h hm layout hl hs
  apply Fin.ext
  rw [hr.stack.height,WordHashInteriorHistoryCost.start_words,h.height]

theorem start_preserves_saved_prefix {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (layout : Layout base capacity limit) (hl : 4≤limit.val) (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    WordHashPhysicalStack.StackRep base stack.words (start base limit draw frame scratch inputs physical).core.store.heap := by
  have hr:=start_refines base capacity limit draw frame heap scratch inputs stack physical h hm layout hl hs
  have hw:=WordHashInteriorHistoryCost.start_words limit heap draw frame scratch inputs stack
  generalize he : WordHashInteriorHistoryCost.startRaw limit heap draw frame scratch inputs stack=expected at hr hw
  generalize ha : start base limit draw frame scratch inputs physical=actual at hr
  have hp:=hr.stack.stack
  rw [hw] at hp;exact hp

theorem start_agrees {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (layout : Layout base capacity limit) (hl : 4≤limit.val) (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let expected:=WordHashInteriorHistory.start limit heap draw frame scratch inputs
    let actual:=start base limit draw frame scratch inputs physical
    actual.frame=expected.frame ∧ ∀ a,WordHashPhysicalStack.outside base capacity a → actual.core.store.heap a=expected.heap a := by
  have hr:=start_refines base capacity limit draw frame heap scratch inputs stack physical h hm layout hl hs
  have hb : 1+7*limit.val<2^width := by have hp:=layout.pastBanks;have hf:=layout.fits;omega
  have he:=WordHashInteriorHistoryCost.start_result limit heap draw frame scratch inputs stack layout.literals hb
  exact ⟨hr.frame.trans (congrArg (fun out=>out.frame) he),fun a ha=>(hr.heap a ha).trans (congrArg (fun out=>out.heap a) he)⟩

end DynamicLexBFS.WordHashPhysicalHistory
