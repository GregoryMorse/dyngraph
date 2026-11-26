module
public import WordHashPhysicalSchedule

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalFrame
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashWordProgram (Context)

def load {width : Nat} (frame : Frame width) (context : Context width) (state : State width) : State width :=
  WordHashPhysicalCaller.ingress (WordHashInteriorFrame.source frame context state.store) WordHashInteriorFrame.loadCode state

theorem load_refines {width : Nat} (base capacity : Nat) (frame : Frame width) (context : Context width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) :
    Rep base capacity {stack with store:=WordHashInteriorFrame.load frame context stack.store} (load frame context physical) := by
  have hp:=WordHashWordFootprint.store_packet_equal physical.store stack.store h.registers
  have hs : WordHashInteriorFrame.source frame context physical.store=
      {WordHashInteriorFrame.source frame context stack.store with heap:=physical.store.heap} := by
    unfold WordHashInteriorFrame.source
    change (⟨word width 0,frame,physical.store.heap,
      {(WordHashInteriorStore.machine physical.store).packet with pc:=context.start,fuel:=context.capacity,cursor:=context.initialized,query:=context.live},
      word width 0,word width 0,word width 0⟩ : WordHashCallerIngress.Input width)=_
    rw [hp]
    rfl
  unfold load
  rw [hs,WordHashPhysicalCaller.ingress_source_heap_unused]
  exact WordHashPhysicalCaller.ingress_refines base capacity _ WordHashInteriorFrame.loadCode stack physical h

structure Outcome (width : Nat) where
  core : State width
  frame : Frame width

def raw {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : State width) : Outcome width :=
  let loaded:=load frame context state
  let changed:=WordHashPhysicalCaller.raw (WordHashCallerIR.lift code) loaded
  ⟨changed,(WordHashFlatABI.view changed.store).frame⟩

theorem raw_refines {width : Nat} (base capacity : Nat) (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) :
    let expected:=WordHashInteriorFrame.raw context code frame stack
    let actual:=raw context code frame physical
    Rep base capacity expected.1 actual.core ∧ actual.frame=expected.2 := by
  have hl:=load_refines base capacity frame context stack physical h
  have hc:=WordHashPhysicalCaller.raw_refines base capacity (WordHashCallerIR.lift code) _ _ hl
  exact ⟨hc,WordHashPhysicalErase.frame_equal base capacity _ _ hc⟩

theorem raw_heap {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (physical : State width) : (raw context code frame physical).core.store.heap=physical.store.heap := by
  unfold raw WordHashPhysicalCaller.raw load WordHashPhysicalCaller.ingress
  simp only [WordHashCompiledDispatch.caller_erasure]
  rw [WordHashPhysicalCaller.run_heap,WordHashCallerIngress.heap_output]

def normalize {width : Nat} (frame : Frame width) (state : State width) : Outcome width :=
  raw (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame state

theorem normalize_refines {width : Nat} (base capacity : Nat) (frame : Frame width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorFrame.normalizeRaw frame stack).1 (normalize frame physical).core ∧
      (normalize frame physical).frame=(WordHashInteriorFrame.normalizeRaw frame stack).2 := raw_refines _ _ _ _ _ _ _ h

theorem normalize_heap {width : Nat} (frame : Frame width) (physical : State width) :
    (normalize frame physical).core.store.heap=physical.store.heap := raw_heap _ _ _ _

theorem normalize_frame {width : Nat} (frame : Frame width) (physical : State width) (hw : 0<width) :
    (normalize frame physical).frame=WordHashFlatNormalize.normalize frame := by
  unfold normalize raw
  simp only [WordHashPhysicalCaller.raw_reference]
  change (WordHashFlatCaller.decode (WordHashFlatCaller.run (WordHashCallerIR.lift WordHashResidentLifecycle.normalizeCode)
    (WordHashInteriorFrame.load frame (WordHashResidentPreparation.emptyContext width) physical.store))).active.frame=_
  rw [WordHashFlatCaller.run_refinement,WordHashCallerIR.run_lift,WordHashInteriorFrame.load_output]
  rw [WordHashErasedResidentIR.run_erasure,WordHashResidentLifecycle.normalize_output hw]

def single {width : Nat} (frame : Frame width) (heads lives : Word width) (state : State width) : Outcome width :=
  raw (⟨heads,lives,word width 0,word width 0⟩ : Context width) (WordHashResidentLifecycle.counterCode false) frame state

theorem single_refines {width : Nat} (base capacity : Nat) (frame : Frame width) (bank : WordHashHeapPut.State width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorFrame.singleRaw frame bank stack).1 (single frame bank.headCount bank.liveCount physical).core ∧
      (single frame bank.headCount bank.liveCount physical).frame=(WordHashInteriorFrame.singleRaw frame bank stack).2 := raw_refines _ _ _ _ _ _ _ h

def dual {width : Nat} (frame : Frame width) (oldHead oldCount newHead newCount : Word width) (state : State width) : Outcome width :=
  raw (⟨oldHead,oldCount,newHead,newCount⟩ : Context width) WordHashABIResidentCore.dualCode frame state

theorem dual_refines {width : Nat} (base capacity : Nat) (frame : Frame width) (bank : WordHashHeapMigration.State width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorFrame.dualRaw frame bank stack).1 (dual frame bank.oldHead bank.oldCount bank.newHead bank.newCount physical).core ∧
      (dual frame bank.oldHead bank.oldCount bank.newHead bank.newCount physical).frame=(WordHashInteriorFrame.dualRaw frame bank stack).2 := raw_refines _ _ _ _ _ _ _ h

theorem normalized_caps {width : Nat} (limit : Word width) (frame : Frame width)
    (ho : frame.oldCapacity.val≤limit.val) (hn : frame.newCapacity.val≤limit.val) :
    (WordHashFlatNormalize.normalize frame).oldCapacity.val≤limit.val ∧
      (WordHashFlatNormalize.normalize frame).newCapacity.val≤limit.val := by
  have hz:=word_value width 0 (Nat.two_pow_pos width)
  unfold WordHashFlatNormalize.normalize
  split
  · simp only [hz];exact ⟨hn,Nat.zero_le _⟩
  · exact ⟨ho,hn⟩

end DynamicLexBFS.WordHashPhysicalFrame
