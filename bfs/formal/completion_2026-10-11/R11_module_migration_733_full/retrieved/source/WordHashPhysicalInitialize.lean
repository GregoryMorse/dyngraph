module
public import WordHashPhysicalStep
public import WordHashInteriorHistoryCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalInitialize
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)

def seed {width : Nat} (raw : Word width) (physical : State width) : State width :=
  {physical with store:=WordHashInteriorCandidate.run (word width 2) raw WordHashInteriorInitialize.seedCode physical.store}

theorem seed_refines {width : Nat} (base capacity : Nat) (raw : Word width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorInitialize.seed raw stack) (seed raw physical) := by
  refine ⟨WordHashPhysicalProducer.candidate_run_registers _ _ _ _ _ h.registers,h.saved,h.cursor,h.height,h.fits,?_,?_⟩
  · change WordHashPhysicalStack.StackRep base stack.words (WordHashInteriorCandidate.run _ _ _ physical.store).heap
    rw [WordHashInteriorCandidate.run_heap];exact h.stack
  · intro a ha
    change (WordHashInteriorCandidate.run _ _ _ physical.store).heap a=(WordHashInteriorCandidate.run _ _ _ stack.store).heap a
    rw [WordHashInteriorCandidate.run_heap,WordHashInteriorCandidate.run_heap];exact h.heap a ha

def inner {width : Nat} (raw : Word width) (frame : Frame width) (physical : State width) : WordHashPhysicalFrame.Outcome width :=
  let seeded:=seed raw physical
  WordHashPhysicalFrame.raw ⟨word width 2,seeded.store.registers (.parameter .salt),word width 0,word width 0⟩
    WordHashResidentLifecycle.initializeCode frame seeded

theorem inner_refines {width : Nat} (base capacity : Nat) (raw : Word width) (frame : Frame width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorInitialize.innerRaw raw frame stack).1 (inner raw frame physical).core ∧
      (inner raw frame physical).frame=(WordHashInteriorInitialize.innerRaw raw frame stack).2 := by
  have hs:=seed_refines base capacity raw stack physical h
  have hc:=congrFun hs.registers (.parameter .salt)
  unfold inner WordHashInteriorInitialize.innerRaw WordHashInteriorInitialize.context
  dsimp only
  rw [hc]
  exact WordHashPhysicalFrame.raw_refines base capacity _ WordHashResidentLifecycle.initializeCode frame _ _ hs

def raw {width : Nat} (base : Nat) (draw : Word width) (frame : Frame width) (physical : State width) : WordHashPhysicalFrame.Outcome width :=
  let saved:=WordHashPhysicalStack.run base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let initialized:=inner draw frame saved
  {initialized with core:=WordHashPhysicalStack.run base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) initialized.core}

theorem raw_refines {width : Nat} (base capacity : Nat) (draw : Word width) (frame : Frame width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    Rep base capacity (WordHashInteriorInitialize.raw draw frame stack).1 (raw base draw frame physical).core ∧
      (raw base draw frame physical).frame=(WordHashInteriorInitialize.raw draw frame stack).2 := by
  have hp:=WordHashPhysicalStack.caller_save_refines base capacity stack physical h hw hs
  have hi:=inner_refines base capacity draw frame _ _ hp
  have hr:=WordHashPhysicalStack.caller_restore_refines base capacity _ _ hi.1 hw
  exact ⟨hr,hi.2⟩

def initial {width : Nat} (base : Nat) (limit draw : Word width) (frame : Frame width) (scratch : Packet width) (physical : State width) : State width :=
  let incoming:=WordHashPhysicalStepEntry.enter limit frame scratch draw physical
  let initialized:=raw base draw frame incoming
  let returned:=WordHashPhysicalStep.output limit scratch draw initialized.frame initialized.core
  WordHashPhysicalCaller.raw WordHashCallerIR.returnCode returned

theorem initial_refines {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    Rep base capacity (WordHashInteriorHistoryCost.initialRaw limit heap draw frame scratch stack)
      (initial base limit draw frame scratch physical) := by
  have he:=WordHashPhysicalStepEntry.enter_refines base capacity limit frame heap scratch draw stack physical h hm
  have hi:=raw_refines base capacity draw frame _ _ he hw hs
  have ho:=WordHashPhysicalStep.output_refines base capacity limit scratch draw
    ⟨(WordHashInteriorInitialize.raw draw frame (WordHashInteriorStepCost.enterRaw limit frame heap scratch draw stack)).2,heap,true⟩
    _ _ _ hi.1 hi.2
  exact WordHashPhysicalCaller.raw_refines base capacity WordHashCallerIR.returnCode _ _ ho

theorem initial_view {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    (WordHashFlatABI.view (initial base limit draw frame scratch physical).store).frame=WordHashErasedHistory.initializeWords draw frame ∧
      ∀ a,WordHashPhysicalStack.outside base capacity a → (initial base limit draw frame scratch physical).store.heap a=heap a := by
  have hr:=initial_refines base capacity limit draw frame heap scratch stack physical h hm hw hs
  have hv:=WordHashInteriorHistoryCost.initial_view limit heap draw frame scratch stack
  exact ⟨(WordHashPhysicalErase.frame_equal base capacity _ _ hr).trans hv.1,
    fun a ha=>(hr.heap a ha).trans (congrArg (fun memory=>memory a) hv.2)⟩

theorem initial_returns_sp {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    (initial base limit draw frame scratch physical).sp=physical.sp := by
  have hr:=initial_refines base capacity limit draw frame heap scratch stack physical h hm hw hs
  apply Fin.ext
  rw [hr.height,WordHashInteriorHistoryCost.initial_words,h.height]

end DynamicLexBFS.WordHashPhysicalInitialize
