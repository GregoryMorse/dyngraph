module
public import WordHashInteriorKernelCost
public import WordHashInteriorCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorFrame
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)
open WordHashFlatCaller (Store)
open WordHashWordProgram (Context)

-- Nineteen explicit source-word moves: the current fifteen frame words and
-- four current counter/context words. No completed output frame is supplied.
def locations : List WordHashCallerIR.Location :=
  WordHashCallerIR.fields.map (.frame .current) ++
    [.context .start,.context .capacity,.context .initialized,.context .live]

def loadCode : List WordHashCallerIngress.Instruction :=
  locations.map (fun location=>(location,WordHashCallerIngress.sourceFor location))

def source {width : Nat} (frame : Frame width) (context : Context width) (state : Store width) : WordHashCallerIngress.Input width :=
  let packet:=(WordHashFlatCaller.decode state).active.packet
  let inputs:={packet with pc:=context.start,fuel:=context.capacity,cursor:=context.initialized,query:=context.live}
  ⟨word width 0,frame,state.heap,inputs,word width 0,word width 0,word width 0⟩

def load {width : Nat} (frame : Frame width) (context : Context width) (state : Store width) : Store width :=
  WordHashCallerIngress.run (source frame context state) loadCode state

theorem load_output {width : Nat} (frame : Frame width) (context : Context width) (state : Store width) :
    WordHashFlatCaller.decode (load frame context state)=
      {WordHashFlatCaller.decode state with active:={(WordHashFlatCaller.decode state).active with frame:=frame,context:=context}} := by
  apply WordHashCallerLayout.state_ext
  · intro location
    dsimp only [WordHashFlatCaller.decode,load,loadCode]
    rw [WordHashCallerLayout.get_decode,WordHashCallerIngress.register_output]
    cases location with
    | frame bank field =>
      cases bank <;> cases field <;>
        simp [locations,WordHashCallerIR.fields,WordHashCallerIngress.sourceFor,
          WordHashCallerIngress.read,source,WordHashCallerIR.get,WordHashFrameReadProgram.get] <;> rfl
    | context field =>
      cases field <;>
        simp [locations,WordHashCallerIR.fields,WordHashCallerIngress.sourceFor,
          WordHashCallerIngress.read,WordHashCallerIngress.contextSource,source,WordHashCallerIR.get,WordHashScalarLanguage.get,
          WordHashWordProgram.contextGet]
    | packet saved field =>
      cases saved <;> simp [locations,WordHashCallerIR.fields,WordHashCallerIR.get] <;>
        exact (WordHashCallerLayout.get_decode state.registers state.heap _).symm
    | argument field | input field | parameter field =>
      simp [locations,WordHashCallerIR.fields,WordHashCallerIR.get] <;>
        exact (WordHashCallerLayout.get_decode state.registers state.heap _).symm
  · exact WordHashCallerIngress.heap_output (source frame context state) loadCode state

theorem load_work {width : Nat} (frame : Frame width) (context : Context width) (state : Store width) :
    (WordHashCallerIngress.charged (source frame context state) loadCode state).2=58 := by
  rw [WordHashCallerIngress.work]
  rfl

theorem lift_work {width : Nat} (code : WordHashResidentIR.Code) (state : WordHashCallerIR.State width) :
    (WordHashCallerIR.charged (WordHashCallerIR.lift code) state).2=
      (WordHashResidentIR.run state.active.context code state.active.frame).2 := by
  induction code generalizing state with
  | skip => rfl
  | assign field expr =>
    simp only [WordHashCallerIR.lift,WordHashCallerIR.charged,WordHashResidentIR.run,WordHashResidentIR.expression_work]
  | sequence first second ihf ihs =>
    simp only [WordHashCallerIR.lift,WordHashCallerIR.charged,WordHashResidentIR.run,ihf,
      ←WordHashCallerIR.run_erasure,WordHashCallerIR.run_lift,ihs,WordHashErasedResidentIR.run_erasure]
  | branch condition yes no ihy ihn =>
    simp only [WordHashCallerIR.lift,WordHashCallerIR.charged,WordHashResidentIR.run,
      WordHashCallerIR.test_lift,WordHashErasedResidentIR.test_erasure,WordHashResidentIR.test_work]
    split <;> simp only [ihy,ihn] <;> omega

def raw {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : StackState width) : StackState width × Frame width :=
  let loaded:=load frame context state.store
  let changed:=WordHashFlatCaller.run (WordHashCallerIR.lift code) loaded
  ({state with store:=changed},(WordHashFlatCaller.decode changed).active.frame)

def profile {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : StackState width) : (StackState width × Frame width) × Nat :=
  let loaded:=WordHashCallerIngress.charged (source frame context state.store) loadCode state.store
  let changed:=WordHashFlatCaller.charged (WordHashCallerIR.lift code) loaded.1
  -- Fifteen output register reads plus the composition step are charged here.
  (({state with store:=changed.1},(WordHashFlatCaller.decode changed.1).active.frame),loaded.2+changed.2+16)

theorem erasure {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : StackState width) : raw context code frame state=(profile context code frame state).1 := by
  simp only [raw,profile,load,←WordHashCallerIngress.run_erasure,←WordHashFlatCaller.run_erasure]

theorem output {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : StackState width) :
    WordHashFlatCaller.decode (raw context code frame state).1.store=
      {WordHashFlatCaller.decode state.store with active:={(WordHashFlatCaller.decode state.store).active with
        frame:=WordHashErasedResidentIR.run context code frame,context:=context}} := by
  simp only [raw,WordHashFlatCaller.run_refinement,WordHashCallerIR.run_lift,load_output]

theorem result {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : StackState width) :
    (raw context code frame state).2=WordHashErasedResidentIR.run context code frame :=
  congrArg (fun out=>out.active.frame) (output context code frame state)

theorem words {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : StackState width) : (raw context code frame state).1.words=state.words := rfl

theorem heap {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : StackState width) : (raw context code frame state).1.store.heap=state.store.heap :=
  congrArg (fun out=>out.active.heap) (output context code frame state)

theorem packet {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : StackState width) :
    (WordHashFlatCaller.decode (raw context code frame state).1.store).active.packet=(WordHashFlatCaller.decode state.store).active.packet :=
  congrArg (fun out=>out.active.packet) (output context code frame state)

theorem parameters {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : StackState width) :
    (WordHashFlatCaller.decode (raw context code frame state).1.store).active.parameters=(WordHashFlatCaller.decode state.store).active.parameters :=
  congrArg (fun out=>out.active.parameters) (output context code frame state)

theorem work {width : Nat} (context : Context width) (code : WordHashResidentIR.Code)
    (frame : Frame width) (state : StackState width) :
    (profile context code frame state).2=(WordHashResidentIR.run context code frame).2+74 := by
  simp only [profile,load_work,←WordHashCallerIngress.run_erasure]
  change 58+(WordHashFlatCaller.charged (WordHashCallerIR.lift code) (load frame context state.store)).2+16=_
  rw [WordHashFlatCaller.work_refinement,lift_work,load_output]
  change 58+(WordHashResidentIR.run context code frame).2+16=_
  omega


def normalizeRaw {width : Nat} (frame : Frame width)  (state : StackState width) := raw (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame state

def normalizeProfile {width : Nat} (frame : Frame width)  (state : StackState width) := profile (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame state

theorem normalize_erasure {width : Nat} (frame : Frame width)  (state : StackState width) : normalizeRaw frame state=(normalizeProfile frame state).1 := erasure _ _ _ _

theorem normalize_result {width : Nat} (frame : Frame width)  (state : StackState width) : (normalizeRaw frame state).2=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame := result _ _ _ _

theorem normalize_words {width : Nat} (frame : Frame width)  (state : StackState width) : (normalizeRaw frame state).1.words=state.words := words _ _ _ _

theorem normalize_heap {width : Nat} (frame : Frame width)  (state : StackState width) : (normalizeRaw frame state).1.store.heap=state.store.heap := heap _ _ _ _

theorem normalize_work {width : Nat} (frame : Frame width)  (state : StackState width) : (normalizeProfile frame state).2=(WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).2+74 := work _ _ _ _

def singleRaw {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (state : StackState width) := raw (⟨bank.headCount,bank.liveCount,word width 0,word width 0⟩ : Context width) (WordHashResidentLifecycle.counterCode false) frame state

def singleProfile {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (state : StackState width) := profile (⟨bank.headCount,bank.liveCount,word width 0,word width 0⟩ : Context width) (WordHashResidentLifecycle.counterCode false) frame state

theorem single_erasure {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (state : StackState width) : singleRaw frame bank state=(singleProfile frame bank state).1 := erasure _ _ _ _

theorem single_result {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (state : StackState width) : (singleRaw frame bank state).2=WordHashInteriorCore.singleOutput frame bank := result _ _ _ _

theorem single_words {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (state : StackState width) : (singleRaw frame bank state).1.words=state.words := words _ _ _ _

theorem single_heap {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (state : StackState width) : (singleRaw frame bank state).1.store.heap=state.store.heap := heap _ _ _ _

theorem single_work {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (state : StackState width) : (singleProfile frame bank state).2=(WordHashABIResidentCore.singleOutput frame bank).2+74 := work _ _ _ _

def dualRaw {width : Nat} (frame : Frame width) (bank : WordHashHeapMigration.State width) (state : StackState width) := raw (⟨bank.oldHead,bank.oldCount,bank.newHead,bank.newCount⟩ : Context width) WordHashABIResidentCore.dualCode frame state

def dualProfile {width : Nat} (frame : Frame width) (bank : WordHashHeapMigration.State width) (state : StackState width) := profile (⟨bank.oldHead,bank.oldCount,bank.newHead,bank.newCount⟩ : Context width) WordHashABIResidentCore.dualCode frame state

theorem dual_erasure {width : Nat} (frame : Frame width) (bank : WordHashHeapMigration.State width) (state : StackState width) : dualRaw frame bank state=(dualProfile frame bank state).1 := erasure _ _ _ _

theorem dual_result {width : Nat} (frame : Frame width) (bank : WordHashHeapMigration.State width) (state : StackState width) : (dualRaw frame bank state).2=WordHashInteriorCore.dualOutput frame bank := result _ _ _ _

theorem dual_words {width : Nat} (frame : Frame width) (bank : WordHashHeapMigration.State width) (state : StackState width) : (dualRaw frame bank state).1.words=state.words := words _ _ _ _

theorem dual_heap {width : Nat} (frame : Frame width) (bank : WordHashHeapMigration.State width) (state : StackState width) : (dualRaw frame bank state).1.store.heap=state.store.heap := heap _ _ _ _

theorem dual_work {width : Nat} (frame : Frame width) (bank : WordHashHeapMigration.State width) (state : StackState width) : (dualProfile frame bank state).2=(WordHashABIResidentCore.dualOutput frame bank).2+74 := work _ _ _ _

end DynamicLexBFS.WordHashInteriorFrame
