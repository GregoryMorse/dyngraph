module
public import WordHashInteriorStepCost
public import WordHashABIResidentHistory
public import WordHashInteriorInitialize

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorHistoryCost
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)

-- Use the proved step interfaces during history elaboration.
attribute [local irreducible] WordHashInteriorStepCost.executeRaw WordHashInteriorStepCost.executeProfile
abbrev Result (width : Nat) := WordHashInteriorHistory.Result width

def runRaw {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) : List (WordHashSeedProducerHistory.Input width) → StackState width → StackState width × Result width
  | [],state => (state,⟨frame,heap⟩)
  | (edit,raw)::rest,state =>
    let next:=WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw state
    runRaw limit next.2.frame next.2.heap scratch rest next.1

def runProfile {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) : List (WordHashSeedProducerHistory.Input width) → StackState width → (StackState width × Result width) × Nat
  | [],state => ((state,⟨frame,heap⟩),1)
  | (edit,raw)::rest,state =>
    let next:=WordHashInteriorStepCost.executeProfile limit frame heap scratch edit raw state
    let tail:=runProfile limit next.1.2.frame next.1.2.heap scratch rest next.1.1
    (tail.1,next.2+tail.2+2)

theorem run_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) (state : StackState width) :
    runRaw limit frame heap scratch inputs state=(runProfile limit frame heap scratch inputs state).1 := by
  induction inputs generalizing frame heap state with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [runRaw,runProfile,←WordHashInteriorStepCost.execute_erasure,←ih]

theorem run_result {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) (state : StackState width)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (runRaw limit frame heap scratch inputs state).2=WordHashInteriorHistory.run limit frame heap scratch inputs := by
  induction inputs generalizing frame heap state with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [runRaw,WordHashInteriorHistory.run,ih,WordHashInteriorStepCost.execute_result limit frame heap scratch edit raw state hw hb]

theorem run_words {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) (state : StackState width) :
    (runRaw limit frame heap scratch inputs state).1.words=state.words := by
  induction inputs generalizing frame heap state with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [runRaw,ih,WordHashInteriorStepCost.execute_words]

theorem step_reference {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (state : StackState width)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw state).2=
      WordHashErasedResidentCore.projection (WordHashABIResidentStep.execute limit frame heap scratch edit raw) := by
  rw [WordHashInteriorStepCost.execute_result limit frame heap scratch edit raw state hw hb,
    WordHashInteriorStep.execute_equal,WordHashCallerStep.execute_equal,WordHashErasedResidentStep.execute_erasure]

theorem run_work {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) (state : StackState width)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (runProfile limit frame heap scratch inputs state).2≤
      32768*(WordHashABIResidentHistory.run limit frame heap scratch inputs).work+1 := by
  induction inputs generalizing frame heap state with
  | nil => exact Nat.le_refl _
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    let next:=WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw state
    have hs:=WordHashInteriorStepCost.execute_work limit frame heap scratch edit raw state hw hb
    have hm:=WordHashInteriorStepCost.reference_minimum limit frame heap scratch edit raw
    have ht:=ih next.2.frame next.2.heap next.1
    have hd : next.2=WordHashErasedResidentCore.projection (WordHashABIResidentStep.execute limit frame heap scratch edit raw) :=
      step_reference limit frame heap scratch edit raw state hw hb
    rw [hd] at ht
    simp only [WordHashErasedResidentCore.projection,next] at ht
    have hf:=congrArg (fun out=>out.frame) hd
    have hh:=congrArg (fun out=>out.heap) hd
    simp only [next,WordHashErasedResidentCore.projection] at hf hh
    simp only [runProfile,WordHashABIResidentHistory.run,←WordHashInteriorStepCost.execute_erasure]
    rw [hf,hh]
    omega

def initialRaw {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (state : StackState width) : StackState width :=
  let incoming:=WordHashInteriorStepCost.enterRaw limit frame heap scratch raw state
  let initialized:=WordHashInteriorInitialize.raw raw frame incoming
  let returned:=WordHashInteriorStepCost.outputRaw limit scratch raw ⟨initialized.2,heap,true⟩ initialized.1
  WordHashInteriorKernelCost.callerRaw WordHashCallerIR.returnCode returned

def initialProfile {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (state : StackState width) : StackState width × Nat :=
  let incoming:=WordHashInteriorStepCost.enterProfile limit frame heap scratch raw state
  let initialized:=WordHashInteriorInitialize.profile raw frame incoming.1
  let returned:=WordHashInteriorStepCost.outputProfile limit scratch raw ⟨initialized.1.2,heap,true⟩ initialized.1.1
  let transferred:=WordHashInteriorKernelCost.callerProfile WordHashCallerIR.returnCode returned.1
  (transferred.1,incoming.2+initialized.2+returned.2+transferred.2+3)

theorem initial_erasure {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (state : StackState width) :
    initialRaw limit heap raw frame scratch state=(initialProfile limit heap raw frame scratch state).1 := by
  simp only [initialRaw,initialProfile,←WordHashInteriorStepCost.enter_erasure,
    ←WordHashInteriorInitialize.erasure,←WordHashInteriorStepCost.output_erasure,←WordHashInteriorKernelCost.caller_profile_erasure]

theorem initial_store {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (state : StackState width) :
    (initialRaw limit heap raw frame scratch state).store=WordHashInteriorHistory.initialRegisters limit heap raw frame scratch := by
  simp only [initialRaw,WordHashInteriorStepCost.caller_store,WordHashInteriorStepCost.outputRaw,
    WordHashInteriorInitialize.result,WordHashInteriorInitialize.store,WordHashInteriorStepCost.enter_store,WordHashInteriorHistory.initialRegisters,WordHashInteriorStep.outputSource]

theorem decode_heap {width : Nat} (state : WordHashFlatCaller.Store width) : (WordHashFlatCaller.decode state).active.heap=state.heap := rfl

theorem initial_view {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (state : StackState width) :
    (WordHashFlatCaller.decode (initialRaw limit heap raw frame scratch state).store).active.frame=WordHashErasedHistory.initializeWords raw frame ∧
      (initialRaw limit heap raw frame scratch state).store.heap=heap := by
  rw [initial_store]
  constructor
  · have h:=congrArg (fun s=>s.active.frame) (WordHashInteriorHistory.initial_equal limit heap raw frame scratch)
    simpa only [WordHashCallerIR.return_output,WordHashCallerHistory.initialPorts] using h
  · have h:=congrArg (fun s=>s.active.heap) (WordHashInteriorHistory.initial_equal limit heap raw frame scratch)
    rw [decode_heap,WordHashCallerIR.return_output] at h
    exact h.trans (show (WordHashCallerHistory.initialPorts limit heap raw frame scratch).active.heap=heap from rfl)

theorem initial_words {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (state : StackState width) : (initialRaw limit heap raw frame scratch state).words=state.words := by
  have keep (out : WordHashErasedResidentCore.Outcome width) (incoming : StackState width) :
      (WordHashInteriorKernelCost.callerRaw WordHashCallerIR.returnCode
        (WordHashInteriorStepCost.outputRaw limit scratch raw out incoming)).words=incoming.words := rfl
  exact (keep _ _).trans ((WordHashInteriorInitialize.words raw frame _).trans
    (WordHashInteriorStepCost.enter_words limit frame heap scratch raw state))

theorem initial_work {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (state : StackState width) : (initialProfile limit heap raw frame scratch state).2≤1508 := by
  have hi:=WordHashInteriorInitialize.work raw frame (WordHashInteriorStepCost.enterProfile limit frame heap scratch raw state).1
  have ht : ∀ s : StackState width,(WordHashInteriorKernelCost.callerProfile WordHashCallerIR.returnCode s).2≤46 := by
    intro s
    exact WordHashInteriorKernelCost.caller_profile_bound WordHashCallerIR.returnCode s
  unfold initialProfile
  dsimp only
  rw [WordHashInteriorStepCost.enter_work,WordHashInteriorStepCost.output_work]
  have h:=ht (WordHashInteriorStepCost.outputProfile limit scratch raw
    ⟨(WordHashInteriorInitialize.profile raw frame (WordHashInteriorStepCost.enterProfile limit frame heap scratch raw state).1).1.2,heap,true⟩
    (WordHashInteriorInitialize.profile raw frame (WordHashInteriorStepCost.enterProfile limit frame heap scratch raw state).1).1.1).1
  omega

def startRaw {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) (state : StackState width) :=
  let initialized:=initialRaw limit heap raw frame scratch state
  runRaw limit (WordHashFlatCaller.decode initialized.store).active.frame initialized.store.heap scratch inputs initialized

def startProfile {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) (state : StackState width) :=
  let initialized:=initialProfile limit heap raw frame scratch state
  let out:=runProfile limit (WordHashFlatCaller.decode initialized.1.store).active.frame initialized.1.store.heap scratch inputs initialized.1
  (out.1,initialized.2+out.2+1)

theorem start_erasure {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) (state : StackState width) :
    startRaw limit heap raw frame scratch inputs state=(startProfile limit heap raw frame scratch inputs state).1 := by
  simp only [startRaw,startProfile,←initial_erasure,←run_erasure]


theorem start_result {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) (state : StackState width)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (startRaw limit heap raw frame scratch inputs state).2=WordHashInteriorHistory.start limit heap raw frame scratch inputs := by
  simp only [startRaw,run_result limit _ _ scratch inputs _ hw hb,initial_store,WordHashInteriorHistory.start,decode_heap]

theorem start_words {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) (state : StackState width) :
    (startRaw limit heap raw frame scratch inputs state).1.words=state.words := by
  rw [startRaw,run_words,initial_words]

theorem start_work {width : Nat} (limit : Word width) (heap : Word width → Word width) (raw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) (state : StackState width)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (startProfile limit heap raw frame scratch inputs state).2≤
      32768*(WordHashABIResidentHistory.start limit heap raw frame scratch inputs).work := by
  have hi:=initial_work limit heap raw frame scratch state
  have hv:=initial_view limit heap raw frame scratch state
  have hr:=run_work limit (WordHashFlatCaller.decode (initialRaw limit heap raw frame scratch state).store).active.frame
    (initialRaw limit heap raw frame scratch state).store.heap scratch inputs (initialRaw limit heap raw frame scratch state) hw hb
  rw [hv.1,hv.2,WordHashErasedHistory.initialize_erasure] at hr
  unfold startProfile WordHashABIResidentHistory.start
  dsimp only
  simp only [←initial_erasure,hv.1,hv.2,WordHashErasedHistory.initialize_erasure]
  rw [WordHashABIResidentHistory.initialize_work]
  try dsimp only
  omega

-- Fixed external word edits, fixed initial machine input, independent raw draws.
-- These are selected logical charges; physical and graph-client bounds remain.
def work {width : Nat} (limit : Word width) (heap : Word width → Word width) (frame : Frame width) (scratch : Packet width)
    (edits : List (WordHashResizeMode.Edit width)) (state : StackState width) : List (Word width) → Nat
  | [] => 0
  | initial::draws => (startProfile limit heap initial frame scratch (edits.zip draws) state).2

theorem work_comparison {width : Nat} (limit : Word width) (heap : Word width → Word width) (frame : Frame width) (scratch : Packet width)
    (edits : List (WordHashResizeMode.Edit width)) (state : StackState width) (world : List (Word width))
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    work limit heap frame scratch edits state world≤32768*WordHashABIResidentHistory.work limit heap frame scratch edits world := by
  cases world with
  | nil => exact Nat.le_refl _
  | cons initial draws => exact start_work limit heap initial frame scratch (edits.zip draws) state hw hb

theorem world_work {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width)) (state : StackState width) (world : List (Word width))
    (hlen : world.length=edits.length+1) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    work limit heap frame scratch edits state world≤
      32768*(62+11634*edits.length+WordHashActualRawLaw.bankCharge hw limit heap edits world) := by
  have hc:=work_comparison limit heap frame scratch edits state world (by omega) (by omega)
  have hr:=WordHashABIResidentHistory.world_work hw limit heap frame scratch edits world hlen hl hspace
  exact Nat.le_trans hc (Nat.mul_le_mul_left 32768 hr)

theorem initialized_mean {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width)) (state : StackState width)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    FiniteRawProduct.total (2^width) (edits.length+1)
      (fun world=>work limit heap frame scratch edits state (world.map (word width)))≤
      (2^width)^(edits.length+1)*(32768*(62+3290994*edits.length)) := by
  have h:=FiniteRawProduct.mono (2^width) (edits.length+1)
    (fun world=>work limit heap frame scratch edits state (world.map (word width)))
    (fun world=>32768*WordHashABIResidentHistory.work limit heap frame scratch edits (world.map (word width)))
    (by intro world _;exact work_comparison limit heap frame scratch edits state _ (by omega) (by omega))
  rw [FiniteRawProduct.scale] at h
  have hb:=WordHashABIResidentHistory.initialized_mean hw limit heap frame scratch edits hl hspace
  calc
    _ ≤ 32768*((2^width)^(edits.length+1)*(62+3290994*edits.length)) := Nat.le_trans h (Nat.mul_le_mul_left 32768 hb)
    _ = _ := by ac_rfl

end DynamicLexBFS.WordHashInteriorHistoryCost
