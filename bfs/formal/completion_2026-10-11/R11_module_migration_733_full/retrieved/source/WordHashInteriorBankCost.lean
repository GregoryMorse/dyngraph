module
public import WordHashInteriorKernelCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorBankCost
open WordHashLookupPacket WordHashFlatControl
open WordHashControlFrames (live)
open WordHashInteriorUnlinkCost (StackState)
open WordHashInteriorStore (context machine)

theorem initialize_all_equal {width : Nat} (input : WordHashCallerIngress.Input width) (registers : WordHashCallerLayout.Registers width) :
    WordHashCallerIngress.run input WordHashCallerIngress.program ⟨registers,input.heap⟩=WordHashCallerIngress.initializeStore input := by
  have h:=(WordHashCallerIngress.initialize_output input false registers).trans (WordHashCallerIngress.initialized input).symm
  simpa only [WordHashFlatCaller.encode_decode] using congrArg WordHashFlatCaller.encode h

def setupRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (state : StackState width) : StackState width :=
  let input:=WordHashMaterializedSetup.source limit frame heap scratch fuel value next
  let incoming:=WordHashCallerIngress.run input WordHashCallerIngress.program ⟨state.store.registers,heap⟩
  let loaded:=WordHashFlatCaller.run WordHashCallerIR.argumentCode incoming
  {state with store:=WordHashFlatABI.run (WordHashABICallSetup.program destination) loaded}

def setupProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (state : StackState width) : StackState width × Nat :=
  let input:=WordHashMaterializedSetup.source limit frame heap scratch fuel value next
  let incoming:=WordHashCallerIngress.charged input WordHashCallerIngress.program ⟨state.store.registers,heap⟩
  let loaded:=WordHashFlatCaller.charged WordHashCallerIR.argumentCode incoming.1
  let staged:=WordHashFlatABI.charged (WordHashABICallSetup.program destination) loaded.1
  ({state with store:=staged.1},incoming.2+loaded.2+staged.2+2)

theorem setup_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (state : StackState width) :
    setupRaw limit frame destination heap scratch fuel value next state=(setupProfile limit frame destination heap scratch fuel value next state).1 := by
  simp only [setupRaw,setupProfile,←WordHashCallerIngress.run_erasure,←WordHashFlatCaller.run_erasure,←WordHashFlatABI.run_erasure]

theorem setup_store {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (state : StackState width) :
    (setupRaw limit frame destination heap scratch fuel value next state).store=WordHashMaterializedSetup.prepared limit frame destination heap scratch fuel value next := by
  unfold setupRaw WordHashMaterializedSetup.prepared WordHashMaterializedSetup.registers
  dsimp only
  simpa only [WordHashMaterializedSetup.source] using congrArg
    (fun incoming=>WordHashFlatABI.run (WordHashABICallSetup.program destination) (WordHashFlatCaller.run WordHashCallerIR.argumentCode incoming))
    (initialize_all_equal (WordHashMaterializedSetup.source limit frame heap scratch fuel value next) state.store.registers)

theorem setup_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (state : StackState width) :
    (setupProfile limit frame destination heap scratch fuel value next state).2≤351 := by
  have hi:=WordHashCallerIngress.initialize_work (WordHashMaterializedSetup.source limit frame heap scratch fuel value next)
    (⟨state.store.registers,heap⟩ : WordHashFlatCaller.Store width)
  have ha : ∀ input : WordHashFlatCaller.Store width,(WordHashFlatCaller.charged WordHashCallerIR.argumentCode input).2≤13 := by
    intro input
    have h:=WordHashFlatCaller.work_bound WordHashCallerIR.argumentCode input
    rw [WordHashCallerIR.transport_bounds.2.2.2.1] at h
    exact h
  have hb : ∀ input : WordHashFlatCaller.Store width,(WordHashFlatABI.charged (WordHashABICallSetup.program destination) input).2≤98 := by
    intro input
    have h:=WordHashFlatABI.work_bound (WordHashABICallSetup.program destination) input
    have he : WordHashMachineABI.bound (WordHashABICallSetup.program destination)=98 := by cases destination <;> rfl
    rw [he] at h
    exact h
  unfold setupProfile
  dsimp only
  have harg:=ha (WordHashCallerIngress.charged (WordHashMaterializedSetup.source limit frame heap scratch fuel value next) WordHashCallerIngress.program ⟨state.store.registers,heap⟩).1
  have hstage:=hb (WordHashFlatCaller.charged WordHashCallerIR.argumentCode
    (WordHashCallerIngress.charged (WordHashMaterializedSetup.source limit frame heap scratch fuel value next) WordHashCallerIngress.program ⟨state.store.registers,heap⟩).1).1
  omega

def hashedRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : StackState width) : StackState width :=
  let ready:=setupRaw limit frame destination heap scratch fuel value next state
  {ready with store:=WordHashInteriorHash.prepare reg ready.store}

def hashedProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : StackState width) : StackState width × Nat :=
  let ready:=setupProfile limit frame destination heap scratch fuel value next state
  let out:=WordHashInteriorHash.charged (WordHashInteriorHash.program reg) ready.1.store
  ({ready.1 with store:=out.1},ready.2+out.2+1)

theorem hashed_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : StackState width) :
    hashedRaw limit frame destination heap scratch fuel value next reg state=(hashedProfile limit frame destination heap scratch fuel value next reg state).1 := by
  simp only [hashedRaw,hashedProfile,←setup_erasure,←WordHashInteriorHash.run_erasure,WordHashInteriorHash.prepare]

theorem hashed_store {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : StackState width) :
    (hashedRaw limit frame destination heap scratch fuel value next reg state).store=WordHashInteriorBank.hashed limit frame destination heap scratch fuel value next reg := by
  simp only [hashedRaw,setup_store,WordHashInteriorBank.hashed]

theorem hashed_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : StackState width) :
    (hashedProfile limit frame destination heap scratch fuel value next reg state).2≤369 := by
  have h:=setup_work limit frame destination heap scratch fuel value next state
  unfold hashedProfile
  dsimp only
  rw [WordHashInteriorHash.program_work]
  omega

theorem setup_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (state : StackState width) :
    (setupRaw limit frame destination heap scratch fuel value next state).words=state.words := rfl

theorem hashed_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : StackState width) :
    (hashedRaw limit frame destination heap scratch fuel value next reg state).words=state.words := rfl

def returnCode : WordHashCallerIR.Code := WordHashCallerIR.block
  (WordHashCallerIR.packetCopy false true++[.assign (.argument .live) (.read (.argument .initialized))])

theorem return_ir_output {width : Nat} (state : WordHashCallerIR.State width) :
    WordHashCallerIR.run returnCode state={state with savedPacket:=state.active.packet, arguments:={state.arguments with live:=state.arguments.initialized}} := by
  rcases state with ⟨⟨inputs,ctx,parameters,packet,frame,heap⟩,arguments,saved,savedPacket,returned⟩
  cases packet
  cases arguments
  cases savedPacket
  rfl

def returnRaw {width : Nat} (state : StackState width) := WordHashInteriorKernelCost.callerRaw returnCode state
def returnProfile {width : Nat} (state : StackState width) := WordHashInteriorKernelCost.callerProfile returnCode state

def returnedMachine {width : Nat} (state : StackState width) : WordHashWordProgram.Machine width :=
  ⟨(WordHashFlatCaller.decode state.store).savedPacket,state.store.heap⟩

def returnedFuel {width : Nat} (state : StackState width) : Word width := state.store.registers (.argument .live)

theorem return_erasure {width : Nat} (state : StackState width) : returnRaw state=(returnProfile state).1 :=
  WordHashInteriorKernelCost.caller_profile_erasure returnCode state

theorem return_machine {width : Nat} (state : StackState width) : returnedMachine (returnRaw state)=machine state.store := by
  have h:=congrArg (fun out=> (⟨out.savedPacket,out.active.heap⟩ : WordHashWordProgram.Machine width))
    (WordHashFlatCaller.run_refinement returnCode state.store)
  rw [return_ir_output] at h
  exact h

theorem return_fuel {width : Nat} (state : StackState width) : returnedFuel (returnRaw state)=WordHashInteriorLookup.fuel state.store := by
  rw [returnedFuel,returnRaw,WordHashInteriorKernelCost.callerRaw]
  rw [←WordHashCallerLayout.get_decode (WordHashFlatCaller.run returnCode state.store).registers
    (WordHashFlatCaller.run returnCode state.store).heap (.argument .live)]
  change WordHashCallerIR.get (WordHashFlatCaller.decode (WordHashFlatCaller.run returnCode state.store)) (.argument .live)=_
  rw [WordHashFlatCaller.run_refinement,return_ir_output]
  rfl

theorem return_words {width : Nat} (state : StackState width) : (returnRaw state).words=state.words := rfl

theorem return_work {width : Nat} (state : StackState width) : (returnProfile state).2≤34 :=
  WordHashInteriorKernelCost.caller_profile_bound returnCode state

theorem hashed_abi {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) :
    context (WordHashInteriorBank.hashed limit frame destination heap scratch fuel value next reg)=
      (WordHashABIBank.hashed limit frame destination heap scratch fuel value next reg).context ∧
    machine (WordHashInteriorBank.hashed limit frame destination heap scratch fuel value next reg)=
      (WordHashABIBank.hashed limit frame destination heap scratch fuel value next reg).machine := by
  have h:=WordHashInteriorBank.hashed_equal limit frame destination heap scratch fuel value next reg
  have h':=WordHashMaterializedBank.hashed_erasure limit frame destination heap scratch fuel value next reg
  exact ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem hashed_minimum {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) :
    12≤(WordHashABIBank.hashed limit frame destination heap scratch fuel value next reg).work := by
  unfold WordHashABIBank.hashed
  dsimp only
  change 12≤(WordHashABICallSetup.assemble limit frame destination heap scratch fuel value next).work+12
  omega

def putRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (value : Word width) (state : StackState width) : StackState width :=
  let ready:=hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  returnRaw (WordHashInteriorKernelCost.putValueRaw value ready)

def putProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (value : Word width) (state : StackState width) : StackState width × Nat :=
  let ready:=hashedProfile limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  let out:=WordHashInteriorKernelCost.putValueProfile value ready.1
  let back:=returnProfile out.1
  (back.1,ready.2+out.2+back.2+2)

theorem put_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (value : Word width) (state : StackState width) : putRaw limit frame destination heap scratch key value state=(putProfile limit frame destination heap scratch key value state).1 := by
  simp only [putRaw,putProfile,←hashed_erasure,←WordHashInteriorKernelCost.put_value_erasure,←return_erasure]

theorem put_result {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (value : Word width) (state : StackState width) :
    (returnedMachine (putRaw limit frame destination heap scratch key value state),returnedFuel (putRaw limit frame destination heap scratch key value state))=WordHashInteriorBank.put limit frame destination heap scratch key value := by
  simp only [putRaw,return_machine,return_fuel,WordHashInteriorKernelCost.put_value_store,hashed_store,WordHashInteriorBank.put]

theorem put_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (value : Word width) (state : StackState width) : (putRaw limit frame destination heap scratch key value state).words=state.words := by
  rw [putRaw,return_words,WordHashInteriorKernelCost.put_value_words]
  rfl

theorem put_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (value : Word width) (state : StackState width) :
    (putProfile limit frame destination heap scratch key value state).2≤4096*(WordHashABIBank.put limit frame destination heap scratch key value).work := by
  let ready:=hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  let out:=WordHashInteriorKernelCost.putValueRaw value ready
  have hs:=hashed_work limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  have hk:=WordHashInteriorKernelCost.put_value_work value ready
  have hr:=return_work out
  have hm:=hashed_minimum limit frame destination heap scratch (live frame destination) key (word width 0) .value
  have ha:=hashed_abi limit frame destination heap scratch (live frame destination) key (word width 0) .value
  simp only [ready,hashed_store] at hk
  rw [ha.1,ha.2] at hk
  simp only [out,ready] at hr
  unfold putProfile WordHashABIBank.put
  dsimp only
  simp only [←hashed_erasure,←WordHashInteriorKernelCost.put_value_erasure]
  omega

def queryRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) : StackState width :=
  let ready:=hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  returnRaw (WordHashInteriorKernelCost.queryRaw ready)

def queryProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) : StackState width × Nat :=
  let ready:=hashedProfile limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  let out:=WordHashInteriorKernelCost.queryProfile ready.1
  let back:=returnProfile out.1
  (back.1,ready.2+out.2+back.2+2)

theorem query_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) : queryRaw limit frame destination heap scratch key state=(queryProfile limit frame destination heap scratch key state).1 := by
  simp only [queryRaw,queryProfile,←hashed_erasure,←WordHashInteriorKernelCost.query_profile_erasure,←return_erasure]

theorem query_result {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) :
    (returnedMachine (queryRaw limit frame destination heap scratch key state),returnedFuel (queryRaw limit frame destination heap scratch key state))=WordHashInteriorBank.query limit frame destination heap scratch key := by
  simp only [queryRaw,return_machine,return_fuel,WordHashInteriorKernelCost.queryRaw,hashed_store,WordHashInteriorBank.query]

theorem query_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) : (queryRaw limit frame destination heap scratch key state).words=state.words := by
  rfl

theorem query_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) :
    (queryProfile limit frame destination heap scratch key state).2≤4096*(WordHashABIBank.query limit frame destination heap scratch key).work := by
  let ready:=hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  let out:=WordHashInteriorKernelCost.queryRaw ready
  have hs:=hashed_work limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  have hk:=WordHashInteriorKernelCost.query_work ready
  have hr:=return_work out
  have hm:=hashed_minimum limit frame destination heap scratch (live frame destination) key (word width 0) .value
  have ha:=hashed_abi limit frame destination heap scratch (live frame destination) key (word width 0) .value
  simp only [ready,hashed_store] at hk
  rw [ha.1,ha.2] at hk
  simp only [out,ready] at hr
  unfold queryProfile WordHashABIBank.query
  dsimp only
  simp only [←hashed_erasure,←WordHashInteriorKernelCost.query_profile_erasure]
  omega

def unlinkRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) : StackState width :=
  let ready:=hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  returnRaw (WordHashInteriorKernelCost.unlinkChainRaw ready)

def unlinkProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) : StackState width × Nat :=
  let ready:=hashedProfile limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  let out:=WordHashInteriorKernelCost.chainProfile ready.1
  let back:=returnProfile out.1
  (back.1,ready.2+out.2+back.2+2)

theorem unlink_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) : unlinkRaw limit frame destination heap scratch key state=(unlinkProfile limit frame destination heap scratch key state).1 := by
  simp only [unlinkRaw,unlinkProfile,←hashed_erasure,←WordHashInteriorKernelCost.chain_profile_erasure,←return_erasure]

theorem unlink_result {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) :
    WordHashWordInsert.result (returnedMachine (unlinkRaw limit frame destination heap scratch key state))=WordHashInteriorBank.unlink limit frame destination heap scratch key := by
  simp only [unlinkRaw,return_machine,WordHashInteriorKernelCost.chain_store,hashed_store,WordHashInteriorBank.unlink]

theorem unlink_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) : (unlinkRaw limit frame destination heap scratch key state).words=state.words := by
  rw [unlinkRaw,return_words,WordHashInteriorKernelCost.chain_words]
  rfl

theorem unlink_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key : Word width) (state : StackState width) :
    (unlinkProfile limit frame destination heap scratch key state).2≤4096*(WordHashABIBank.unlink limit frame destination heap scratch key).work := by
  let ready:=hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  let out:=WordHashInteriorKernelCost.unlinkChainRaw ready
  have hs:=hashed_work limit frame destination heap scratch (live frame destination) key (word width 0) .value state
  have hk:=WordHashInteriorKernelCost.chain_work_comparison ready
  have hr:=return_work out
  have hm:=hashed_minimum limit frame destination heap scratch (live frame destination) key (word width 0) .value
  have ha:=hashed_abi limit frame destination heap scratch (live frame destination) key (word width 0) .value
  simp only [ready,hashed_store] at hk
  rw [ha.1,ha.2] at hk
  simp only [out,ready] at hr
  unfold unlinkProfile WordHashABIBank.unlink
  dsimp only
  simp only [←hashed_erasure,←WordHashInteriorKernelCost.chain_profile_erasure]
  omega

def plantRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (location key value : Word width) (state : StackState width) : StackState width :=
  let ready:=hashedRaw limit frame destination heap scratch key value location .fuel state
  returnRaw (WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordPlant.code) ready)

def plantProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (location key value : Word width) (state : StackState width) : StackState width × Nat :=
  let ready:=hashedProfile limit frame destination heap scratch key value location .fuel state
  let out:=WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordPlant.code) ready.1
  let back:=returnProfile out
  (back.1,ready.2+WordHashInteriorUnlinkCost.instructionWork (.wordCode WordHashWordPlant.code) ready.1+back.2+2)

theorem plant_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (location key value : Word width) (state : StackState width) : plantRaw limit frame destination heap scratch location key value state=(plantProfile limit frame destination heap scratch location key value state).1 := by
  simp only [plantRaw,plantProfile,←hashed_erasure,←return_erasure]

theorem plant_result {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (location key value : Word width) (state : StackState width) :
    WordHashWordInsert.result (returnedMachine (plantRaw limit frame destination heap scratch location key value state))=WordHashInteriorBank.plant limit frame destination heap scratch location key value := by
  simp only [plantRaw,return_machine,WordHashInteriorUnlinkCost.execute,hashed_store,WordHashInteriorBank.plant]

theorem plant_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (location key value : Word width) (state : StackState width) : (plantRaw limit frame destination heap scratch location key value state).words=state.words := rfl

theorem plant_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (location key value : Word width) (state : StackState width) :
    (plantProfile limit frame destination heap scratch location key value state).2≤4096*(WordHashABIBank.plant limit frame destination heap scratch location key value).work := by
  let ready:=hashedRaw limit frame destination heap scratch key value location .fuel state
  let out:=WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordPlant.code) ready
  have hs:=hashed_work limit frame destination heap scratch key value location .fuel state
  have hr:=return_work out
  have hm:=hashed_minimum limit frame destination heap scratch key value location .fuel
  have ha:=hashed_abi limit frame destination heap scratch key value location .fuel
  have he : WordHashInteriorUnlinkCost.instructionWork (.wordCode WordHashWordPlant.code) ready=
      (WordHashWordProgram.run (WordHashABIBank.hashed limit frame destination heap scratch key value location .fuel).context WordHashWordPlant.code
        (WordHashABIBank.hashed limit frame destination heap scratch key value location .fuel).machine).2 := by
    simp only [WordHashInteriorUnlinkCost.instructionWork,WordHashInteriorStore.exact_work,ready,hashed_store]
    rw [ha.1,ha.2]
  simp only [out,ready] at hr he
  unfold plantProfile WordHashABIBank.plant
  dsimp only
  simp only [←hashed_erasure]
  rw [he]
  omega

def closeRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (state : StackState width) : StackState width :=
  let ready:=setupRaw limit frame destination heap scratch (live frame destination) (word width 0) (word width 0) state
  returnRaw (WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordPlant.closeCode) ready)

def closeProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (state : StackState width) : StackState width × Nat :=
  let ready:=setupProfile limit frame destination heap scratch (live frame destination) (word width 0) (word width 0) state
  let out:=WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordPlant.closeCode) ready.1
  let back:=returnProfile out
  (back.1,ready.2+WordHashInteriorUnlinkCost.instructionWork (.wordCode WordHashWordPlant.closeCode) ready.1+back.2+2)

theorem close_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (state : StackState width) : closeRaw limit frame destination heap scratch state=(closeProfile limit frame destination heap scratch state).1 := by
  simp only [closeRaw,closeProfile,←setup_erasure,←return_erasure]

theorem close_result {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (state : StackState width) :
    WordHashWordInsert.result (returnedMachine (closeRaw limit frame destination heap scratch state))=WordHashInteriorBank.close limit frame destination heap scratch := by
  simp only [closeRaw,return_machine,WordHashInteriorUnlinkCost.execute,setup_store,WordHashInteriorBank.close]

theorem close_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (state : StackState width) : (closeRaw limit frame destination heap scratch state).words=state.words := rfl

theorem close_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (state : StackState width) :
    (closeProfile limit frame destination heap scratch state).2≤4096*(WordHashABIBank.close limit frame destination heap scratch).work := by
  let ready:=setupRaw limit frame destination heap scratch (live frame destination) (word width 0) (word width 0) state
  let out:=WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordPlant.closeCode) ready
  have hs:=setup_work limit frame destination heap scratch (live frame destination) (word width 0) (word width 0) state
  have hr:=return_work out
  have ha:=WordHashMaterializedSetup.assemble_erasure limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)
  have he : WordHashInteriorUnlinkCost.instructionWork (.wordCode WordHashWordPlant.closeCode) ready=
      (WordHashWordProgram.run (WordHashABICallSetup.assemble limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)).context WordHashWordPlant.closeCode
        (WordHashABICallSetup.assemble limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)).machine).2 := by
    simp only [WordHashInteriorUnlinkCost.instructionWork,WordHashInteriorStore.exact_work,ready,setup_store]
    change (WordHashWordProgram.run (WordHashMaterializedSetup.assemble limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)).context WordHashWordPlant.closeCode
      (WordHashMaterializedSetup.assemble limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)).machine).2=_
    rw [ha.1,ha.2.2]
  simp only [out,ready] at hr he
  unfold closeProfile WordHashABIBank.close
  dsimp only
  simp only [←setup_erasure]
  rw [he]
  omega

def refreshRaw {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (state : StackState width) : StackState width :=
  let input:=WordHashInteriorPorts.source frame bank scratch
  let incoming:=WordHashCallerIngress.run input WordHashCallerIngress.program ⟨state.store.registers,bank.memory⟩
  let loaded:=WordHashFlatCaller.run WordHashInteriorPorts.loadCode incoming
  {state with store:=WordHashFlatABI.run (WordHashABIBank.refreshCode destination) loaded}

def refreshProfile {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (state : StackState width) : StackState width × Nat :=
  let input:=WordHashInteriorPorts.source frame bank scratch
  let incoming:=WordHashCallerIngress.charged input WordHashCallerIngress.program ⟨state.store.registers,bank.memory⟩
  let loaded:=WordHashFlatCaller.charged WordHashInteriorPorts.loadCode incoming.1
  let out:=WordHashFlatABI.charged (WordHashABIBank.refreshCode destination) loaded.1
  ({state with store:=out.1},incoming.2+loaded.2+out.2+2)

theorem refresh_erasure {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (state : StackState width) : refreshRaw frame destination bank scratch state=(refreshProfile frame destination bank scratch state).1 := by
  simp only [refreshRaw,refreshProfile,←WordHashCallerIngress.run_erasure,←WordHashFlatCaller.run_erasure,←WordHashFlatABI.run_erasure]

theorem refresh_store {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (state : StackState width) : (refreshRaw frame destination bank scratch state).store=WordHashInteriorPorts.refreshStore frame destination bank scratch := by
  unfold refreshRaw WordHashInteriorPorts.refreshStore WordHashInteriorPorts.loaded WordHashInteriorPorts.incoming
  dsimp only
  simpa only [WordHashInteriorPorts.source,WordHashMaterializedSetup.source] using congrArg
    (fun incoming=>WordHashFlatABI.run (WordHashABIBank.refreshCode destination) (WordHashFlatCaller.run WordHashInteriorPorts.loadCode incoming))
    (initialize_all_equal (WordHashInteriorPorts.source frame bank scratch) state.store.registers)

theorem refresh_frame {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (state : StackState width) :
    (WordHashFlatABI.view (refreshRaw frame destination bank scratch state).store).frame=WordHashInteriorBank.refresh frame destination bank scratch := by
  rw [refresh_store]
  rfl

theorem refresh_words {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (state : StackState width) : (refreshRaw frame destination bank scratch state).words=state.words := rfl

theorem refresh_charge {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (state : StackState width) : (refreshProfile frame destination bank scratch state).2≤252 := by
  have hi:=WordHashCallerIngress.initialize_work (WordHashInteriorPorts.source frame bank scratch)
    (⟨state.store.registers,bank.memory⟩ : WordHashFlatCaller.Store width)
  have hl : ∀ input : WordHashFlatCaller.Store width,(WordHashFlatCaller.charged WordHashInteriorPorts.loadCode input).2≤7 := by
    intro input
    exact WordHashFlatCaller.work_bound WordHashInteriorPorts.loadCode input
  have hr : ∀ input : WordHashFlatCaller.Store width,(WordHashFlatABI.charged (WordHashABIBank.refreshCode destination) input).2≤5 := by
    intro input
    have h:=WordHashFlatABI.work_bound (WordHashABIBank.refreshCode destination) input
    have he : WordHashMachineABI.bound (WordHashABIBank.refreshCode destination)=5 := by cases destination <;> rfl
    rw [he] at h
    exact h
  unfold refreshProfile
  dsimp only
  have hload:=hl (WordHashCallerIngress.charged (WordHashInteriorPorts.source frame bank scratch) WordHashCallerIngress.program ⟨state.store.registers,bank.memory⟩).1
  have hout:=hr (WordHashFlatCaller.charged WordHashInteriorPorts.loadCode
    (WordHashCallerIngress.charged (WordHashInteriorPorts.source frame bank scratch) WordHashCallerIngress.program ⟨state.store.registers,bank.memory⟩).1).1
  omega

theorem refresh_work {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (state : StackState width) :
    (refreshProfile frame destination bank scratch state).2≤4096*(WordHashABIBank.refresh frame destination bank scratch).2 := by
  have h:=refresh_charge frame destination bank scratch state
  rw [(WordHashABIBank.refresh_refinement frame destination bank scratch).2]
  omega
end DynamicLexBFS.WordHashInteriorBankCost
