module
public import WordHashFlatCaller
public import WordHashCallerSetup

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCallerIngress
open WordHashLookupPacket WordHashFlatControl
open WordHashCallerIR (Location)
open WordHashFrameReadProgram (Field)
open WordHashWordProgram (Meta)
open WordHashFlatCaller (Store)
-- Current incoming procedure words, not a supplied ready/future frame.
structure Input (width : Nat) where
  limit : Word width
  frame : Frame width
  heap : Word width → Word width
  packet : Packet width
  fuel : Word width
  value : Word width
  next : Word width
inductive Source where
  | frame (field : Field)
  | packet (field : WordHashScalarLanguage.Reg)
  | argument (field : Meta)
def read {width : Nat} (input : Input width) : Source → Word width
  | .frame field => WordHashFrameReadProgram.get input.frame field
  | .packet field => WordHashScalarLanguage.get input.packet field
  | .argument .start => input.fuel
  | .argument .capacity => input.value
  | .argument .initialized => input.next
  | .argument .live => input.limit
def contextSource : Meta → Source
  | .start => .packet .control
  | .capacity => .packet .fuel
  | .initialized => .packet .cursor
  | .live => .packet .query
def sourceFor : Location → Source
  | .frame _ field => .frame field
  | .packet _ field => .packet field
  | .argument field => .argument field
  | .input field | .context field => contextSource field
  | .parameter .bits => .packet .key
  | .parameter .salt => .packet .value
abbrev Instruction := Location × Source
-- A fixed 79-instruction program; source operand selection is static.
def program : List Instruction := WordHashCallerLayout.locations.map (fun location=>(location,sourceFor location))
def run {width : Nat} (input : Input width) : List Instruction → Store width → Store width
  | [],state => state
  | instruction::rest,state => run input rest (WordHashFlatCaller.write state instruction.1 (read input instruction.2))
def charged {width : Nat} (input : Input width) : List Instruction → Store width → Store width × Nat
  | [],state => (state,1)
  | instruction::rest,state =>
    let next:=charged input rest (WordHashFlatCaller.write state instruction.1 (read input instruction.2))
    (next.1,3+next.2)
theorem run_erasure {width : Nat} (input : Input width) (code : List Instruction) (state : Store width) :
    run input code state=(charged input code state).1 := by
  induction code generalizing state with
  | nil => rfl
  | cons instruction rest ih => simp only [run,charged,ih]
theorem work {width : Nat} (input : Input width) (code : List Instruction) (state : Store width) :
    (charged input code state).2=3*code.length+1 := by
  induction code generalizing state with
  | nil => rfl
  | cons instruction rest ih => simp only [charged,List.length_cons,ih];omega
theorem register_output {width : Nat} (input : Input width) (destinations : List Location) (state : Store width) (location : Location) :
    (run input (destinations.map (fun destination=>(destination,sourceFor destination))) state).registers location=
      if location∈destinations then read input (sourceFor location) else state.registers location := by
  induction destinations generalizing state with
  | nil => simp only [List.map_nil,run,List.not_mem_nil,ite_false]
  | cons destination rest ih =>
    simp only [List.map_cons,run,ih,WordHashFlatCaller.write,WordHashCallerLayout.write,List.mem_cons]
    by_cases he : location=destination <;> by_cases hm : location∈rest <;> simp [he,hm]
theorem heap_output {width : Nat} (input : Input width) (code : List Instruction) (state : Store width) :
    (run input code state).heap=state.heap := by
  induction code generalizing state with
  | nil => rfl
  | cons instruction rest ih => simp only [run,ih,WordHashFlatCaller.write]
theorem source_matches {width : Nat} (input : Input width) (destination : Bool) (location : Location) :
    read input (sourceFor location)=WordHashCallerIR.get
      (WordHashCallerSetup.initial input.limit input.frame destination input.heap input.packet input.fuel input.value input.next) location := by
  cases location with
  | frame bank field => cases bank <;> rfl
  | packet saved field => cases saved <;> rfl
  | argument field => cases field <;> rfl
  | input field => cases field <;> rfl
  | context field => cases field <;> rfl
  | parameter field => cases field <;> rfl
theorem initialize_output {width : Nat} (input : Input width) (destination : Bool) (scratch : WordHashCallerLayout.Registers width) :
    WordHashFlatCaller.decode (run input program ⟨scratch,input.heap⟩)=
      WordHashCallerSetup.initial input.limit input.frame destination input.heap input.packet input.fuel input.value input.next := by
  apply WordHashCallerLayout.state_ext
  · intro location
    dsimp only [WordHashFlatCaller.decode,program]
    rw [WordHashCallerLayout.get_decode,register_output,ite_eq_left (WordHashCallerLayout.locations_complete location)]
    exact source_matches input destination location
  · exact heap_output input program ⟨scratch,input.heap⟩
theorem program_length : program.length=79 := by rw [program,List.length_map,WordHashCallerLayout.location_count]
theorem initialize_work {width : Nat} (input : Input width) (state : Store width) : (charged input program state).2=238 := by
  rw [work,program_length]
def initializeStore {width : Nat} (input : Input width) : Store width :=
  run input program ⟨fun _=>word width 0,input.heap⟩
theorem initialized {width : Nat} (input : Input width) :
    WordHashFlatCaller.decode (initializeStore input)=
      WordHashCallerSetup.initial input.limit input.frame false input.heap input.packet input.fuel input.value input.next :=
  initialize_output input false _

def returnLocations : List Location := WordHashCallerIR.fields.map (Location.frame .returned)
def returnProgram : List Instruction := returnLocations.map (fun location=>(location,sourceFor location))
theorem return_output {width : Nat} (input : Input width) (state : Store width) :
    WordHashFlatCaller.decode (run input returnProgram state)={WordHashFlatCaller.decode state with returned:=input.frame} := by
  apply WordHashCallerLayout.state_ext
  · intro location
    dsimp only [WordHashFlatCaller.decode,returnProgram]
    rw [WordHashCallerLayout.get_decode,register_output]
    cases location with
    | frame bank field => cases bank <;> cases field <;> simp [returnLocations,WordHashCallerIR.fields,sourceFor,read,WordHashCallerIR.get,WordHashFrameReadProgram.get] <;> rfl
    | packet saved field => cases saved <;> simp [returnLocations,WordHashCallerIR.fields,WordHashCallerIR.get ] <;> exact (WordHashCallerLayout.get_decode state.registers state.heap _).symm
    | argument field => simp [returnLocations,WordHashCallerIR.fields,WordHashCallerIR.get ] <;> exact (WordHashCallerLayout.get_decode state.registers state.heap _).symm
    | input field => simp [returnLocations,WordHashCallerIR.fields,WordHashCallerIR.get ] <;> exact (WordHashCallerLayout.get_decode state.registers state.heap _).symm
    | context field => simp [returnLocations,WordHashCallerIR.fields,WordHashCallerIR.get ] <;> exact (WordHashCallerLayout.get_decode state.registers state.heap _).symm
    | parameter field => simp [returnLocations,WordHashCallerIR.fields,WordHashCallerIR.get ] <;> exact (WordHashCallerLayout.get_decode state.registers state.heap _).symm
  · exact heap_output input returnProgram state
theorem return_work {width : Nat} (input : Input width) (state : Store width) : (charged input returnProgram state).2=46 := by rw [work];rfl
end DynamicLexBFS.WordHashCallerIngress
