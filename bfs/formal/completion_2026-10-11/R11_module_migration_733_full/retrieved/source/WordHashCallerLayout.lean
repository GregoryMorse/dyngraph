module
public import WordHashCallerIR

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCallerLayout
open WordHashLookupPacket WordHashFlatControl WordHashCallerIR
open WordHashFrameReadProgram (Field)
open WordHashWordProgram (Context Meta)
open WordHashMachineABI (Parameter)
deriving instance DecidableEq for Field
deriving instance DecidableEq for WordHashScalarLanguage.Reg
deriving instance DecidableEq for Meta
deriving instance DecidableEq for Parameter
deriving instance DecidableEq for Bank
deriving instance DecidableEq for Location
abbrev Registers (width : Nat) := Location → Word width
def locations : List Location :=
  [.current,.saved,.returned].flatMap (fun bank=>fields.map (Location.frame bank)) ++
  [false,true].flatMap (fun saved=>registers.map (Location.packet saved)) ++
  [.start,.capacity,.initialized,.live].map Location.argument ++
  [.start,.capacity,.initialized,.live].map Location.input ++
  [.start,.capacity,.initialized,.live].map Location.context ++
  [.bits,.salt].map Location.parameter
theorem location_count : locations.length=79 := rfl
theorem locations_nodup : locations.Nodup := by decide
theorem locations_complete (location : Location) : location∈locations := by
  cases location with
  | frame bank field => cases bank <;> cases field <;> decide
  | packet saved field => cases saved <;> cases field <;> decide
  | argument field => cases field <;> decide
  | input field => cases field <;> decide
  | context field => cases field <;> decide
  | parameter field => cases field <;> decide
def frameView {width : Nat} (values : Registers width) (bank : Bank) : Frame width :=
  ⟨values (.frame bank .tag),values (.frame bank .source),values (.frame bank .destination),
   values (.frame bank .oldCapacity),values (.frame bank .newCapacity),values (.frame bank .firstReserved),
   values (.frame bank .secondReserved),values (.frame bank .head),values (.frame bank .count),
   values (.frame bank .otherHead),values (.frame bank .otherCount),values (.frame bank .firstBits),
   values (.frame bank .firstSalt),values (.frame bank .secondBits),values (.frame bank .secondSalt)⟩
def packetView {width : Nat} (values : Registers width) (saved : Bool) : Packet width :=
  ⟨values (.packet saved .control),values (.packet saved .fuel),values (.packet saved .cursor),
   values (.packet saved .query),values (.packet saved .nodeTag),values (.packet saved .key),
   values (.packet saved .value),values (.packet saved .next),values (.packet saved .answerTag),values (.packet saved .answer)⟩
def contextView {width : Nat} (values : Registers width) (scope : Meta → Location) : Context width :=
  ⟨values (scope .start),values (scope .capacity),values (scope .initialized),values (scope .live)⟩
-- Views are the representation relation, not an instruction that copies RAM.
def decode {width : Nat} (values : Registers width) (heap : Word width → Word width) : State width :=
  ⟨⟨contextView values Location.input,contextView values Location.context,
      ⟨values (.parameter .bits),values (.parameter .salt)⟩,packetView values false,frameView values .current,heap⟩,
    contextView values Location.argument,frameView values .saved,packetView values true,frameView values .returned⟩
theorem get_decode {width : Nat} (values : Registers width) (heap : Word width → Word width) (location : Location) :
    WordHashCallerIR.get (decode values heap) location=values location := by
  cases location with
  | frame bank field => cases bank <;> cases field <;> rfl
  | packet saved field => cases saved <;> cases field <;> rfl
  | argument field => cases field <;> rfl
  | input field => cases field <;> rfl
  | context field => cases field <;> rfl
  | parameter field => cases field <;> rfl
theorem decode_encode {width : Nat} (state : State width) : decode (WordHashCallerIR.get state) state.active.heap=state := by rfl
theorem state_ext {width : Nat} (left right : State width)
    (h : ∀ location,WordHashCallerIR.get left location=WordHashCallerIR.get right location) (hh : left.active.heap=right.active.heap) : left=right := by
  have he : WordHashCallerIR.get left=WordHashCallerIR.get right:=funext h
  rw [←decode_encode left,←decode_encode right,he,hh]
def write {width : Nat} (values : Registers width) (location : Location) (value : Word width) : Registers width :=
  fun other=>if other=location then value else values other
theorem frame_get_put {width : Nat} (frame : Frame width) (field other : Field) (value : Word width) :
    WordHashFrameReadProgram.get (WordHashFrameReadProgram.put frame field value) other=
      if other=field then value else WordHashFrameReadProgram.get frame other := by
  cases field <;> cases other <;> rfl
theorem packet_get_put {width : Nat} (packet : Packet width) (field other : WordHashScalarLanguage.Reg) (value : Word width) :
    WordHashScalarLanguage.get (WordHashScalarLanguage.put packet field value) other=
      if other=field then value else WordHashScalarLanguage.get packet other := by
  cases field <;> cases other <;> rfl
theorem context_get_put {width : Nat} (context : Context width) (field other : Meta) (value : Word width) :
    WordHashWordProgram.contextGet (WordHashMachineABI.contextPut context field value) other=
      if other=field then value else WordHashWordProgram.contextGet context other := by
  cases field <;> cases other <;> rfl
theorem parameter_get_put {width : Nat} (parameters : WordHashSeedMetadata.Params width) (field other : Parameter) (value : Word width) :
    WordHashMachineABI.parameterGet (WordHashMachineABI.parameterPut parameters field value) other=
      if other=field then value else WordHashMachineABI.parameterGet parameters other := by
  cases field <;> cases other <;> rfl
theorem get_put {width : Nat} (state : State width) (location other : Location) (value : Word width) :
    WordHashCallerIR.get (WordHashCallerIR.put state location value) other=write (WordHashCallerIR.get state) location value other := by
  cases location <;> cases other <;>
    simp only [WordHashCallerIR.get,WordHashCallerIR.put,write]
  all_goals repeat' first | rfl | (split <;> try simp_all [frame_get_put,packet_get_put,context_get_put,parameter_get_put])
theorem heap_put {width : Nat} (state : State width) (location : Location) (value : Word width) :
    (WordHashCallerIR.put state location value).active.heap=state.active.heap := by
  cases location with
  | frame bank field => cases bank <;> rfl
  | packet saved field => cases saved <;> rfl
  | argument | input | context | parameter => rfl
theorem decode_write {width : Nat} (values : Registers width) (heap : Word width → Word width) (location : Location) (value : Word width) :
    decode (write values location value) heap=WordHashCallerIR.put (decode values heap) location value := by
  apply state_ext
  · intro other
    rw [get_decode,get_put]
    simp only [write,get_decode]
  · rw [heap_put];rfl
end DynamicLexBFS.WordHashCallerLayout
