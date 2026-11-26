module
public import WordHashCommonBackendCPUFrameRead

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMOutputMachine
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width)
open WordHashFrameReadProgram (Field get put)
open WordHashFlatControl (Frame)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

abbrev Wide (dataWidth : Nat) := Word (width (layout dataWidth budget))

def mapFrame {small large : Nat} (convert : Word small→Word large) (frame : Frame small) : Frame large :=
  ⟨convert frame.tag,convert frame.source,convert frame.destination,convert frame.oldCapacity,
    convert frame.newCapacity,convert frame.firstReserved,convert frame.secondReserved,
    convert frame.head,convert frame.count,convert frame.otherHead,convert frame.otherCount,
    convert frame.firstBits,convert frame.firstSalt,convert frame.secondBits,convert frame.secondSalt⟩

theorem map_put {small large : Nat} (convert : Word small→Word large) (frame : Frame small)
    (field : Field) (value : Word small) :
    mapFrame convert (put frame field value)=put (mapFrame convert frame) field (convert value) := by
  cases field <;> rfl

theorem get_map {small large : Nat} (convert : Word small→Word large) (frame : Frame small) (field : Field) :
    get (mapFrame convert frame) field=convert (get frame field) := by
  cases field <;> rfl

theorem put_overwrite {dataWidth : Nat} (frame : Frame dataWidth) (field : Field) (first second : Word dataWidth) :
    put (put frame field first) field second=put frame field second := by
  cases field <;> rfl

theorem data_width (dataWidth : Nat) : dataWidth≤width (layout dataWidth budget) := by
  have field : (layout dataWidth budget).dataWidth=dataWidth := by
    unfold WordHashCommonROMLayout.layout
    rfl
  have actual:=WordHashCommonLayout.data_width (layout dataWidth budget)
  rw [field] at actual
  exact actual

def embedFrame (dataWidth : Nat) (frame : Frame dataWidth) : Frame (width (layout dataWidth budget)) :=
  mapFrame (WordHashCommonWord.embed (data_width dataWidth)) frame

def lowerFrame (dataWidth : Nat) (frame : Frame (width (layout dataWidth budget))) : Frame dataWidth :=
  mapFrame (WordHashCommonWord.lower dataWidth) frame

def valueAddress (dataWidth : Nat) : Wide dataWidth :=
  WordHashCommonBackendCPUStorage.address dataWidth (WordHashCommonBackendCPUFields.register (.extra .value))

def dataMask (dataWidth : Nat) : Wide dataWidth := word _ (2^dataWidth-1)

theorem mask_lower (dataWidth : Nat) (value : Wide dataWidth) :
    WordHashCommonCode.bitAnd value (dataMask dataWidth)=
      WordHashCommonWord.embed (data_width dataWidth) (WordHashCommonWord.lower dataWidth value) := by
  have original : word (width (layout dataWidth budget)) value.val=value := by
    apply Fin.ext
    exact WordHashLookupPacket.word_value _ _ value.isLt
  calc
    _=WordHashCommonWord.mask dataWidth value := by
      have field : (layout dataWidth budget).dataWidth=dataWidth := by
        unfold WordHashCommonROMLayout.layout
        rfl
      have actual:=WordHashCommonCode.bitAnd_mask (layout dataWidth budget) value
      rw [field] at actual
      exact actual
    _=WordHashCommonWord.mask dataWidth (word (width (layout dataWidth budget)) value.val) :=
      congrArg (WordHashCommonWord.mask dataWidth) original.symm
    _=WordHashCommonWord.embed (data_width dataWidth) (word dataWidth value.val) :=
      WordHashCommonWord.mask_word (data_width dataWidth) value.val
    _=WordHashCommonWord.embed (data_width dataWidth) (WordHashCommonWord.lower dataWidth value) := by rfl

-- Seventeen extra, fixed word registers: fifteen frame outputs and two auxiliaries.
-- They are disjoint from the existing CPU register bank by construction.
structure Registers (dataWidth : Nat) where
  frame : Frame (width (layout dataWidth budget))
  address : Wide dataWidth
  mask : Wide dataWidth

structure State (dataWidth : Nat) where
  cpu : WordHashCommonMetadataMachine.State (layout dataWidth budget)
  output : Registers dataWidth

inductive Atom (dataWidth : Nat) where
  | literal (field : Field) (value : Wide dataWidth)
  | address (value : Wide dataWidth)
  | load (field : Field)
  | maskLiteral (value : Wide dataWidth)
  | bitAnd (field : Field)

def atom {dataWidth : Nat} (instruction : Atom dataWidth) (state : State dataWidth) : State dataWidth :=
  match instruction with
  | .literal field value => {state with output:={state.output with frame:=put state.output.frame field value}}
  | .address value => {state with output:={state.output with address:=value}}
  | .load field => {state with output:={state.output with frame:=put state.output.frame field (state.cpu.core.memory state.output.address)}}
  | .maskLiteral value => {state with output:={state.output with mask:=value}}
  | .bitAnd field => {state with output:={state.output with frame:=(put state.output.frame field
      (WordHashCommonCode.bitAnd (get state.output.frame field) state.output.mask))}}

theorem atom_cpu (dataWidth : Nat) (instruction : Atom dataWidth) (state : State dataWidth) :
    (atom instruction state).cpu=state.cpu := by
  cases instruction <;> rfl

def captured (dataWidth : Nat) (field : Field) (state : State dataWidth) : State dataWidth :=
  {state with output:=⟨put state.output.frame field
    (WordHashCommonCode.bitAnd (state.cpu.core.memory (valueAddress dataWidth)) (dataMask dataWidth)),
    valueAddress dataWidth,dataMask dataWidth⟩}

theorem captured_frame (dataWidth : Nat) (field : Field) (state : State dataWidth) (frame : Frame dataWidth)
    (before : state.output.frame=embedFrame dataWidth frame) :
    (captured dataWidth field state).output.frame=embedFrame dataWidth
      (put frame field (WordHashCommonWord.lower dataWidth (state.cpu.core.memory (valueAddress dataWidth)))) := by
  simp only [captured,before,embedFrame,map_put,mask_lower]

end DynamicLexBFS.WordHashCommonBackendRAMOutputMachine
