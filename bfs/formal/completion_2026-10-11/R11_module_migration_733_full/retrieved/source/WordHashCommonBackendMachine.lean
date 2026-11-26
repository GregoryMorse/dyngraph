module
public import WordHashCommonROMNativeCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendMachine
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width)
open WordHashCommonPrimitive (Register Comparison Event)
open WordHashInteriorUnlinkCost (SavedField)

deriving instance DecidableEq for SavedField

inductive Field where
  | sp | saved (field : SavedField) | cursor | address | value
  deriving DecidableEq

def fields : List Field := [.sp,.saved .address,.saved .next,.saved .key,.saved .value,.cursor,.address,.value]

theorem fields_complete (field : Field) : field∈fields := by
  cases field with
  | saved field => cases field <;> decide
  | sp | cursor | address | value => decide

theorem fields_length : fields.length=8 := rfl

structure CoreState (cfg : WordHashCommonLayout.Layout) where
  machine : WordHashCommonMetadataMachine.State cfg
  extra : Field → Word (width cfg)

abbrev State (dataWidth : Nat) := CoreState (layout dataWidth budget)

inductive CPURegister where
  | existing (register : WordHashCommonMetadataMachine.PrivateRegister)
  | extra (field : Field)
  deriving DecidableEq

def registers : List CPURegister := WordHashCommonMetadataMachine.registers.map CPURegister.existing ++ fields.map CPURegister.extra

theorem registers_complete (register : CPURegister) : register∈registers := by
  cases register with
  | existing register =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨register,WordHashCommonMetadataMachine.registers_complete register,rfl⟩
  | extra field =>
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨field,fields_complete field,rfl⟩

theorem registers_length : registers.length=21 := by
  simp only [registers,List.length_append,List.length_map,WordHashCommonMetadataMachine.registers_length,fields_length]

def put {dataWidth : Nat} (state : State dataWidth) (destination : Field)
    (value : Word (width (layout dataWidth budget))) : State dataWidth :=
  {state with extra:=fun field=>if field=destination then value else state.extra field}

theorem put_same {dataWidth : Nat} (state : State dataWidth) (destination : Field)
    (value : Word (width (layout dataWidth budget))) : (put state destination value).extra destination=value := by
  simp only [put,ite_true]

theorem put_other {dataWidth : Nat} (state : State dataWidth) (destination target : Field)
    (value : Word (width (layout dataWidth budget))) (different : target≠destination) :
    (put state destination value).extra target=state.extra target := by simp only [put,different,ite_false]

inductive Program (dataWidth : Nat) where
  | core (program : WordHashCommonMetadataMachine.Program (layout dataWidth budget))
  | read (source : Field) (destination : Register)
  | capture (destination : Field) (source : Register)
  | sequence (first second : Program dataWidth)
  | branch (comparison : Comparison) (left right : Register) (yes no : Program dataWidth)
  | callback (entry : WordHashCommonFamily.Entry)

def execute {dataWidth : Nat} : Program dataWidth → State dataWidth → State dataWidth × Nat
  | .core program,state =>
    let result:=WordHashCommonMetadataMachine.execute program state.machine
    ({state with machine:=result.1},result.2.length)
  | .read source destination,state =>
    ({state with machine:={state.machine with core:=WordHashCommonPrimitive.put state.machine.core destination (state.extra source)}},[Event.move].length)
  | .capture destination source,state => (put state destination (state.machine.core.registers source),[Event.move].length)
  | .sequence first second,state =>
    let before:=execute first state
    let after:=execute second before.1
    (after.1,before.2+after.2)
  | .branch comparison left right yes no,state =>
    let selected:=if WordHashCommonPrimitive.compare comparison (state.machine.core.registers left) (state.machine.core.registers right)
      then execute yes state else execute no state
    (selected.1,1+selected.2)
  | .callback entry,state =>
    let result:=WordHashCommonROMNativeCall.invoke dataWidth entry state.machine
    ({state with machine:=result.1},result.2)

theorem core_memory (dataWidth : Nat) (program : WordHashCommonMetadataMachine.Program (layout dataWidth budget)) (state : State dataWidth) :
    (execute (.core program) state).1.machine.core.memory=(WordHashCommonMetadataMachine.execute program state.machine).1.core.memory := rfl

theorem core_extra (dataWidth : Nat) (program : WordHashCommonMetadataMachine.Program (layout dataWidth budget)) (state : State dataWidth) :
    (execute (.core program) state).1.extra=state.extra := rfl

theorem sequence_state {dataWidth : Nat} (first second : Program dataWidth) (state : State dataWidth) :
    (execute (.sequence first second) state).1=(execute second (execute first state).1).1 := rfl

theorem sequence_count {dataWidth : Nat} (first second : Program dataWidth) (state : State dataWidth) :
    (execute (.sequence first second) state).2=(execute first state).2+(execute second (execute first state).1).2 := rfl

theorem callback_extra (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : State dataWidth) :
    (execute (.callback entry) state).1.extra=state.extra := rfl

theorem callback_memory (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : State dataWidth) :
    (execute (.callback entry) state).1.machine.core.memory=(WordHashCommonROMNativeCall.invoke dataWidth entry state.machine).1.core.memory := rfl

theorem callback_count (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : State dataWidth) :
    (execute (.callback entry) state).2=(WordHashCommonROMNativeCall.invoke dataWidth entry state.machine).2 := rfl

end DynamicLexBFS.WordHashCommonBackendMachine
