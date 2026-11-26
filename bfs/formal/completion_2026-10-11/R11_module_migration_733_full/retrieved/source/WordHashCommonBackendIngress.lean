module
public import WordHashCommonBackendHash

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendIngress
open WordHashLookupPacket (Word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCallerIngress (Source Input Instruction)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

deriving instance DecidableEq for Source

def sources : List Source :=
  WordHashCallerIR.fields.map Source.frame ++ WordHashCallerIR.registers.map Source.packet ++
    [.start,.capacity,.initialized,.live].map Source.argument

theorem sources_complete (source : Source) : source∈sources := by
  cases source with
  | frame field => cases field <;> decide
  | packet field => cases field <;> decide
  | argument field => cases field <;> decide

theorem sources_length : sources.length=29 := rfl

structure CoreState (cfg : WordHashCommonLayout.Layout) where
  backend : WordHashCommonBackendMachine.CoreState cfg
  incoming : Source → Word (width cfg)

abbrev State (dataWidth : Nat) := CoreState (layout dataWidth budget)

inductive CPURegister where
  | existing (register : WordHashCommonBackendMachine.CPURegister)
  | incoming (source : Source)
  deriving DecidableEq

def registers : List CPURegister := WordHashCommonBackendMachine.registers.map CPURegister.existing ++ sources.map CPURegister.incoming

theorem registers_complete (register : CPURegister) : register∈registers := by
  cases register with
  | existing register =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨register,WordHashCommonBackendMachine.registers_complete register,rfl⟩)
  | incoming source => exact List.mem_append_right _ (List.mem_map.mpr ⟨source,sources_complete source,rfl⟩)

theorem registers_length : registers.length=50 := by
  simp only [registers,List.length_append,List.length_map,WordHashCommonBackendMachine.registers_length,sources_length]

def InputRep {dataWidth : Nat} (state : State dataWidth) (input : Input dataWidth) : Prop :=
  ∀ source,state.incoming source=WordHashCommonRAM.data (layout dataWidth budget) (WordHashCallerIngress.read input source)

-- One common-word CPU move from an explicit incoming register to scratch.
def load (dataWidth : Nat) (source : Source) (state : State dataWidth) : State dataWidth × Nat :=
  ({state with backend:=WordHashCommonBackendMachine.put state.backend .value (state.incoming source)},1)

def instruction (dataWidth : Nat) (code : Instruction) (state : State dataWidth) : State dataWidth × Nat :=
  let loaded:=load dataWidth code.2 state
  let written:=WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.writeRegister dataWidth code.1) loaded.1.backend
  ({loaded.1 with backend:=written.1},loaded.2+written.2)

theorem instruction_input (dataWidth : Nat) (code : Instruction) (state : State dataWidth) :
    (instruction dataWidth code state).1.incoming=state.incoming := rfl

theorem instruction_count (dataWidth : Nat) (code : Instruction) (state : State dataWidth) :
    (instruction dataWidth code state).2≤6 := by
  have hw:=WordHashCommonBackendActions.write_register_count dataWidth code.1 (load dataWidth code.2 state).1.backend
  change 1+_≤6
  omega

theorem instruction_refines (dataWidth : Nat) (code : Instruction) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical)
    (cache : Cache dataWidth state.backend) (hi : InputRep state input) :
    CoreRep dataWidth (instruction dataWidth code state).1.backend
      {physical with store:=WordHashFlatCaller.write physical.store code.1 (WordHashCallerIngress.read input code.2)} ∧
    Cache dataWidth (instruction dataWidth code state).1.backend ∧ InputRep (instruction dataWidth code state).1 input := by
  obtain ⟨address,value,hr⟩:=h
  have hl : WordHashCommonBackendRepresentation.Rep dataWidth (load dataWidth code.2 state).1.backend
      (WordHashCommonBackendWrites.referencePut ⟨physical,address,value⟩ .value (WordHashCallerIngress.read input code.2)) := by
    change WordHashCommonBackendRepresentation.Rep dataWidth
      (WordHashCommonBackendMachine.put state.backend .value (state.incoming code.2)) _
    rw [hi code.2]
    exact WordHashCommonBackendWrites.put_rep state.backend ⟨physical,address,value⟩ hr .value _
  have hc : Cache dataWidth (load dataWidth code.2 state).1.backend :=
    WordHashCommonBackendSnapshot.private_cache state.backend _ cache .value (state.incoming code.2) rfl
  have hw:=WordHashCommonBackendAtomic.write_register_refines dataWidth code.1 _ _ hl hc
  exact ⟨WordHashCommonBackendCore.full_core dataWidth _ _ hw.1,hw.2,hi⟩

def run (dataWidth : Nat) : List Instruction → State dataWidth → State dataWidth
  | [],state => state
  | first::rest,state => run dataWidth rest (instruction dataWidth first state).1

def profile (dataWidth : Nat) : List Instruction → State dataWidth → State dataWidth × Nat
  | [],state => (state,0)
  | first::rest,state =>
    let next:=instruction dataWidth first state
    let returned:=profile dataWidth rest next.1
    (returned.1,next.2+returned.2)

theorem run_eq_profile (dataWidth : Nat) (code : List Instruction) (state : State dataWidth) :
    run dataWidth code state=(profile dataWidth code state).1 := by
  induction code generalizing state with
  | nil => rfl
  | cons first rest ih => exact ih (instruction dataWidth first state).1

theorem run_correct_cost (dataWidth : Nat) (code : List Instruction) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical)
    (cache : Cache dataWidth state.backend) (hi : InputRep state input) :
    CoreRep dataWidth (run dataWidth code state).backend (WordHashPhysicalCaller.ingress input code physical) ∧
    Cache dataWidth (run dataWidth code state).backend ∧ InputRep (run dataWidth code state) input ∧
    (profile dataWidth code state).2≤6*code.length := by
  induction code generalizing state physical with
  | nil => exact ⟨h,cache,hi,Nat.le_refl 0⟩
  | cons first rest ih =>
    have hf:=instruction_refines dataWidth first state input physical h cache hi
    have hr:=ih (instruction dataWidth first state).1 _ hf.1 hf.2.1 hf.2.2
    refine ⟨hr.1,hr.2.1,hr.2.2.1,?_⟩
    have hc:=instruction_count dataWidth first state
    have ht:=hr.2.2.2
    change _+_≤6*(rest.length+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega

theorem whole_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical)
    (cache : Cache dataWidth state.backend) (hi : InputRep state input) :
    CoreRep dataWidth (run dataWidth WordHashCallerIngress.program state).backend
      (WordHashPhysicalCaller.ingress input WordHashCallerIngress.program physical) ∧
    Cache dataWidth (run dataWidth WordHashCallerIngress.program state).backend ∧
    InputRep (run dataWidth WordHashCallerIngress.program state) input ∧
    (profile dataWidth WordHashCallerIngress.program state).2≤474 := by
  have hp:=run_correct_cost dataWidth WordHashCallerIngress.program state input physical h cache hi
  rw [WordHashCallerIngress.program_length] at hp
  exact hp

end DynamicLexBFS.WordHashCommonBackendIngress
