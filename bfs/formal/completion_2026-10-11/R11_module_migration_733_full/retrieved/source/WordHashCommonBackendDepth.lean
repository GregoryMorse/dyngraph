module
public import WordHashCommonBackendUnlinkLocal

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendDepth
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonPrimitive (Register)

structure CoreState (cfg : Layout) where
  backend : WordHashCommonBackendMachine.CoreState cfg
  depth : Word (width cfg)

abbrev State (dataWidth : Nat) := CoreState (layout dataWidth budget)

inductive CPURegister where
  | existing (register : WordHashCommonBackendMachine.CPURegister)
  | depth
  deriving DecidableEq

def registers : List CPURegister := WordHashCommonBackendMachine.registers.map CPURegister.existing ++ [.depth]

theorem registers_complete (register : CPURegister) : register∈registers := by
  cases register with
  | existing register =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨register,WordHashCommonBackendMachine.registers_complete register,rfl⟩
  | depth => exact List.mem_append_right _ (by decide)

theorem registers_length : registers.length=22 := by
  simp only [registers,List.length_append,List.length_map,WordHashCommonBackendMachine.registers_length,List.length_cons,List.length_nil]

inductive Program (dataWidth : Nat) where
  | core (program : WordHashCommonBackendMachine.Program dataWidth)
  | read (destination : Register)
  | capture (source : Register)
  | sequence (first second : Program dataWidth)

def execute {dataWidth : Nat} : Program dataWidth → State dataWidth → State dataWidth × Nat
  | .core program,state =>
    let result:=WordHashCommonBackendMachine.execute program state.backend
    ({state with backend:=result.1},result.2)
  | .read destination,state =>
    ({state with backend:={state.backend with machine:={state.backend.machine with
      core:=WordHashCommonPrimitive.put state.backend.machine.core destination state.depth}}},1)
  | .capture source,state => ({state with depth:=state.backend.machine.core.registers source},1)
  | .sequence first second,state =>
    let before:=execute first state
    let after:=execute second before.1
    (after.1,before.2+after.2)

theorem core_depth (dataWidth : Nat) (program : WordHashCommonBackendMachine.Program dataWidth) (state : State dataWidth) :
    (execute (.core program) state).1.depth=state.depth := rfl

theorem core_backend (dataWidth : Nat) (program : WordHashCommonBackendMachine.Program dataWidth) (state : State dataWidth) :
    (execute (.core program) state).1.backend=(WordHashCommonBackendMachine.execute program state.backend).1 := rfl

def bump (dataWidth : Nat) (up : Bool) : Program dataWidth :=
  .sequence (.read .x)
    (.sequence (.core (WordHashCommonBackendActions.atom dataWidth (.literal .z (word (width (layout dataWidth budget)) 1))))
      (.sequence (.core (WordHashCommonBackendActions.atom dataWidth (.binary (if up then .add else .subtract) .x .x .z)))
        (.sequence (.core (.core (.readMask .z)))
          (.sequence (.core (WordHashCommonBackendActions.atom dataWidth (.binary .bitAnd .x .x .z))) (.capture .x)))))

theorem bump_snapshot (dataWidth : Nat) (up : Bool) (state : State dataWidth) :
    WordHashCommonBackendSnapshot.snapshot (execute (bump dataWidth up) state).1.backend=
      WordHashCommonBackendSnapshot.snapshot state.backend := by
  simp [bump,execute,WordHashCommonBackendActions.atom,WordHashCommonBackendMachine.execute,
    WordHashCommonMetadataMachine.execute,WordHashCommonMetadataMachine.run,
    WordHashCommonPrimitive.execute,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,
    WordHashCommonBackendSnapshot.snapshot]

theorem bump_depth (dataWidth : Nat) (up : Bool) (state : State dataWidth) :
    (execute (bump dataWidth up) state).1.depth=WordHashCommonCode.bitAnd
      (WordHashCommonPrimitive.calculate (if up then .add else .subtract) state.depth
        (word (width (layout dataWidth budget)) 1)) state.backend.machine.mask := by
  simp [bump,execute,WordHashCommonBackendActions.atom,WordHashCommonBackendMachine.execute,
    WordHashCommonMetadataMachine.execute,WordHashCommonMetadataMachine.run,
    WordHashCommonPrimitive.execute,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,
    WordHashCommonPrimitive.calculate]

theorem bump_count (dataWidth : Nat) (up : Bool) (state : State dataWidth) :
    (execute (bump dataWidth up) state).2=if up then 6 else 7 := by
  cases up <;> simp only [bump,execute,WordHashCommonBackendActions.atom,WordHashCommonBackendMachine.execute,
    WordHashCommonMetadataMachine.execute,WordHashCommonPrimitive.execute,WordHashCommonPrimitive.events_length,
    WordHashCommonPrimitive.atomBound,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true] <;> rfl

def Rep (dataWidth : Nat) (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) : Prop :=
  WordHashCommonBackendCore.CoreRep dataWidth state.backend physical ∧
  state.depth=WordHashCommonRAM.data (layout dataWidth budget) depth

theorem bump_refines (dataWidth : Nat) (up : Bool) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (h : Rep dataWidth state physical depth) (cache : WordHashCommonBackendRepresentation.Cache dataWidth state.backend) :
    Rep dataWidth (execute (bump dataWidth up) state).1 physical
      (word dataWidth (if up then depth.val+1 else depth.val-1)) ∧
    WordHashCommonBackendRepresentation.Cache dataWidth (execute (bump dataWidth up) state).1.backend := by
  have hs:=bump_snapshot dataWidth up state
  refine ⟨⟨WordHashCommonBackendCore.snapshot_core physical h.1 hs,?_⟩,
    WordHashCommonBackendSnapshot.transport_cache cache hs⟩
  rw [bump_depth,h.2,cache.2.1]
  exact WordHashCommonBackendAtomic.bump_data (layout dataWidth budget) up depth

end DynamicLexBFS.WordHashCommonBackendDepth
