module
public import WordHashCommonBackendAtomic

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendStackCode
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Rep Cache)
open WordHashStackPrimitive (Atom Code run nodes)

def AtomSupported : Atom → Prop
  | .wordBlock _ => False
  | _ => True

def compileAtom (dataWidth : Nat) : (instruction : Atom) → AtomSupported instruction → Program dataWidth
  | .source operand,_ => WordHashCommonBackendActions.source dataWidth operand
  | .sp,_ => WordHashCommonBackendActions.copy dataWidth .sp .address
  | .store,_ => WordHashCommonBackendActions.store dataWidth
  | .increment,_ => WordHashCommonBackendActions.bump dataWidth true .address
  | .decrement,_ => WordHashCommonBackendActions.bump dataWidth false .address
  | .assignSP,_ => WordHashCommonBackendActions.copy dataWidth .address .sp
  | .load,_ => WordHashCommonBackendActions.load dataWidth
  | .save field,_ => WordHashCommonBackendActions.copy dataWidth .value (.saved field)
  | .register location,_ => WordHashCommonBackendActions.writeRegister dataWidth location
  | .cursor,_ => WordHashCommonBackendActions.copy dataWidth .value .cursor
  | .decrementValue,_ => WordHashCommonBackendActions.bump dataWidth false .value
  | .wordBlock _,impossible => False.elim impossible

def Supported : Code → Prop
  | .stop => True
  | .step instruction next => AtomSupported instruction ∧ Supported next
  | .atBase yes no => Supported yes ∧ Supported no

def guardPrefix (dataWidth : Nat) (base : Word dataWidth) : Program dataWidth :=
  .sequence (.read .address .x) (WordHashCommonBackendActions.atom dataWidth
    (.literal .y (WordHashCommonRAM.data (layout dataWidth budget) base)))

def prepared {dataWidth : Nat} (base : Word dataWidth) (state : State dataWidth) : State dataWidth :=
  (execute (guardPrefix dataWidth base) state).1

def gate (dataWidth : Nat) (base : Word dataWidth) (yes no : Program dataWidth) : Program dataWidth :=
  .sequence (guardPrefix dataWidth base) (.branch .equal .x .y yes no)

def compile (dataWidth : Nat) (base : Word dataWidth) : (code : Code) → Supported code → Program dataWidth
  | .stop,_ => .core (.core .skip)
  | .step instruction next,h => .sequence (compileAtom dataWidth instruction h.1) (compile dataWidth base next h.2)
  | .atBase yes no,h => gate dataWidth base (compile dataWidth base yes h.1) (compile dataWidth base no h.2)

theorem prefix_snapshot (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) :
    WordHashCommonBackendSnapshot.snapshot (prepared base state)=WordHashCommonBackendSnapshot.snapshot state := by
  rfl

theorem prefix_count (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) :
    (execute (guardPrefix dataWidth base) state).2=2 := rfl

theorem prefix_comparison (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) :
    WordHashCommonPrimitive.compare .equal ((prepared base state).machine.core.registers .x)
      ((prepared base state).machine.core.registers .y)=decide ((state.extra .address).val=base.val) := by
  simp [prepared,guardPrefix,WordHashCommonBackendActions.atom,execute,WordHashCommonMetadataMachine.execute,
    WordHashCommonPrimitive.execute,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,
    WordHashCommonPrimitive.compare,WordHashCommonRAM.data,WordHashCommonWord.embed]

theorem branch_after_two (dataWidth : Nat) (first yes no : Program dataWidth) (state : State dataWidth)
    (condition : Prop) [Decidable condition] (count : (execute first state).2=2)
    (test : WordHashCommonPrimitive.compare .equal
      ((execute first state).1.machine.core.registers .x) ((execute first state).1.machine.core.registers .y)=decide condition) :
    execute (.sequence first (.branch .equal .x .y yes no)) state=
      if condition then ((execute yes (execute first state).1).1,3+(execute yes (execute first state).1).2)
      else ((execute no (execute first state).1).1,3+(execute no (execute first state).1).2) := by
  by_cases same : condition <;>
    simp only [execute,count,test,same,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] <;> congr 1 <;> omega

theorem gate_execution (dataWidth : Nat) (base : Word dataWidth) (yes no : Program dataWidth) (state : State dataWidth) :
    execute (gate dataWidth base yes no) state=
      if (state.extra .address).val=base.val then
        ((execute yes (prepared base state)).1,3+(execute yes (prepared base state)).2)
      else ((execute no (prepared base state)).1,3+(execute no (prepared base state)).2) := by
  exact branch_after_two dataWidth (guardPrefix dataWidth base) yes no state
    ((state.extra .address).val=base.val) (prefix_count dataWidth base state) (prefix_comparison dataWidth base state)

theorem atom_refines (dataWidth : Nat) (instruction : Atom) (supported : AtomSupported instruction)
    (state : State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (compileAtom dataWidth instruction supported) state).1 (WordHashStackPrimitive.atom instruction reference) ∧
    Cache dataWidth (execute (compileAtom dataWidth instruction supported) state).1 := by
  cases instruction with
  | source operand => exact WordHashCommonBackendAtomic.source_refines dataWidth operand state reference h cache
  | sp => exact WordHashCommonBackendAtomic.copy_refines dataWidth .sp .address state reference h cache
  | assignSP => exact WordHashCommonBackendAtomic.copy_refines dataWidth .address .sp state reference h cache
  | save field => exact WordHashCommonBackendAtomic.copy_refines dataWidth .value (.saved field) state reference h cache
  | cursor => exact WordHashCommonBackendAtomic.copy_refines dataWidth .value .cursor state reference h cache
  | store => exact WordHashCommonBackendAtomic.store_refines dataWidth state reference h cache
  | load => exact WordHashCommonBackendAtomic.load_refines dataWidth state reference h cache
  | register location => exact WordHashCommonBackendAtomic.write_register_refines dataWidth location state reference h cache
  | increment => exact WordHashCommonBackendAtomic.bump_refines dataWidth true .address state reference h cache
  | decrement => exact WordHashCommonBackendAtomic.bump_refines dataWidth false .address state reference h cache
  | decrementValue => exact WordHashCommonBackendAtomic.bump_refines dataWidth false .value state reference h cache
  | wordBlock code => exact False.elim supported

theorem atom_count (dataWidth : Nat) (instruction : Atom) (supported : AtomSupported instruction) (state : State dataWidth) :
    (execute (compileAtom dataWidth instruction supported) state).2≤7 := by
  cases instruction with
  | source operand => exact Nat.le_trans (WordHashCommonBackendAtomic.source_count dataWidth operand state) (by decide)
  | register location => exact Nat.le_trans (WordHashCommonBackendActions.write_register_count dataWidth location state) (by decide)
  | wordBlock code => exact False.elim supported
  | sp | assignSP | save | cursor | store | load | increment | decrement | decrementValue =>
    simp only [compileAtom,WordHashCommonBackendActions.copy_count,WordHashCommonBackendActions.store_count,
      WordHashCommonBackendActions.load_count,WordHashCommonBackendActions.bump_count,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem compile_refines (dataWidth : Nat) (base : Word dataWidth) (code : Code) (supported : Supported code)
    (state : State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (compile dataWidth base code supported) state).1 (run base.val code reference) ∧
    Cache dataWidth (execute (compile dataWidth base code supported) state).1 := by
  induction code generalizing state reference with
  | stop => exact ⟨h,cache⟩
  | step instruction next ih =>
    have first:=atom_refines dataWidth instruction supported.1 state reference h cache
    rw [compile,WordHashCommonBackendMachine.sequence_state]
    exact ih supported.2 _ _ first.1 first.2
  | atBase yes no ihy ihn =>
    have hp:=WordHashCommonBackendSnapshot.transport_rep h (prefix_snapshot dataWidth base state)
    have hc:=WordHashCommonBackendSnapshot.transport_cache cache (prefix_snapshot dataWidth base state)
    have address : (state.extra .address).val=reference.address.val :=
      WordHashCommonBackendRepresentation.data_value_eq (layout dataWidth budget) _ reference.address (h.fields .address)
    rw [compile,gate_execution,address]
    by_cases same : reference.address.val=base.val
    · simp only [same,ite_true,run]
      exact ihy supported.1 _ _ hp hc
    · simp only [same,ite_false,run]
      exact ihn supported.2 _ _ hp hc

theorem compile_count (dataWidth : Nat) (base : Word dataWidth) (code : Code) (supported : Supported code) (state : State dataWidth) :
    (execute (compile dataWidth base code supported) state).2≤7*nodes code := by
  induction code generalizing state with
  | stop => change 0≤7;omega
  | step instruction next ih =>
    have ha:=atom_count dataWidth instruction supported.1 state
    have hn:=ih supported.2 (execute (compileAtom dataWidth instruction supported.1) state).1
    rw [compile,WordHashCommonBackendMachine.sequence_count]
    simp only [nodes,Nat.mul_add,Nat.mul_one]
    omega
  | atBase yes no ihy ihn =>
    have hy:=ihy supported.1 (prepared base state)
    have hn:=ihn supported.2 (prepared base state)
    rw [compile,gate_execution]
    split <;> simp only [nodes,Nat.mul_add,Nat.mul_one] <;> omega

theorem instruction_supported (instruction : WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.stackOnly instruction) : Supported (WordHashStackPrimitive.compile instruction) := by
  cases instruction <;> simp only [WordHashStackPrimitive.compile,WordHashStackPrimitive.sequence,Supported,AtomSupported]
  all_goals first | trivial | exact False.elim supported

def instruction (dataWidth : Nat) (base : Word dataWidth) (code : WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.stackOnly code) : Program dataWidth :=
  compile dataWidth base (WordHashStackPrimitive.compile code) (instruction_supported code supported)

theorem instruction_refines (dataWidth : Nat) (base : Word dataWidth) (code : WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.stackOnly code) (state : State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (instruction dataWidth base code supported) state).1
      (run base.val (WordHashStackPrimitive.compile code) reference) ∧
    Cache dataWidth (execute (instruction dataWidth base code supported) state).1 :=
  compile_refines dataWidth base _ _ state reference h cache

theorem instruction_count (dataWidth : Nat) (base : Word dataWidth) (code : WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.stackOnly code) (state : State dataWidth) :
    (execute (instruction dataWidth base code supported) state).2≤56 := by
  have hc:=compile_count dataWidth base _ (instruction_supported code supported) state
  have hn:=WordHashStackPrimitive.compiled_nodes code
  exact Nat.le_trans hc (Nat.mul_le_mul_left 7 hn)

end DynamicLexBFS.WordHashCommonBackendStackCode
