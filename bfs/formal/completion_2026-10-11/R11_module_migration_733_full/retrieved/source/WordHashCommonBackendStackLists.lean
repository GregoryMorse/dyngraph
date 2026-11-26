module
public import WordHashCommonBackendStackCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendStackLists
open WordHashLookupPacket (Word)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Rep Cache)
open WordHashInteriorUnlinkCost (Instruction)
open WordHashPhysicalStack (codeOnly)

def compile (dataWidth : Nat) (base : Word dataWidth) : (code : List Instruction) → codeOnly code → Program dataWidth
  | [],_ => .core (.core .skip)
  | head::rest,h => .sequence (WordHashCommonBackendStackCode.instruction dataWidth base head h.1) (compile dataWidth base rest h.2)

def reference {dataWidth : Nat} (base : Word dataWidth) : List Instruction → WordHashStackPrimitive.Machine dataWidth → WordHashStackPrimitive.Machine dataWidth
  | [],state => state
  | head::rest,state => reference base rest (WordHashStackPrimitive.run base.val (WordHashStackPrimitive.compile head) state)

theorem step_core (dataWidth : Nat) (base : Word dataWidth) (instruction : Instruction)
    (supported : WordHashPhysicalStack.stackOnly instruction) (state : WordHashStackPrimitive.Machine dataWidth) :
    (WordHashStackPrimitive.run base.val (WordHashStackPrimitive.compile instruction) state).core=
      WordHashPhysicalStack.execute base.val instruction state.core := by
  rw [WordHashPhysicalStack.execute_eq_direct]
  cases instruction with
  | pop field =>
    by_cases same : state.core.sp.val=base.val <;>
      simp only [WordHashStackPrimitive.compile,WordHashStackPrimitive.run,WordHashStackPrimitive.sequence,
        WordHashStackPrimitive.atom,WordHashPhysicalStack.directExecute,same,ite_true,ite_false]
  | wordCode code => exact False.elim supported
  | push | rememberCursor | write | decrementFuel => rfl

theorem reference_core (dataWidth : Nat) (base : Word dataWidth) (code : List Instruction) (supported : codeOnly code)
    (state : WordHashStackPrimitive.Machine dataWidth) :
    (reference base code state).core=WordHashPhysicalStack.run base.val code state.core := by
  induction code generalizing state with
  | nil => rfl
  | cons head rest ih =>
    rw [reference,ih supported.2,step_core dataWidth base head supported.1]
    rfl

theorem compile_refines (dataWidth : Nat) (base : Word dataWidth) (code : List Instruction) (supported : codeOnly code)
    (state : State dataWidth) (expected : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state expected) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (compile dataWidth base code supported) state).1 (reference base code expected) ∧
    Cache dataWidth (execute (compile dataWidth base code supported) state).1 := by
  induction code generalizing state expected with
  | nil => exact ⟨h,cache⟩
  | cons head rest ih =>
    have first:=WordHashCommonBackendStackCode.instruction_refines dataWidth base head supported.1 state expected h cache
    rw [compile,WordHashCommonBackendMachine.sequence_state]
    exact ih supported.2 _ _ first.1 first.2

theorem compile_count (dataWidth : Nat) (base : Word dataWidth) (code : List Instruction) (supported : codeOnly code) (state : State dataWidth) :
    (execute (compile dataWidth base code supported) state).2≤56*code.length := by
  induction code generalizing state with
  | nil => change 0≤56*0;omega
  | cons head rest ih =>
    have hh:=WordHashCommonBackendStackCode.instruction_count dataWidth base head supported.1 state
    have ht:=ih supported.2 (execute (WordHashCommonBackendStackCode.instruction dataWidth base head supported.1) state).1
    rw [compile,WordHashCommonBackendMachine.sequence_count]
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem physical_refines (dataWidth : Nat) (base : Word dataWidth) (code : List Instruction) (supported : codeOnly code)
    (state : State dataWidth) (expected : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state expected) (cache : Cache dataWidth state) :
    ∃ address value,Rep dataWidth (execute (compile dataWidth base code supported) state).1
      ⟨WordHashPhysicalStack.run base.val code expected.core,address,value⟩ ∧
      Cache dataWidth (execute (compile dataWidth base code supported) state).1 := by
  have hr:=compile_refines dataWidth base code supported state expected h cache
  have hc:=reference_core dataWidth base code supported expected
  refine ⟨(reference base code expected).address,(reference base code expected).value,?_,hr.2⟩
  have hp : Rep dataWidth (execute (compile dataWidth base code supported) state).1
      ⟨(reference base code expected).core,(reference base code expected).address,(reference base code expected).value⟩ := hr.1
  rw [hc] at hp
  exact hp

theorem save_length (locations : List WordHashCallerIR.Location) :
    (WordHashInteriorRegisterStack.saveCode locations).length=locations.length := by
  induction locations with
  | nil => rfl
  | cons head rest ih =>
    simp only [WordHashInteriorRegisterStack.saveCode,List.length_append,List.length_cons,List.length_nil,ih]

theorem restore_length (locations : List WordHashCallerIR.Location) :
    (WordHashInteriorRegisterStack.restoreCode locations).length=2*locations.length := by
  induction locations with
  | nil => rfl
  | cons head rest ih =>
    simp only [WordHashInteriorRegisterStack.restoreCode,List.length_cons,ih,Nat.mul_add,Nat.mul_one] <;> omega

def save (dataWidth : Nat) (base : Word dataWidth) : Program dataWidth :=
  compile dataWidth base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations)
    (WordHashPhysicalStack.save_only WordHashCallerLayout.locations)

def restore (dataWidth : Nat) (base : Word dataWidth) : Program dataWidth :=
  compile dataWidth base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations)
    (WordHashPhysicalStack.restore_only WordHashCallerLayout.locations)

theorem save_count (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) :
    (execute (save dataWidth base) state).2≤4424 := by
  have h:=compile_count dataWidth base _ (WordHashPhysicalStack.save_only WordHashCallerLayout.locations) state
  rw [save_length,WordHashCallerLayout.location_count] at h
  exact h

theorem restore_count (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) :
    (execute (restore dataWidth base) state).2≤8848 := by
  have h:=compile_count dataWidth base _ (WordHashPhysicalStack.restore_only WordHashCallerLayout.locations) state
  rw [restore_length,WordHashCallerLayout.location_count] at h
  exact h

theorem save_refines (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (expected : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state expected) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (save dataWidth base) state).1
      (reference base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) expected) ∧
    Cache dataWidth (execute (save dataWidth base) state).1 :=
  compile_refines dataWidth base _ _ state expected h cache

theorem restore_refines (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (expected : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state expected) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (restore dataWidth base) state).1
      (reference base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) expected) ∧
    Cache dataWidth (execute (restore dataWidth base) state).1 :=
  compile_refines dataWidth base _ _ state expected h cache

end DynamicLexBFS.WordHashCommonBackendStackLists
