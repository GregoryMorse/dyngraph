module
public import WordHashInteriorStore
public import WordHashErasedHashWork

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorHash
open WordHashLookupPacket
open WordHashFlatCaller (Store)
open WordHashCallerIR (Location)
open WordHashScalarLanguage (Reg)
-- Two caller argument slots are scratch after setup. Context, parameters,
-- frame and RAM remain live and unchanged. Logical shift is one word primitive.
inductive Instruction where
  | product (reg : Reg)
  | shiftAmount
  | shiftResult

def execute {width : Nat} (instruction : Instruction) (state : Store width) : Store width :=
  match instruction with
  | .product reg => WordHashFlatCaller.write state (.argument .start)
      (word width ((state.registers (.parameter .salt)).val*(state.registers (.packet false reg)).val))
  | .shiftAmount => WordHashFlatCaller.write state (.argument .capacity)
      (word width ((word width width).val-(state.registers (.parameter .bits)).val))
  | .shiftResult => WordHashFlatCaller.write state (.packet false .query)
      (word width ((state.registers (.argument .start)).val/(2^(state.registers (.argument .capacity)).val)))

def instructionWork : Instruction → Nat
  | .product _ => 4
  | .shiftAmount => 5
  | .shiftResult => 4

def run {width : Nat} : List Instruction → Store width → Store width
  | [],state => state
  | first::rest,state => run rest (execute first state)

def charged {width : Nat} : List Instruction → Store width → Store width × Nat
  | [],state => (state,1)
  | first::rest,state =>
    let out:=charged rest (execute first state)
    (out.1,instructionWork first+out.2+1)

def program (reg : Reg) : List Instruction := [.product reg,.shiftAmount,.shiftResult]
def prepare {width : Nat} (reg : Reg) (state : Store width) := run (program reg) state

theorem run_erasure {width : Nat} (code : List Instruction) (state : Store width) :
    run code state=(charged code state).1 := by
  induction code generalizing state with
  | nil => rfl
  | cons first rest ih => simp only [run,charged,ih]

theorem program_work {width : Nat} (reg : Reg) (state : Store width) :
    (charged (program reg) state).2=17 := by rfl

theorem machine_prepare {width : Nat} (reg : Reg) (state : Store width) :
    WordHashInteriorStore.machine (prepare reg state)=WordHashErasedHashWork.prepare
      (WordHashFlatABI.view state).parameters reg (WordHashInteriorStore.machine state) := by
  cases reg <;> rfl

theorem heap_prepare {width : Nat} (reg : Reg) (state : Store width) : (prepare reg state).heap=state.heap := rfl

theorem untouched {width : Nat} (reg : Reg) (state : Store width) (location : Location)
    (hp : location≠.argument .start) (hs : location≠.argument .capacity)
    (hq : location≠.packet false .query) :
    (prepare reg state).registers location=state.registers location := by
  simp only [prepare,program,run,execute,WordHashFlatCaller.write,WordHashCallerLayout.write,
    ite_eq_right hp,ite_eq_right hs,ite_eq_right hq]

theorem context_prepare {width : Nat} (reg : Reg) (state : Store width) :
    WordHashInteriorStore.context (prepare reg state)=WordHashInteriorStore.context state := by rfl
end DynamicLexBFS.WordHashInteriorHash
