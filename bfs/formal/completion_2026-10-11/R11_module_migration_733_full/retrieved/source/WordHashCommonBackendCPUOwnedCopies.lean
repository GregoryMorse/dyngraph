module
public import WordHashCommonBackendCPUStorage

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedCopies
open WordHashLookupPacket (Word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (CPURegister State)
open WordHashCallerIngress (Source)
open WordHashCommonBackendCPUStorage (address)

def incomingRegister (source : Source) : CPURegister :=
  .existing (.existing (.existing (.existing (.incoming source))))

theorem incoming_read (dataWidth : Nat) (state : State dataWidth) (source : Source) :
    WordHashCommonBackendOwnedCaller.read state (incomingRegister source)=state.current.control.bank.bank.incoming source := rfl

def BankRep (dataWidth : Nat) (memory : WordHashCommonRAM.Memory (layout dataWidth budget)) (state : State dataWidth) : Prop :=
  ∀ register,memory (address dataWidth register)=WordHashCommonBackendOwnedCaller.read state register

theorem installed_rep (dataWidth : Nat) (state : State dataWidth) (memory : WordHashCommonRAM.Memory (layout dataWidth budget)) :
    BankRep dataWidth (WordHashCommonBackendCPUStorage.install dataWidth state memory).1 state :=
  fun register=>WordHashCommonBackendCPUStorage.install_read dataWidth state memory register

def program (dataWidth : Nat) (source : Source) : WordHashCommonPrimitive.Program (layout dataWidth budget) :=
  WordHashCommonPrimitive.block [
    .literal .x (address dataWidth (incomingRegister source)),.load .y .x,
    .literal .x (address dataWidth (.owned source)),.store .x .y]

def run (dataWidth : Nat) (source : Source) (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    WordHashCommonPrimitive.Machine (layout dataWidth budget) × Nat :=
  let actual:=WordHashCommonPrimitive.execute (program dataWidth source) machine
  (actual.1,actual.2.length)

theorem run_memory (dataWidth : Nat) (source : Source) (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (run dataWidth source machine).1.memory=
      WordHashCommonRAM.write machine.memory (address dataWidth (.owned source))
        (machine.memory (address dataWidth (incomingRegister source))) := rfl

theorem run_count (dataWidth : Nat) (source : Source) (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (run dataWidth source machine).2=4 := rfl

theorem run_rep (dataWidth : Nat) (source : Source) (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget))
    (state : State dataWidth) (represented : BankRep dataWidth machine.memory state) :
    BankRep dataWidth (run dataWidth source machine).1.memory (WordHashCommonBackendOwnedCaller.capture dataWidth source state).1 := by
  intro register
  have payload:=represented (incomingRegister source)
  rw [incoming_read] at payload
  rw [run_memory,WordHashCommonBackendOwnedCaller.capture_read]
  by_cases same : register=CPURegister.owned source
  · subst register
    rw [WordHashCommonRAM.write_same]
    simpa only [ite_true] using payload
  · have different : address dataWidth register≠address dataWidth (.owned source) :=
      fun eqv=>same (WordHashCommonBackendCPUStorage.address_injective dataWidth eqv)
    rw [WordHashCommonRAM.write_other _ _ _ _ different]
    simpa only [same,ite_false] using represented register

theorem run_reserved (dataWidth : Nat) (source : Source) (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget))
    (offset : Nat) (inside : offset<budget) :
    (run dataWidth source machine).1.memory (WordHashCommonROMLayout.address dataWidth budget offset)=
      machine.memory (WordHashCommonROMLayout.address dataWidth budget offset) := by
  rw [run_memory]
  apply WordHashCommonRAM.write_other
  intro same
  exact Nat.ne_of_lt (WordHashCommonBackendCPUStorage.reserved_before_cpu dataWidth offset inside (.owned source))
    (congrArg Fin.val same)

def copies (dataWidth : Nat) : List Source → WordHashCommonPrimitive.Machine (layout dataWidth budget) →
    WordHashCommonPrimitive.Machine (layout dataWidth budget) × Nat
  | [],machine => (machine,0)
  | source::rest,machine =>
    let first:=run dataWidth source machine
    let later:=copies dataWidth rest first.1
    (later.1,first.2+later.2)

theorem copies_rep (dataWidth : Nat) (sources : List Source) (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget))
    (state : State dataWidth) (represented : BankRep dataWidth machine.memory state) :
    BankRep dataWidth (copies dataWidth sources machine).1.memory (WordHashCommonBackendOwnedCaller.copies dataWidth sources state).1 := by
  induction sources generalizing machine state with
  | nil => exact represented
  | cons source rest ih =>
    change BankRep dataWidth (copies dataWidth rest (run dataWidth source machine).1).1.memory
      (WordHashCommonBackendOwnedCaller.copies dataWidth rest (WordHashCommonBackendOwnedCaller.capture dataWidth source state).1).1
    exact ih _ _ (run_rep dataWidth source machine state represented)

theorem copies_count (dataWidth : Nat) (sources : List Source) (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (copies dataWidth sources machine).2=4*sources.length := by
  induction sources generalizing machine with
  | nil => rfl
  | cons source rest ih =>
    change (run dataWidth source machine).2+(copies dataWidth rest (run dataWidth source machine).1).2=4*(source::rest).length
    rw [run_count,ih,List.length_cons]
    omega

theorem copies_semantic_charge (dataWidth : Nat) (sources : List Source)
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) (state : State dataWidth) :
    (copies dataWidth sources machine).2=4*(WordHashCommonBackendOwnedCaller.copies dataWidth sources state).2 := by
  rw [copies_count,WordHashCommonBackendOwnedCaller.copies_count]

theorem copies_reserved (dataWidth : Nat) (sources : List Source) (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget))
    (offset : Nat) (inside : offset<budget) :
    (copies dataWidth sources machine).1.memory (WordHashCommonROMLayout.address dataWidth budget offset)=
      machine.memory (WordHashCommonROMLayout.address dataWidth budget offset) := by
  induction sources generalizing machine with
  | nil => rfl
  | cons source rest ih =>
    change (copies dataWidth rest (run dataWidth source machine).1).1.memory _=_
    exact (ih _).trans (run_reserved dataWidth source machine offset inside)

theorem initialized_copies_rep (dataWidth : Nat) (sources : List Source)
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) (state : State dataWidth) :
    BankRep dataWidth
      (copies dataWidth sources {machine with memory:=(WordHashCommonBackendCPUStorage.install dataWidth state machine.memory).1}).1.memory
      (WordHashCommonBackendOwnedCaller.copies dataWidth sources state).1 :=
  copies_rep dataWidth sources _ state (installed_rep dataWidth state machine.memory)

theorem all_sources_count (dataWidth : Nat) (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (copies dataWidth WordHashCommonBackendIngress.sources machine).2=116 := by
  rw [copies_count,WordHashCommonBackendIngress.sources_length]

end DynamicLexBFS.WordHashCommonBackendCPUOwnedCopies
