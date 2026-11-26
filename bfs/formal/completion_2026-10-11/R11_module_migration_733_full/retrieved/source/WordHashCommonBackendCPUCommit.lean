module
public import WordHashCommonBackendCPURestore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCommit
open WordHashLookupPacket (Word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State Program execute run)
open WordHashCommonPrimitive (Register)
open WordHashCommonRAM (Memory write)
open WordHashCommonBackendCPURestore (cell maskCell)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def store (dataWidth : Nat) (register : Register) : Program (layout dataWidth budget) :=
  .core (WordHashCommonPrimitive.block [.literal .x (cell dataWidth register),.store .x register])

def stores (dataWidth : Nat) : List Register → Program (layout dataWidth budget)
  | [] => .core .skip
  | register::rest => .sequence (store dataWidth register) (stores dataWidth rest)

def others : List Register := [.pc,.tag,.a,.b,.c,.d,.next,.y,.z,.fuel]

def writeX (dataWidth : Nat) : Program (layout dataWidth budget) :=
  .core (WordHashCommonPrimitive.block [.literal .x (cell dataWidth .x),.store .x .y])

def program (dataWidth : Nat) : Program (layout dataWidth budget) :=
  .sequence (.captureMask .x) (.sequence (stores dataWidth others)
    (.sequence (.readMask .y) (.sequence (writeX dataWidth) (WordHashCommonBackendCPURestore.pullMask dataWidth))))

theorem others_no_x (register : Register) (member : register∈others) : register≠.x := by
  cases register <;> simp only [others,List.mem_cons,List.not_mem_nil,reduceCtorEq,false_or,true_or] at member ⊢ <;> decide

theorem others_complete (register : Register) (different : register≠.x) : register∈others := by
  cases register <;> simp only [others,List.mem_cons,List.not_mem_nil,reduceCtorEq,false_or,true_or] <;> contradiction

theorem store_memory (dataWidth : Nat) (register : Register) (state : State (layout dataWidth budget)) (different : register≠.x) :
    (execute (store dataWidth register) state).1.core.memory=write state.core.memory (cell dataWidth register) (state.core.registers register) := by
  cases register <;> first | rfl | exact False.elim (different rfl)

theorem store_other (dataWidth : Nat) (register target : Register) (state : State (layout dataWidth budget)) (different : target≠.x) :
    (execute (store dataWidth register) state).1.core.registers target=state.core.registers target := by
  cases target <;> first | rfl | exact False.elim (different rfl)

theorem store_base (dataWidth : Nat) (register : Register) (state : State (layout dataWidth budget)) :
    (execute (store dataWidth register) state).1.base=state.base := rfl

theorem store_mask (dataWidth : Nat) (register : Register) (state : State (layout dataWidth budget)) :
    (execute (store dataWidth register) state).1.mask=state.mask := rfl

theorem store_count (dataWidth : Nat) (register : Register) (state : State (layout dataWidth budget)) :
    (execute (store dataWidth register) state).2.length=2 := rfl

theorem stores_other (dataWidth : Nat) (registers : List Register) (state : State (layout dataWidth budget))
    (target : Register) (different : target≠.x) :
    (execute (stores dataWidth registers) state).1.core.registers target=state.core.registers target := by
  induction registers generalizing state with
  | nil => rfl
  | cons register rest ih =>
    change (execute (stores dataWidth rest) (execute (store dataWidth register) state).1).1.core.registers target=_
    exact (ih _).trans (store_other dataWidth register target state different)

theorem stores_base (dataWidth : Nat) (registers : List Register) (state : State (layout dataWidth budget)) :
    (execute (stores dataWidth registers) state).1.base=state.base := by
  induction registers generalizing state with
  | nil => rfl
  | cons register rest ih =>
    change (execute (stores dataWidth rest) (execute (store dataWidth register) state).1).1.base=state.base
    exact (ih (execute (store dataWidth register) state).1).trans (store_base dataWidth register state)

theorem stores_mask (dataWidth : Nat) (registers : List Register) (state : State (layout dataWidth budget)) :
    (execute (stores dataWidth registers) state).1.mask=state.mask := by
  induction registers generalizing state with
  | nil => rfl
  | cons register rest ih =>
    change (execute (stores dataWidth rest) (execute (store dataWidth register) state).1).1.mask=state.mask
    exact (ih (execute (store dataWidth register) state).1).trans (store_mask dataWidth register state)

theorem stores_count (dataWidth : Nat) (registers : List Register) (state : State (layout dataWidth budget)) :
    (execute (stores dataWidth registers) state).2.length=2*registers.length := by
  induction registers generalizing state with
  | nil => rfl
  | cons register rest ih =>
    change ((execute (store dataWidth register) state).2++
      (execute (stores dataWidth rest) (execute (store dataWidth register) state).1).2).length=2*(register::rest).length
    rw [List.length_append,store_count,ih,List.length_cons]
    omega

theorem fill_values {cfg : Layout} {α : Type} [DecidableEq α]
    (location left right : α → Word (width cfg)) (keys : List α) (memory : Memory cfg)
    (same : ∀ key,key∈keys → left key=right key) :
    WordHashCommonBackendCPUStorage.fill location left keys memory=WordHashCommonBackendCPUStorage.fill location right keys memory := by
  induction keys generalizing memory with
  | nil => rfl
  | cons key rest ih =>
    simp only [WordHashCommonBackendCPUStorage.fill,same key List.mem_cons_self]
    rw [ih _ (fun target member=>same target (List.mem_cons_of_mem key member))]

theorem stores_memory (dataWidth : Nat) (registers : List Register) (state : State (layout dataWidth budget))
    (different : ∀ register,register∈registers → register≠.x) :
    (execute (stores dataWidth registers) state).1.core.memory=
      (WordHashCommonBackendCPUStorage.fill (cell dataWidth) state.core.registers registers state.core.memory).1 := by
  induction registers generalizing state with
  | nil => rfl
  | cons register rest ih =>
    have first:=different register List.mem_cons_self
    have later : ∀ target,target∈rest → target≠Register.x := fun target member=>different target (List.mem_cons_of_mem register member)
    change (execute (stores dataWidth rest) (execute (store dataWidth register) state).1).1.core.memory=_
    rw [ih _ later]
    rw [fill_values (cell dataWidth) (execute (store dataWidth register) state).1.core.registers state.core.registers rest
      (execute (store dataWidth register) state).1.core.memory (fun target member=>store_other dataWidth register target state (later target member))]
    simp only [WordHashCommonBackendCPUStorage.fill]
    rw [store_memory dataWidth register state first]

theorem write_x_memory (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (writeX dataWidth) state).1.core.memory=write state.core.memory (cell dataWidth .x) (state.core.registers .y) := rfl

theorem program_state (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (program dataWidth) state).1=
      (execute (WordHashCommonBackendCPURestore.pullMask dataWidth)
        (execute (writeX dataWidth) (run (.readMask .y)
          (execute (stores dataWidth others) (run (.captureMask .x) state)).1)).1).1 := rfl

theorem program_memory (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (program dataWidth) state).1.core.memory=
      write (WordHashCommonBackendCPUStorage.fill (cell dataWidth) state.core.registers others state.core.memory).1
        (cell dataWidth .x) (state.core.registers .x) := by
  rw [program_state,WordHashCommonBackendCPURestore.mask_memory,write_x_memory]
  change write (execute (stores dataWidth others) (run (.captureMask .x) state)).1.core.memory (cell dataWidth .x)
    (execute (stores dataWidth others) (run (.captureMask .x) state)).1.mask=_
  rw [stores_memory dataWidth others _ others_no_x,stores_mask]
  rfl

theorem program_count (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (program dataWidth) state).2.length=27 := rfl

theorem program_read (dataWidth : Nat) (state : State (layout dataWidth budget)) (register : Register) :
    (execute (program dataWidth) state).1.core.memory (cell dataWidth register)=state.core.registers register := by
  rw [program_memory]
  by_cases same : register=Register.x
  · subst register
    exact WordHashCommonRAM.write_same _ _ _
  · rw [WordHashCommonRAM.write_other]
    · rw [WordHashCommonBackendCPUStorage.fill_read _ _ (WordHashCommonBackendCPURestore.cell_injective dataWidth)]
      exact ite_eq_left (others_complete register same)
    · exact fun eqv=>same (WordHashCommonBackendCPURestore.cell_injective dataWidth eqv)

theorem program_frame (dataWidth : Nat) (state : State (layout dataWidth budget)) (target : Word (width (layout dataWidth budget)))
    (outside : ∀ register,target≠cell dataWidth register) :
    (execute (program dataWidth) state).1.core.memory target=state.core.memory target := by
  rw [program_memory,WordHashCommonRAM.write_other _ _ _ _ (outside .x)]
  exact WordHashCommonBackendCPUStorage.fill_outside _ _ _ _ target (fun register _=>outside register)

theorem program_base (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (program dataWidth) state).1.base=state.base := rfl

theorem program_mask (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (program dataWidth) state).1.mask=state.core.memory (maskCell dataWidth) := by
  have loaded : (execute (program dataWidth) state).1.mask=
      (execute (program dataWidth) state).1.core.memory (maskCell dataWidth) := by
    rw [program_state,WordHashCommonBackendCPURestore.mask_value,WordHashCommonBackendCPURestore.mask_memory]
  exact loaded.trans (program_frame dataWidth state _ (WordHashCommonBackendCPURestore.mask_ne_cell dataWidth))

theorem program_mask_preserved (dataWidth : Nat) (state : State (layout dataWidth budget))
    (matched : state.core.memory (maskCell dataWidth)=state.mask) :
    (execute (program dataWidth) state).1.mask=state.mask := (program_mask dataWidth state).trans matched

theorem program_old (dataWidth : Nat) (state : State (layout dataWidth budget))
    (region : WordHashCommonLayout.Region) (target : Word (width (layout dataWidth budget)))
    (inside : WordHashCommonLayout.Within (layout dataWidth budget) region target) :
    (execute (program dataWidth) state).1.core.memory target=state.core.memory target := by
  apply program_frame
  intro register same
  exact Nat.ne_of_lt (WordHashCommonBackendCPUStorage.old_before_cpu dataWidth (WordHashCommonBackendCPUPrimitive.ordinary register) region target inside)
    (congrArg Fin.val same)

theorem program_reserved (dataWidth : Nat) (state : State (layout dataWidth budget)) (offset : Nat) (inside : offset<budget) :
    (execute (program dataWidth) state).1.core.memory (WordHashCommonROMLayout.address dataWidth budget offset)=
      state.core.memory (WordHashCommonROMLayout.address dataWidth budget offset) := by
  apply program_frame
  intro register same
  exact Nat.ne_of_lt (WordHashCommonBackendCPUStorage.reserved_before_cpu dataWidth offset inside (WordHashCommonBackendCPUPrimitive.ordinary register))
    (congrArg Fin.val same)

theorem program_nonordinary (dataWidth : Nat) (state : State (layout dataWidth budget))
    (register : WordHashCommonBackendOwnedCaller.CPURegister)
    (different : ∀ ordinaryRegister,register≠WordHashCommonBackendCPUPrimitive.ordinary ordinaryRegister) :
    (execute (program dataWidth) state).1.core.memory (WordHashCommonBackendCPUStorage.address dataWidth register)=
      state.core.memory (WordHashCommonBackendCPUStorage.address dataWidth register) := by
  apply program_frame
  intro target same
  exact different target (WordHashCommonBackendCPUStorage.address_injective dataWidth same)

theorem program_rep (dataWidth : Nat) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (represented : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical) :
    WordHashCommonRAM.Rep (layout dataWidth budget) (execute (program dataWidth) state).1.core.memory logical := by
  constructor
  · intro target
    rw [program_old dataWidth state .heap _ (WordHashCommonRAM.data_within _ _)]
    exact represented.heap target
  · intro target
    rw [program_old dataWidth state .registers _ (WordHashCommonLayout.register_within _ _)]
    exact represented.registers target
  · intro target
    rw [program_old dataWidth state .scratch _ (WordHashCommonLayout.scratch_within _ _)]
    exact represented.scratch target
  · rw [program_old dataWidth state .control _ (WordHashCommonLayout.control_within _ _ (by decide))]
    exact represented.pc

end DynamicLexBFS.WordHashCommonBackendCPUCommit
