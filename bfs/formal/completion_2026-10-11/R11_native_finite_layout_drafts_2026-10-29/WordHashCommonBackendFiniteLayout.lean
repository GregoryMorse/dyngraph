import WordHashCommonBackendOwnedCaller
import WordHashCommonROMCatalogueRun
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendFiniteLayout
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (CPURegister State)
open WordHashCommonFamily (Entry)
attribute [local irreducible] WordHashCommonPlanCatalogue.capacity

def index {α : Type} [DecidableEq α] (target : α) : List α→Nat
  | [] => 0
  | head::rest => if head=target then 0 else index target rest+1

def decode {α : Type} : List α→Nat→Option α
  | [],_ => none
  | head::_,0 => some head
  | _::rest,n+1 => decode rest n

theorem index_lt {α : Type} [DecidableEq α] (target : α) (entries : List α) (member : target∈entries) :
    index target entries<entries.length := by
  induction entries with
  | nil => cases member
  | cons head rest ih =>
    by_cases same : head=target
    · simp only [index,same,ite_true,List.length_cons]
      omega
    · have later : target∈rest := by
        rcases List.mem_cons.mp member with eqv|inside
        · exact False.elim (same eqv.symm)
        · exact inside
      have bound:=ih later
      simp only [index,same,ite_false,List.length_cons]
      omega

theorem index_decode {α : Type} [DecidableEq α] (target : α) (entries : List α) (member : target∈entries) :
    decode entries (index target entries)=some target := by
  induction entries with
  | nil => cases member
  | cons head rest ih =>
    by_cases same : head=target
    · simp only [index,same,ite_true,decode]
    · have later : target∈rest := by
        rcases List.mem_cons.mp member with eqv|inside
        · exact False.elim (same eqv.symm)
        · exact inside
      simp only [index,same,ite_false,decode,ih later]

def cpuWords : Nat := WordHashCommonBackendOwnedCaller.registers.length
def directoryWords : Nat := WordHashCommonFamily.inventory.length
def codeWords : Nat := 6*WordHashCommonROMInstall.nativeCode.length

theorem cpu_words_eq : cpuWords=85 := WordHashCommonBackendOwnedCaller.registers_length
theorem directory_words_eq : directoryWords=49 := WordHashCommonFamily.inventory_length

theorem occupied_eq : codeWords+cpuWords+directoryWords=budget := by
  have arithmetic (n : Nat) : 6*n+85+49=6*(n+1)+128 := by omega
  change 6*WordHashCommonROMInstall.nativeCode.length+cpuWords+directoryWords=
    6*WordHashCommonPlanCatalogue.capacity+128
  rw [cpu_words_eq,directory_words_eq]
  exact (arithmetic WordHashCommonROMInstall.nativeCode.length).trans
    (congrArg (fun n : Nat => 6*n+128) WordHashCommonROMInstall.nativeCode_length)

def cpuIndex (register : CPURegister) : Fin cpuWords :=
  ⟨index register WordHashCommonBackendOwnedCaller.registers,
    index_lt register _ (WordHashCommonBackendOwnedCaller.registers_complete register)⟩

def directoryIndex (entry : Entry) : Fin directoryWords :=
  ⟨index entry WordHashCommonFamily.inventory,
    index_lt entry _ (WordHashCommonFamily.inventory_complete entry)⟩

theorem cpu_index_injective {left right : CPURegister} (same : cpuIndex left=cpuIndex right) : left=right := by
  have indices : index left WordHashCommonBackendOwnedCaller.registers=index right WordHashCommonBackendOwnedCaller.registers :=
    congrArg Fin.val same
  have decoded:=congrArg (decode WordHashCommonBackendOwnedCaller.registers) indices
  rw [index_decode left _ (WordHashCommonBackendOwnedCaller.registers_complete left),
    index_decode right _ (WordHashCommonBackendOwnedCaller.registers_complete right)] at decoded
  exact Option.some.inj decoded

theorem directory_index_injective {left right : Entry} (same : directoryIndex left=directoryIndex right) : left=right := by
  have indices : index left WordHashCommonFamily.inventory=index right WordHashCommonFamily.inventory := congrArg Fin.val same
  have decoded:=congrArg (decode WordHashCommonFamily.inventory) indices
  rw [index_decode left _ (WordHashCommonFamily.inventory_complete left),
    index_decode right _ (WordHashCommonFamily.inventory_complete right)] at decoded
  exact Option.some.inj decoded

def cpuOffset (register : CPURegister) : Nat := codeWords+(cpuIndex register).val
def directoryOffset (entry : Entry) : Nat := codeWords+cpuWords+(directoryIndex entry).val

theorem cpu_offset_room (register : CPURegister) : cpuOffset register<budget := by
  have room:=occupied_eq
  have bound:=(cpuIndex register).isLt
  rw [directory_words_eq] at room
  unfold cpuOffset
  omega

theorem directory_offset_room (entry : Entry) : directoryOffset entry<budget := by
  have room:=occupied_eq
  have bound:=(directoryIndex entry).isLt
  unfold directoryOffset
  omega

def cpuAddress (dataWidth : Nat) (register : CPURegister) : Word (width (layout dataWidth budget)) :=
  WordHashCommonROMLayout.address dataWidth budget (cpuOffset register)

def directoryAddress (dataWidth : Nat) (entry : Entry) : Word (width (layout dataWidth budget)) :=
  WordHashCommonROMLayout.address dataWidth budget (directoryOffset entry)

theorem cpu_address_value (dataWidth : Nat) (register : CPURegister) :
    (cpuAddress dataWidth register).val=WordHashCommonLayout.past (layout dataWidth budget)+cpuOffset register :=
  WordHashCommonROMLayout.address_value dataWidth budget _ (cpu_offset_room register)

theorem directory_address_value (dataWidth : Nat) (entry : Entry) :
    (directoryAddress dataWidth entry).val=WordHashCommonLayout.past (layout dataWidth budget)+directoryOffset entry :=
  WordHashCommonROMLayout.address_value dataWidth budget _ (directory_offset_room entry)

theorem cpu_address_injective (dataWidth : Nat) {left right : CPURegister}
    (same : cpuAddress dataWidth left=cpuAddress dataWidth right) : left=right := by
  have values:=congrArg (fun address : Word (width (layout dataWidth budget))=>address.val) same
  rw [cpu_address_value,cpu_address_value] at values
  apply cpu_index_injective
  apply Fin.ext
  unfold cpuOffset at values
  omega

theorem directory_address_injective (dataWidth : Nat) {left right : Entry}
    (same : directoryAddress dataWidth left=directoryAddress dataWidth right) : left=right := by
  have values:=congrArg (fun address : Word (width (layout dataWidth budget))=>address.val) same
  rw [directory_address_value,directory_address_value] at values
  apply directory_index_injective
  apply Fin.ext
  unfold directoryOffset at values
  omega

theorem cpu_before_directory (dataWidth : Nat) (register : CPURegister) (entry : Entry) :
    (cpuAddress dataWidth register).val<(directoryAddress dataWidth entry).val := by
  rw [cpu_address_value,directory_address_value]
  have bound:=(cpuIndex register).isLt
  unfold cpuOffset directoryOffset
  omega

theorem code_before_cpu (dataWidth pc field : Nat) (register : CPURegister)
    (pcRoom : pc<WordHashCommonROMInstall.nativeCode.length) (fieldRoom : field<6) :
    (WordHashCommonROMInstall.codeAddress dataWidth budget pc field).val<(cpuAddress dataWidth register).val := by
  have room:=occupied_eq
  have inside : 6*pc+field<codeWords := by unfold codeWords;omega
  have total : 6*pc+field<budget := by omega
  change (WordHashCommonROMLayout.address dataWidth budget (6*pc+field)).val<_
  rw [WordHashCommonROMLayout.address_value dataWidth budget _ total,cpu_address_value]
  unfold cpuOffset
  omega

theorem code_before_directory (dataWidth pc field : Nat) (entry : Entry)
    (pcRoom : pc<WordHashCommonROMInstall.nativeCode.length) (fieldRoom : field<6) :
    (WordHashCommonROMInstall.codeAddress dataWidth budget pc field).val<(directoryAddress dataWidth entry).val := by
  have room:=occupied_eq
  have inside : 6*pc+field<codeWords := by unfold codeWords;omega
  have total : 6*pc+field<budget := by omega
  change (WordHashCommonROMLayout.address dataWidth budget (6*pc+field)).val<_
  rw [WordHashCommonROMLayout.address_value dataWidth budget _ total,directory_address_value]
  unfold directoryOffset
  omega

theorem cpu_outside_old (dataWidth : Nat) (register : CPURegister) (region : WordHashCommonLayout.Region)
    (target : Word (width (layout dataWidth budget))) (inside : WordHashCommonLayout.Within (layout dataWidth budget) region target) :
    target≠cpuAddress dataWidth register :=
  WordHashCommonROMLayout.outside_old_region dataWidth budget _ (cpu_offset_room register) region target inside

theorem directory_outside_old (dataWidth : Nat) (entry : Entry) (region : WordHashCommonLayout.Region)
    (target : Word (width (layout dataWidth budget))) (inside : WordHashCommonLayout.Within (layout dataWidth budget) region target) :
    target≠directoryAddress dataWidth entry :=
  WordHashCommonROMLayout.outside_old_region dataWidth budget _ (directory_offset_room entry) region target inside

theorem directory_payload_value (dataWidth : Nat) (entry : Entry) :
    (word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position entry)).val=
      WordHashCommonROMCatalogueRun.position entry := by
  apply WordHashLookupPacket.word_value
  have value:=WordHashCommonROMCatalogueRun.position_room entry
  have room:=WordHashCommonROMLayout.reserved_fits dataWidth budget
  have enough : WordHashCommonPlanCatalogue.capacity≤budget := by unfold budget;omega
  omega

theorem cpu_payload_fits (dataWidth : Nat) (state : State dataWidth) (register : CPURegister) :
    (WordHashCommonBackendOwnedCaller.read state register).val<2^(width (layout dataWidth budget)) :=
  (WordHashCommonBackendOwnedCaller.read state register).isLt
end DynamicLexBFS.WordHashCommonBackendFiniteLayout
