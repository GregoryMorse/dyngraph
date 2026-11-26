import WordHashCommonBackendFiniteLayout
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendFiniteStorage
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonRAM (Memory write)
open WordHashCommonBackendOwnedCaller (CPURegister State)
open WordHashCommonFamily (Entry)
open WordHashCommonBackendFiniteLayout

def fill {cfg : Layout} {α : Type} [DecidableEq α]
    (address value : α → Word (width cfg)) : List α → Memory cfg → Memory cfg × Nat
  | [],memory => (memory,0)
  | head::rest,memory =>
    let later:=fill address value rest (write memory (address head) (value head))
    (later.1,1+later.2)

theorem fill_read {cfg : Layout} {α : Type} [DecidableEq α]
    (address value : α → Word (width cfg)) (injective : Function.Injective address)
    (keys : List α) (memory : Memory cfg) (target : α) :
    (fill address value keys memory).1 (address target)=
      if target∈keys then value target else memory (address target) := by
  induction keys generalizing memory with
  | nil => simp only [fill,List.not_mem_nil,ite_false]
  | cons head rest ih =>
    change (fill address value rest (write memory (address head) (value head))).1 (address target)=_
    rw [ih]
    by_cases later : target∈rest
    · simp only [later,ite_true,List.mem_cons,or_true]
    · by_cases same : target=head
      · subst target
        simp only [later,ite_false,List.mem_cons,true_or,ite_true,WordHashCommonRAM.write_same]
      · have different : address target≠address head := fun eqv=>same (injective eqv)
        rw [WordHashCommonRAM.write_other _ _ _ _ different]
        simp only [List.mem_cons,same,later,false_or,ite_false]

theorem fill_outside {cfg : Layout} {α : Type} [DecidableEq α]
    (address value : α → Word (width cfg)) (keys : List α) (memory : Memory cfg)
    (target : Word (width cfg)) (outside : ∀ key,key∈keys → target≠address key) :
    (fill address value keys memory).1 target=memory target := by
  induction keys generalizing memory with
  | nil => rfl
  | cons head rest ih =>
    change (fill address value rest (write memory (address head) (value head))).1 target=memory target
    rw [ih _ (fun key member=>outside key (List.mem_cons_of_mem head member))]
    exact WordHashCommonRAM.write_other _ _ _ _ (outside head (List.mem_cons_self))

theorem fill_count {cfg : Layout} {α : Type} [DecidableEq α]
    (address value : α → Word (width cfg)) (keys : List α) (memory : Memory cfg) :
    (fill address value keys memory).2=keys.length := by
  induction keys generalizing memory with
  | nil => rfl
  | cons head rest ih =>
    change 1+(fill address value rest (write memory (address head) (value head))).2=(head::rest).length
    rw [ih,List.length_cons]
    omega

def cpuInstall (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget)) :
    Memory (layout dataWidth budget) × Nat :=
  fill (cpuAddress dataWidth) (WordHashCommonBackendOwnedCaller.read state)
    WordHashCommonBackendOwnedCaller.registers memory

def directoryInstall (dataWidth : Nat) (memory : Memory (layout dataWidth budget)) :
    Memory (layout dataWidth budget) × Nat :=
  fill (directoryAddress dataWidth)
    (fun entry=>word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position entry))
    WordHashCommonFamily.inventory memory

def install (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget)) :
    Memory (layout dataWidth budget) × Nat :=
  let cpu:=cpuInstall dataWidth state memory
  let directory:=directoryInstall dataWidth cpu.1
  (directory.1,cpu.2+directory.2)

theorem cpu_install_read (dataWidth : Nat) (state : State dataWidth)
    (memory : Memory (layout dataWidth budget)) (register : CPURegister) :
    (cpuInstall dataWidth state memory).1 (cpuAddress dataWidth register)=
      WordHashCommonBackendOwnedCaller.read state register := by
  unfold cpuInstall
  rw [fill_read _ _ (fun _ _ eqv=>cpu_address_injective dataWidth eqv)]
  exact if_pos (WordHashCommonBackendOwnedCaller.registers_complete register)

theorem directory_install_read (dataWidth : Nat) (memory : Memory (layout dataWidth budget)) (entry : Entry) :
    (directoryInstall dataWidth memory).1 (directoryAddress dataWidth entry)=
      word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position entry) := by
  unfold directoryInstall
  rw [fill_read _ _ (fun _ _ eqv=>directory_address_injective dataWidth eqv)]
  exact if_pos (WordHashCommonFamily.inventory_complete entry)

theorem directory_preserves_cpu (dataWidth : Nat) (memory : Memory (layout dataWidth budget)) (register : CPURegister) :
    (directoryInstall dataWidth memory).1 (cpuAddress dataWidth register)=memory (cpuAddress dataWidth register) := by
  apply fill_outside
  intro entry _
  exact Nat.ne_of_lt (cpu_before_directory dataWidth register entry) ∘ congrArg Fin.val

theorem install_cpu (dataWidth : Nat) (state : State dataWidth)
    (memory : Memory (layout dataWidth budget)) (register : CPURegister) :
    (install dataWidth state memory).1 (cpuAddress dataWidth register)=
      WordHashCommonBackendOwnedCaller.read state register := by
  change (directoryInstall dataWidth (cpuInstall dataWidth state memory).1).1 (cpuAddress dataWidth register)=_
  rw [directory_preserves_cpu,cpu_install_read]

theorem install_directory (dataWidth : Nat) (state : State dataWidth)
    (memory : Memory (layout dataWidth budget)) (entry : Entry) :
    (install dataWidth state memory).1 (directoryAddress dataWidth entry)=
      word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position entry) :=
  directory_install_read dataWidth (cpuInstall dataWidth state memory).1 entry

theorem install_directory_value (dataWidth : Nat) (state : State dataWidth)
    (memory : Memory (layout dataWidth budget)) (entry : Entry) :
    ((install dataWidth state memory).1 (directoryAddress dataWidth entry)).val=
      WordHashCommonROMCatalogueRun.position entry := by
  rw [install_directory]
  exact directory_payload_value dataWidth entry

theorem install_count (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget)) :
    (install dataWidth state memory).2=134 := by
  change (cpuInstall dataWidth state memory).2+
    (directoryInstall dataWidth (cpuInstall dataWidth state memory).1).2=134
  unfold cpuInstall directoryInstall
  rw [fill_count,fill_count,WordHashCommonBackendOwnedCaller.registers_length,
    WordHashCommonFamily.inventory_length]

theorem install_outside (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget))
    (target : Word (width (layout dataWidth budget)))
    (outsideCpu : ∀ register,target≠cpuAddress dataWidth register)
    (outsideDirectory : ∀ entry,target≠directoryAddress dataWidth entry) :
    (install dataWidth state memory).1 target=memory target := by
  change (directoryInstall dataWidth (cpuInstall dataWidth state memory).1).1 target=memory target
  exact (fill_outside _ _ _ _ target (fun entry _=>outsideDirectory entry)).trans
    (fill_outside _ _ _ _ target (fun register _=>outsideCpu register))

theorem install_old (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget))
    (region : WordHashCommonLayout.Region) (target : Word (width (layout dataWidth budget)))
    (inside : WordHashCommonLayout.Within (layout dataWidth budget) region target) :
    (install dataWidth state memory).1 target=memory target :=
  install_outside dataWidth state memory target
    (fun register=>cpu_outside_old dataWidth register region target inside)
    (fun entry=>directory_outside_old dataWidth entry region target inside)

theorem install_code (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget))
    (pc field : Nat) (pcRoom : pc<WordHashCommonROMInstall.nativeCode.length) (fieldRoom : field<6) :
    (install dataWidth state memory).1 (WordHashCommonROMInstall.codeAddress dataWidth budget pc field)=
      memory (WordHashCommonROMInstall.codeAddress dataWidth budget pc field) := by
  apply install_outside
  · intro register same
    exact (Nat.ne_of_lt (code_before_cpu dataWidth pc field register pcRoom fieldRoom)) (congrArg Fin.val same)
  · intro entry same
    exact (Nat.ne_of_lt (code_before_directory dataWidth pc field entry pcRoom fieldRoom)) (congrArg Fin.val same)

end DynamicLexBFS.WordHashCommonBackendFiniteStorage
