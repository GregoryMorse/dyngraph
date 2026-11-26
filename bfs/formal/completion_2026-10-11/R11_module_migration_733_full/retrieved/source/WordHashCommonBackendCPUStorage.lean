module
public import WordHashCommonBackendOwnedCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUStorage
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonRAM (Memory write)
open WordHashCommonBackendOwnedCaller (CPURegister State)
attribute [local irreducible] WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def index {α : Type} [DecidableEq α] (target : α) : List α → Nat
  | [] => 0
  | head::rest => if head=target then 0 else index target rest+1

def decode {α : Type} : List α → Nat → Option α
  | [],_ => none
  | head::_,0 => some head
  | _::rest,n+1 => decode rest n

theorem index_lt {α : Type} [DecidableEq α] (target : α) (entries : List α) (member : target∈entries) :
    index target entries<entries.length := by
  induction entries with
  | nil => cases member
  | cons head rest ih =>
    by_cases same : head=target
    · simp only [index,same,ite_true,List.length_cons];omega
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

theorem cpu_words_eq : cpuWords=85 := WordHashCommonBackendOwnedCaller.registers_length

def cpuIndex (register : CPURegister) : Fin cpuWords :=
  ⟨index register WordHashCommonBackendOwnedCaller.registers,
    index_lt register _ (WordHashCommonBackendOwnedCaller.registers_complete register)⟩

theorem cpu_index_injective {left right : CPURegister} (same : cpuIndex left=cpuIndex right) : left=right := by
  have indices : index left WordHashCommonBackendOwnedCaller.registers=index right WordHashCommonBackendOwnedCaller.registers :=
    congrArg Fin.val same
  have decoded:=congrArg (decode WordHashCommonBackendOwnedCaller.registers) indices
  rw [index_decode left _ (WordHashCommonBackendOwnedCaller.registers_complete left),
    index_decode right _ (WordHashCommonBackendOwnedCaller.registers_complete right)] at decoded
  exact Option.some.inj decoded

theorem bank_fits (dataWidth : Nat) :
    WordHashCommonLayout.past (layout dataWidth budget)+(budget+cpuWords)<2^(width (layout dataWidth budget)) := by
  rw [cpu_words_eq]
  apply WordHashCommonROMLayout.extra_fits
  dsimp only [layout,WordHashCommonLayout.privateWords]
  omega

def address (dataWidth : Nat) (register : CPURegister) : Word (width (layout dataWidth budget)) :=
  word (width (layout dataWidth budget))
    (WordHashCommonLayout.past (layout dataWidth budget)+budget+(cpuIndex register).val)

theorem address_value (dataWidth : Nat) (register : CPURegister) :
    (address dataWidth register).val=
      WordHashCommonLayout.past (layout dataWidth budget)+budget+(cpuIndex register).val := by
  apply WordHashLookupPacket.word_value
  have bound:=(cpuIndex register).isLt
  have room:=bank_fits dataWidth
  omega

theorem address_injective (dataWidth : Nat) {left right : CPURegister}
    (same : address dataWidth left=address dataWidth right) : left=right := by
  have values:=congrArg (fun value : Word (width (layout dataWidth budget))=>value.val) same
  rw [address_value,address_value] at values
  apply cpu_index_injective
  apply Fin.ext
  omega

theorem reserved_before_cpu (dataWidth offset : Nat) (inside : offset<budget) (register : CPURegister) :
    (WordHashCommonROMLayout.address dataWidth budget offset).val<(address dataWidth register).val := by
  rw [WordHashCommonROMLayout.address_value dataWidth budget offset inside,address_value]
  omega

theorem old_before_cpu (dataWidth : Nat) (register : CPURegister) (region : WordHashCommonLayout.Region)
    (target : Word (width (layout dataWidth budget))) (inside : WordHashCommonLayout.Within (layout dataWidth budget) region target) :
    target.val<(address dataWidth register).val := by
  have before:=WordHashCommonROMLayout.old_region_before (layout dataWidth budget) region target inside
  rw [address_value]
  omega

def fill {cfg : Layout} {α : Type} [DecidableEq α]
    (location value : α → Word (width cfg)) : List α → Memory cfg → Memory cfg × Nat
  | [],memory => (memory,0)
  | head::rest,memory =>
    let later:=fill location value rest (write memory (location head) (value head))
    (later.1,1+later.2)

theorem fill_read {cfg : Layout} {α : Type} [DecidableEq α]
    (location value : α → Word (width cfg)) (injective : Function.Injective location)
    (keys : List α) (memory : Memory cfg) (target : α) :
    (fill location value keys memory).1 (location target)=
      if target∈keys then value target else memory (location target) := by
  induction keys generalizing memory with
  | nil => simp only [fill,List.not_mem_nil,ite_false]
  | cons head rest ih =>
    change (fill location value rest (write memory (location head) (value head))).1 (location target)=_
    rw [ih]
    by_cases later : target∈rest
    · simp only [later,ite_true,List.mem_cons,or_true]
    · by_cases same : target=head
      · subst target
        simp only [later,ite_false,List.mem_cons,true_or,ite_true,WordHashCommonRAM.write_same]
      · have different : location target≠location head := fun eqv=>same (injective eqv)
        rw [WordHashCommonRAM.write_other _ _ _ _ different]
        simp only [List.mem_cons,same,later,false_or,ite_false]

theorem fill_outside {cfg : Layout} {α : Type} [DecidableEq α]
    (location value : α → Word (width cfg)) (keys : List α) (memory : Memory cfg)
    (target : Word (width cfg)) (outside : ∀ key,key∈keys → target≠location key) :
    (fill location value keys memory).1 target=memory target := by
  induction keys generalizing memory with
  | nil => rfl
  | cons head rest ih =>
    change (fill location value rest (write memory (location head) (value head))).1 target=memory target
    rw [ih _ (fun key member=>outside key (List.mem_cons_of_mem head member))]
    exact WordHashCommonRAM.write_other _ _ _ _ (outside head List.mem_cons_self)

theorem fill_count {cfg : Layout} {α : Type} [DecidableEq α]
    (location value : α → Word (width cfg)) (keys : List α) (memory : Memory cfg) :
    (fill location value keys memory).2=keys.length := by
  induction keys generalizing memory with
  | nil => rfl
  | cons head rest ih =>
    change 1+(fill location value rest (write memory (location head) (value head))).2=(head::rest).length
    rw [ih,List.length_cons]
    omega

def install (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget)) :
    Memory (layout dataWidth budget) × Nat :=
  fill (address dataWidth) (WordHashCommonBackendOwnedCaller.read state)
    WordHashCommonBackendOwnedCaller.registers memory

theorem install_read (dataWidth : Nat) (state : State dataWidth)
    (memory : Memory (layout dataWidth budget)) (register : CPURegister) :
    (install dataWidth state memory).1 (address dataWidth register)=
      WordHashCommonBackendOwnedCaller.read state register := by
  unfold install
  rw [fill_read _ _ (fun _ _ eqv=>address_injective dataWidth eqv)]
  exact ite_eq_left (WordHashCommonBackendOwnedCaller.registers_complete register)

theorem install_count (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget)) :
    (install dataWidth state memory).2=85 := by
  unfold install
  rw [fill_count,WordHashCommonBackendOwnedCaller.registers_length]

theorem install_outside (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget))
    (target : Word (width (layout dataWidth budget))) (outside : ∀ register,target≠address dataWidth register) :
    (install dataWidth state memory).1 target=memory target :=
  fill_outside _ _ _ _ target (fun register _=>outside register)

theorem install_reserved (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget))
    (offset : Nat) (inside : offset<budget) :
    (install dataWidth state memory).1 (WordHashCommonROMLayout.address dataWidth budget offset)=
      memory (WordHashCommonROMLayout.address dataWidth budget offset) := by
  apply install_outside
  intro register same
  exact Nat.ne_of_lt (reserved_before_cpu dataWidth offset inside register) (congrArg Fin.val same)

theorem install_old (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget))
    (region : WordHashCommonLayout.Region) (target : Word (width (layout dataWidth budget)))
    (inside : WordHashCommonLayout.Within (layout dataWidth budget) region target) :
    (install dataWidth state memory).1 target=memory target := by
  apply install_outside
  intro register same
  exact Nat.ne_of_lt (old_before_cpu dataWidth register region target inside) (congrArg Fin.val same)

theorem install_header (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget)) :
    (install dataWidth state memory).1 (WordHashCommonROMFetch.headerAddress dataWidth budget)=
      memory (WordHashCommonROMFetch.headerAddress dataWidth budget) :=
  install_reserved dataWidth state memory _ WordHashCommonROMFetch.header_room

theorem install_directory (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget))
    (loaded : WordHashCommonROMDirectoryIndex.Loaded dataWidth memory) :
    WordHashCommonROMDirectoryIndex.Loaded dataWidth (install dataWidth state memory).1 := by
  intro slot inside
  rw [install_reserved dataWidth state memory _ (WordHashCommonROMDirectoryIndex.slot_room slot inside)]
  exact loaded slot inside

theorem install_rep (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (represented : WordHashCommonRAM.Rep (layout dataWidth budget) memory logical) :
    WordHashCommonRAM.Rep (layout dataWidth budget) (install dataWidth state memory).1 logical := by
  constructor
  · intro target
    rw [install_old dataWidth state memory .heap _ (WordHashCommonRAM.data_within _ _)]
    exact represented.heap target
  · intro target
    rw [install_old dataWidth state memory .registers _ (WordHashCommonLayout.register_within _ _)]
    exact represented.registers target
  · intro target
    rw [install_old dataWidth state memory .scratch _ (WordHashCommonLayout.scratch_within _ _)]
    exact represented.scratch target
  · rw [install_old dataWidth state memory .control _ (WordHashCommonLayout.control_within _ _ (by decide))]
    exact represented.pc

theorem install_code (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget))
    (pc field : Nat) (room : 6*pc+6≤budget) (fieldRoom : field<6) :
    (install dataWidth state memory).1 (WordHashCommonROMInstall.codeAddress dataWidth budget pc field)=
      memory (WordHashCommonROMInstall.codeAddress dataWidth budget pc field) :=
  install_reserved dataWidth state memory _ (by omega)

theorem install_image (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget))
    (pc : Nat) (ops : List WordHashCommonLoaderPlan.Op) (room : 6*(pc+ops.length)≤budget)
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget memory pc ops) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget (install dataWidth state memory).1 pc ops := by
  induction ops generalizing pc with
  | nil => trivial
  | cons op rest ih =>
    have here : 6*pc+6≤budget := by simp only [List.length_cons] at room;omega
    constructor
    · intro field inside
      rw [install_code dataWidth state memory pc field here inside]
      exact loaded.1 field inside
    · exact ih (pc+1) (by simp only [List.length_cons] at room;omega) loaded.2

theorem install_ROM (dataWidth : Nat) (state : State dataWidth) (memory : Memory (layout dataWidth budget))
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget memory 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget (install dataWidth state memory).1 0 WordHashCommonROMInstall.nativeCode := by
  apply install_image dataWidth state memory 0 _ _ loaded
  have arithmetic (n capacity : Nat) (eqv : n+1=capacity) : 6*(0+n)≤6*capacity+128 := by omega
  exact arithmetic _ _ WordHashCommonROMInstall.nativeCode_length

theorem callback_preserves_cpu (dataWidth : Nat) (key : WordHashCommonFamily.Entry)
    (state : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (represented : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical)
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode)
    (register : CPURegister) :
    (WordHashCommonROMNativeCall.invoke dataWidth key state).1.core.memory (address dataWidth register)=
      state.core.memory (address dataWidth register) := by
  apply WordHashCommonROMNativeCall.invoke_extra dataWidth key state logical represented base mask directory rom
  · rw [address_value];omega
  · intro same
    have before:=reserved_before_cpu dataWidth WordHashCommonROMFetch.headerOffset WordHashCommonROMFetch.header_room register
    exact Nat.ne_of_lt before (congrArg Fin.val same).symm

end DynamicLexBFS.WordHashCommonBackendCPUStorage
