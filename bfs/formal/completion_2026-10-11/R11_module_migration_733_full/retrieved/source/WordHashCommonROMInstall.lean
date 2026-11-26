module
public import WordHashCommonPlanCodec

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMInstall
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout address)
open WordHashCommonRAM (Memory Rep Typed)
open WordHashCommonLoaderPlan (Op)

def flatten : List (WordHashCommonFamily.Entry × List Op) → List Op
  | [] => []
  | (_,plan)::rest => plan++flatten rest

theorem flatten_length (table : List (WordHashCommonFamily.Entry × List Op)) :
    (flatten table).length=WordHashCommonPlanCatalogue.operations table := by
  induction table with
  | nil => rfl
  | cons head rest ih => obtain ⟨key,plan⟩:=head;simp only [flatten,List.length_append,WordHashCommonPlanCatalogue.operations,ih]

@[irreducible] def nativeCode : List Op := flatten WordHashCommonPlanCatalogue.catalogue

theorem nativeCode_length : nativeCode.length+1=WordHashCommonPlanCatalogue.capacity := by
  unfold nativeCode
  exact (congrArg (fun count : Nat=>count+1) (flatten_length WordHashCommonPlanCatalogue.catalogue)).trans
    WordHashCommonPlanCatalogue.catalogue_operations

def codeAddress (dataWidth reserved pc field : Nat) : Word (width (layout dataWidth reserved)) :=
  address dataWidth reserved (6*pc+field)

def fields (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved)) (pc : Nat) (op : Op) : Nat → Memory (layout dataWidth reserved)
  | 0 => memory
  | n+1 => WordHashCommonRAM.write (fields dataWidth reserved memory pc op n) (codeAddress dataWidth reserved pc n)
      (word (width (layout dataWidth reserved)) (WordHashCommonPlanCodec.rawField op n))

theorem code_address_injective (dataWidth reserved left right a b : Nat)
    (hl : 6*left+a<reserved) (hr : 6*right+b<reserved) (ha : a<6) (hb : b<6)
    (same : codeAddress dataWidth reserved left a=codeAddress dataWidth reserved right b) : left=right ∧ a=b := by
  have h:=WordHashCommonROMLayout.address_injective dataWidth reserved (6*left+a) (6*right+b) hl hr same
  constructor <;> omega

theorem fields_read (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved)) (pc : Nat) (op : Op)
    (n : Nat) (hn : n≤6) (room : 6*pc+6≤reserved) (index : Nat) (inside : index<n) :
    fields dataWidth reserved memory pc op n (codeAddress dataWidth reserved pc index)=
      WordHashCommonInstall.field (WordHashCommonPlanCodec.encode (layout dataWidth reserved) op) index := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only [fields]
    by_cases same : index=n
    · subst index
      rw [WordHashCommonRAM.write_same]
      exact WordHashCommonPlanCodec.field_correct _ op n
    · rw [WordHashCommonRAM.write_other]
      · exact ih (by omega) (by omega)
      · intro eqv
        exact same (code_address_injective dataWidth reserved pc pc index n (by omega) (by omega) (by omega) (by omega) eqv).2

theorem fields_outside (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved)) (pc : Nat) (op : Op)
    (n : Nat) (target : Word (width (layout dataWidth reserved)))
    (outside : ∀ index,index<n → target≠codeAddress dataWidth reserved pc index) :
    fields dataWidth reserved memory pc op n target=memory target := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fields,WordHashCommonRAM.write_other _ _ _ _ (outside n (by omega))]
    exact ih (fun index hi=>outside index (by omega))

theorem fields_rep (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved))
    (logical : Typed (layout dataWidth reserved)) (h : Rep (layout dataWidth reserved) memory logical)
    (pc : Nat) (op : Op) (n : Nat) (room : 6*pc+n≤reserved) :
    Rep (layout dataWidth reserved) (fields dataWidth reserved memory pc op n) logical := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact WordHashCommonROMLayout.write_rep dataWidth reserved (6*pc+n) (by omega)
      _ logical (ih (by omega)) _

def Loaded (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved)) (pc : Nat) (op : Op) : Prop :=
  ∀ field,field<6 → memory (codeAddress dataWidth reserved pc field)=
    WordHashCommonInstall.field (WordHashCommonPlanCodec.encode (layout dataWidth reserved) op) field

theorem fields_loaded (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved)) (pc : Nat) (op : Op)
    (room : 6*pc+6≤reserved) : Loaded dataWidth reserved (fields dataWidth reserved memory pc op 6) pc op :=
  fun field hf=>fields_read dataWidth reserved memory pc op 6 (by decide) room field hf

def install (dataWidth reserved : Nat) : Memory (layout dataWidth reserved) → Nat → List Op → Memory (layout dataWidth reserved)
  | memory,_,[] => memory
  | memory,pc,op::rest => install dataWidth reserved (fields dataWidth reserved memory pc op 6) (pc+1) rest

theorem install_rep (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved))
    (logical : Typed (layout dataWidth reserved)) (h : Rep (layout dataWidth reserved) memory logical)
    (pc : Nat) (ops : List Op) (room : 6*(pc+ops.length)≤reserved) :
    Rep (layout dataWidth reserved) (install dataWidth reserved memory pc ops) logical := by
  induction ops generalizing memory pc with
  | nil => exact h
  | cons op rest ih =>
    have here : 6*pc+6≤reserved := by simp only [List.length_cons] at room;omega
    have later : 6*(pc+1+rest.length)≤reserved := by simp only [List.length_cons] at room;omega
    exact ih _ (fields_rep dataWidth reserved memory logical h pc op 6 here) (pc+1) later

theorem install_before (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved))
    (pc : Nat) (ops : List Op) (room : 6*(pc+ops.length)≤reserved)
    (old field : Nat) (before : old<pc) (hf : field<6) :
    install dataWidth reserved memory pc ops (codeAddress dataWidth reserved old field)=
      memory (codeAddress dataWidth reserved old field) := by
  induction ops generalizing memory pc with
  | nil => rfl
  | cons op rest ih =>
    have here : 6*pc+6≤reserved := by simp only [List.length_cons] at room;omega
    rw [install,ih _ (pc+1) (by simp only [List.length_cons] at room;omega) (by omega)]
    apply fields_outside
    intro index hi same
    have eqpc:=(code_address_injective dataWidth reserved old pc field index (by omega) (by omega) hf hi same).1
    omega

def ImageLoaded (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved)) : Nat → List Op → Prop
  | _,[] => True
  | pc,op::rest => Loaded dataWidth reserved memory pc op ∧ ImageLoaded dataWidth reserved memory (pc+1) rest

theorem install_loaded (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved))
    (pc : Nat) (ops : List Op) (room : 6*(pc+ops.length)≤reserved) :
    ImageLoaded dataWidth reserved (install dataWidth reserved memory pc ops) pc ops := by
  induction ops generalizing memory pc with
  | nil => trivial
  | cons op rest ih =>
    have here : 6*pc+6≤reserved := by simp only [List.length_cons] at room;omega
    have later : 6*(pc+1+rest.length)≤reserved := by simp only [List.length_cons] at room;omega
    have loaded:=fields_loaded dataWidth reserved memory pc op here
    change Loaded dataWidth reserved (install dataWidth reserved (fields dataWidth reserved memory pc op 6) (pc+1) rest) pc op ∧ _
    refine ⟨?_,ih _ (pc+1) later⟩
    intro field hf
    rw [install_before dataWidth reserved _ (pc+1) rest later pc field (by omega) hf]
    exact loaded field hf

def fetch (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved)) (pc : Nat) : WordHashCommonCode.Fields (layout dataWidth reserved) :=
  ⟨memory (codeAddress dataWidth reserved pc 0),memory (codeAddress dataWidth reserved pc 1),
    memory (codeAddress dataWidth reserved pc 2),memory (codeAddress dataWidth reserved pc 3),
    memory (codeAddress dataWidth reserved pc 4),memory (codeAddress dataWidth reserved pc 5)⟩

theorem fetch_loaded (dataWidth reserved : Nat) (memory : Memory (layout dataWidth reserved)) (pc : Nat) (op : Op)
    (h : Loaded dataWidth reserved memory pc op) : fetch dataWidth reserved memory pc=WordHashCommonPlanCodec.encode (layout dataWidth reserved) op := by
  have h0:=h 0 (by decide);have h1:=h 1 (by decide);have h2:=h 2 (by decide)
  have h3:=h 3 (by decide);have h4:=h 4 (by decide);have h5:=h 5 (by decide)
  dsimp only [WordHashCommonInstall.field] at h0 h1 h2 h3 h4 h5
  cases eqv:WordHashCommonPlanCodec.encode (layout dataWidth reserved) op
  simp only [fetch,h0,h1,h2,h3,h4,h5,eqv]

theorem fetched_step (dataWidth reserved : Nat) (pc : Nat) (op : Op)
    (state : WordHashCommonMetadataMachine.State (layout dataWidth reserved))
    (h : Loaded dataWidth reserved state.core.memory pc op) :
    WordHashCommonLoaderPlan.step (WordHashCommonPlanCodec.decode (fetch dataWidth reserved state.core.memory pc)) state=
      WordHashCommonLoaderPlan.step op state := by
  rw [fetch_loaded dataWidth reserved state.core.memory pc op h,WordHashCommonPlanCodec.decoded_step]

theorem room_from_length (count capacity : Nat) (h : count+1=capacity) : 6*count≤6*capacity+128 := by omega

theorem actual_catalogue_room : 6*nativeCode.length≤WordHashCommonROMLayout.budget :=
  room_from_length nativeCode.length WordHashCommonPlanCatalogue.capacity nativeCode_length

theorem actual_catalogue_loaded (dataWidth : Nat) (memory : Memory (layout dataWidth WordHashCommonROMLayout.budget)) :
    ImageLoaded dataWidth WordHashCommonROMLayout.budget
      (install dataWidth WordHashCommonROMLayout.budget memory 0 nativeCode) 0 nativeCode :=
  install_loaded dataWidth WordHashCommonROMLayout.budget memory 0 nativeCode (by simpa only [Nat.zero_add] using actual_catalogue_room)

end DynamicLexBFS.WordHashCommonROMInstall
