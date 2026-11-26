module
public import WordHashCommonROMDirectoryCells

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMDirectoryIndex
open WordHashCommonFamily (Entry inventory)
open WordHashCommonPlanCatalogue (code)
open WordHashCommonROMCatalogueRun (position)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width)
open WordHashCommonROMDirectoryLayout (address offset start)
open WordHashLookupPacket (word)

def words : List Entry → List Nat
  | [] => []
  | entry::rest => position entry::(code entry).length::words rest

theorem words_length (entries : List Entry) : (words entries).length=2*entries.length := by
  induction entries with
  | nil => rfl
  | cons entry rest ih => simp only [words,List.length_cons,ih,Nat.mul_succ] <;> omega

def pick : List Nat → Nat → Nat
  | [],_ => 0
  | head::_,0 => head
  | _::rest,index+1 => pick rest index

theorem pick_value (numbers : List Nat) (index : Nat) (hi : index<numbers.length) : pick numbers index=numbers[index] := by
  induction numbers generalizing index with
  | nil => simp only [List.length_nil] at hi;omega
  | cons head rest ih =>
    cases index with
    | zero => rfl
    | succ index => exact ih index (by simp only [List.length_cons] at hi;omega)

@[irreducible] def values : List Nat := words inventory

theorem values_length : values.length=98 := by
  unfold values
  rw [words_length,WordHashCommonFamily.inventory_length]

theorem actual_room : start+values.length≤budget := by
  rw [values_length]
  exact WordHashCommonROMDirectoryLayout.cells_room

-- The invariant specifies every one of the 98 physical words.
def Loaded (dataWidth : Nat) (memory : WordHashCommonRAM.Memory (layout dataWidth budget)) : Prop :=
  ∀ index,index<values.length → memory (WordHashCommonROMLayout.address dataWidth budget (start+index))=
    word (width (layout dataWidth budget)) (pick values index)

def find (entry : Entry) : List Entry → Nat
  | [] => 0
  | key::rest => if key=entry then 0 else 1+find entry rest

@[irreducible] def index (entry : Entry) : Nat := find entry inventory

theorem find_bound (entries : List Entry) (entry : Entry) (member : entry∈entries) : find entry entries<entries.length := by
  induction entries with
  | nil => cases member
  | cons head rest ih =>
    by_cases same : head=entry
    · simp only [find,ite_eq_left same,List.length_cons];omega
    · have later : entry∈rest := by
        rcases List.mem_cons.mp member with eqv|inside
        · exact False.elim (same eqv.symm)
        · exact inside
      have h:=ih later
      simp only [find,ite_eq_right same,List.length_cons]
      omega

theorem index_bound (entry : Entry) : index entry<49 := by
  have h:=find_bound inventory entry (WordHashCommonFamily.inventory_complete entry)
  rw [WordHashCommonFamily.inventory_length] at h
  unfold index
  exact h

theorem words_find (entries : List Entry) (entry : Entry) (member : entry∈entries) :
    pick (words entries) (2*find entry entries)=position entry ∧
    pick (words entries) (2*find entry entries+1)=(code entry).length := by
  induction entries with
  | nil => cases member
  | cons head rest ih =>
    by_cases same : head=entry
    · subst head
      simp only [find,ite_true,words,pick,Nat.mul_zero,Nat.zero_add] <;> trivial
    · have later : entry∈rest := by
        rcases List.mem_cons.mp member with eqv|inside
        · exact False.elim (same eqv.symm)
        · exact inside
      have h:=ih later
      have pos : 2*(1+find entry rest)=(2*find entry rest+1)+1 := by omega
      have len : 2*(1+find entry rest)+1=((2*find entry rest+1)+1)+1 := by omega
      simpa only [find,ite_eq_right same,words,pos,len,pick] using h

theorem values_find (entry : Entry) :
    pick values (2*index entry)=position entry ∧ pick values (2*index entry+1)=(code entry).length := by
  unfold values index
  exact words_find inventory entry (WordHashCommonFamily.inventory_complete entry)

theorem loaded_entry (dataWidth : Nat) (entry : Entry) (memory : WordHashCommonRAM.Memory (layout dataWidth budget))
    (loaded : Loaded dataWidth memory) :
    memory (address dataWidth (index entry) 0)=word (width (layout dataWidth budget)) (position entry) ∧
    memory (address dataWidth (index entry) 1)=word (width (layout dataWidth budget)) (code entry).length := by
  have bound:=index_bound entry
  have count:=values_length
  have h0:=loaded (2*index entry) (by omega)
  have h1:=loaded (2*index entry+1) (by omega)
  rw [(values_find entry).1] at h0
  rw [(values_find entry).2] at h1
  constructor
  · simpa only [address,offset,Nat.add_zero] using h0
  · simpa only [address,offset,Nat.add_assoc] using h1

theorem slot_room (slot : Nat) (h : slot<values.length) : start+slot<budget := by
  have room:=actual_room
  omega

theorem slot_ne_header (dataWidth slot : Nat) (h : slot<values.length) :
    WordHashCommonROMLayout.address dataWidth budget (start+slot)≠WordHashCommonROMFetch.headerAddress dataWidth budget := by
  intro same
  have equal:=WordHashCommonROMLayout.address_injective dataWidth budget (start+slot)
    WordHashCommonROMFetch.headerOffset (slot_room slot h) WordHashCommonROMFetch.header_room same
  dsimp only [start] at equal
  omega

theorem slot_extra (dataWidth slot : Nat) (h : slot<values.length) :
    WordHashCommonLayout.past (layout dataWidth budget)≤
      (WordHashCommonROMLayout.address dataWidth budget (start+slot)).val := by
  rw [WordHashCommonROMLayout.address_value dataWidth budget _ (slot_room slot h)]
  omega

theorem actual_loaded (dataWidth : Nat) (memory : WordHashCommonRAM.Memory (layout dataWidth budget)) :
    Loaded dataWidth (WordHashCommonROMDirectoryCells.install dataWidth memory start values) := by
  intro slot hs
  rw [pick_value values slot hs]
  exact WordHashCommonROMDirectoryCells.install_read dataWidth start values memory actual_room slot hs

end DynamicLexBFS.WordHashCommonROMDirectoryIndex
