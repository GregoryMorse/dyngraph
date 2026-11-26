module
public import WordHashCommonROMCatalogueRun

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMDirectoryLayout
open WordHashCommonLayout (width past)
open WordHashCommonROMLayout (layout budget)
open WordHashLookupPacket (Word word)

def start : Nat := WordHashCommonROMFetch.headerOffset+1
def offset (row field : Nat) : Nat := start+2*row+field
def address (dataWidth row field : Nat) : Word (width (layout dataWidth budget)) :=
  WordHashCommonROMLayout.address dataWidth budget (offset row field)

theorem room (row field : Nat) (hr : row<49) (hf : field<2) : offset row field<budget := by
  have generic (capacity row field : Nat) (hr : row<49) (hf : field<2) :
      (6*capacity+1)+2*row+field<6*capacity+128 := by omega
  exact generic WordHashCommonPlanCatalogue.capacity row field hr hf

theorem cells_room : start+2*49≤budget := by
  have generic (capacity : Nat) : (6*capacity+1)+2*49≤6*capacity+128 := by omega
  exact generic WordHashCommonPlanCatalogue.capacity

theorem after_header (row field : Nat) : WordHashCommonROMFetch.headerOffset<offset row field := by
  dsimp only [offset,start]
  omega

theorem address_value (dataWidth row field : Nat) (hr : row<49) (hf : field<2) :
    (address dataWidth row field).val=past (layout dataWidth budget)+offset row field :=
  WordHashCommonROMLayout.address_value dataWidth budget _ (room row field hr hf)

theorem header_ne (dataWidth row field : Nat) (hr : row<49) (hf : field<2) :
    address dataWidth row field≠WordHashCommonROMFetch.headerAddress dataWidth budget := by
  intro same
  have equal:=WordHashCommonROMLayout.address_injective dataWidth budget (offset row field)
    WordHashCommonROMFetch.headerOffset (room row field hr hf) WordHashCommonROMFetch.header_room same
  have later:=after_header row field
  omega

theorem capacity_fits (dataWidth : Nat) : WordHashCommonPlanCatalogue.capacity<2^(width (layout dataWidth budget)) := by
  have generic (capacity : Nat) : capacity<6*capacity+128 := by omega
  have hb : WordHashCommonPlanCatalogue.capacity<budget := generic WordHashCommonPlanCatalogue.capacity
  have hr:=WordHashCommonROMLayout.reserved_fits dataWidth budget
  exact Nat.lt_trans hb (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hr)

theorem position_fits (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) :
    WordHashCommonROMCatalogueRun.position entry<2^(width (layout dataWidth budget)) := by
  have h:=WordHashCommonROMCatalogueRun.position_room entry
  exact Nat.lt_of_le_of_lt (by omega) (capacity_fits dataWidth)

theorem length_fits (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) :
    (WordHashCommonPlanCatalogue.code entry).length<2^(width (layout dataWidth budget)) := by
  have h:=WordHashCommonROMCatalogueRun.position_room entry
  exact Nat.lt_of_le_of_lt (by omega) (capacity_fits dataWidth)

theorem length_word (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) :
    (word (width (layout dataWidth budget)) (WordHashCommonPlanCatalogue.code entry).length).val=
      (WordHashCommonPlanCatalogue.code entry).length :=
  WordHashLookupPacket.word_value _ _ (length_fits dataWidth entry)

end DynamicLexBFS.WordHashCommonROMDirectoryLayout
