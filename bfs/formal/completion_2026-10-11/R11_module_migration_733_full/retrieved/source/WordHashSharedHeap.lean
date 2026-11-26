module
public import WordHashPackedArray
public import WordHashLinkedBuild

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSharedHeap
open WordHashLookupPacket WordHashLinkedLookup

def node {width : Nat} (stored : WordHashLookupPacketExec.Record width) : Node :=
  ⟨stored.key.val,stored.value.val,stored.next.val⟩

def heap {width : Nat} (data : Array (Option (WordHashLookupPacketExec.Record width))) : Heap :=
  fun address => if address=0 then none else ((data[address-1]?).getD none).map node

theorem read_view (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width))) (address : Word width) :
    (WordHashLookupArray.read data address).map node=heap data address.val := by
  by_cases hz : address.val=0 <;> simp [WordHashLookupArray.read,heap,hz]

theorem heap_word (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width))) (address : Nat)
    (ha : address<2^width) :
    WordHashLookupPacketExec.heapView (WordHashLookupArray.read data) address=heap data address := by
  change (WordHashLookupArray.read data (word width address)).map node=heap data address
  rw [read_view,word_value width address ha]

theorem heap_fits (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width))) :
    WordHashLookupMachine.HeapFits width (heap data) := by
  intro address stored hs
  by_cases hz : address=0
  · simp only [heap,hz,ite_true] at hs;cases hs
  · simp only [heap,hz,ite_false] at hs
    cases ht : (data[address-1]?).getD none with
    | none => simp only [ht,Option.map_none] at hs;cases hs
    | some entry =>
      simp only [ht,Option.map_some] at hs
      have he := Option.some.inj hs;subst stored
      exact ⟨entry.key.isLt,entry.value.isLt,entry.next.isLt⟩

theorem write (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (index : Nat) (stored : WordHashLookupPacketExec.Record width) (hi : index<data.size) :
    heap (data.setIfInBounds index (some stored))=WordHashLinkedBuild.write (heap data) (index+1) (node stored) := by
  funext address
  by_cases hz : address=0
  · subst address
    simp only [heap,ite_true,WordHashLinkedBuild.write]
    rw [ite_eq_right (by omega)]
  · by_cases he : address=index+1
    · subst address
      have hn : index+1≠0 := by omega
      simp only [heap,hn,ite_false,Nat.add_sub_cancel,Array.getElem?_setIfInBounds_self_of_lt hi,
        Option.getD_some,Option.map_some,WordHashLinkedBuild.write,ite_true]
    · have hn : index≠address-1 := by omega
      simp only [heap,hz,ite_false,Array.getElem?_setIfInBounds_ne hn,WordHashLinkedBuild.write,he]

theorem blank (width capacity : Nat) :
    heap (Array.replicate capacity (none : Option (WordHashLookupPacketExec.Record width)))=fun _ => none := by
  funext address
  by_cases hz : address=0
  · simp only [heap,hz,ite_true]
  · simp only [heap,hz,ite_false,Array.getElem?_replicate]
    split <;> rfl

theorem packed_view (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width))) (address : Nat)
    (ha : address<2^width) (hw : 1<2^width) (hc : 4*data.size<2^width) :
    WordHashLookupPacketExec.heapView (WordHashPackedArray.read width (WordHashPackedArray.pack width data)) address=
      heap data address := by
  have he : WordHashPackedArray.read width (WordHashPackedArray.pack width data)=WordHashLookupArray.read data := by
    funext pointer
    exact WordHashPackedArray.read_pack width data pointer hw hc
  rw [he]
  exact heap_word width data address ha

end DynamicLexBFS.WordHashSharedHeap
