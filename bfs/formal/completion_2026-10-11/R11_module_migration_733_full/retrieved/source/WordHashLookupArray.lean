module
public import WordHashLookupPacketExec
public import WordHashLookupMachineConstructed

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLookupArray
open WordHashLookupPacket WordHashLookupMachine WordHashBucketLookup

def record (width : Nat) (node : WordHashLinkedLookup.Node) : WordHashLookupPacketExec.Record width :=
  ⟨word width node.key,word width node.value,word width node.next⟩

def create (width : Nat) (records : List Entry) : Array (Option (WordHashLookupPacketExec.Record width)) :=
  Array.ofFn fun index : Fin records.length =>
    ((WordHashLinkedBuild.build records 1).2 (index.val+1)).map (record width)

def read {width : Nat} (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (address : Word width) : Option (WordHashLookupPacketExec.Record width) :=
  if address.val=0 then none else (data[address.val-1]?).getD none

theorem size (width : Nat) (records : List Entry) : (create width records).size=records.length := by
  simp only [create,Array.size_ofFn]

theorem record_view (width : Nat) (node : WordHashLinkedLookup.Node)
    (hk : node.key<2^width) (hv : node.value<2^width) (hn : node.next<2^width) :
    let stored := record width node
    WordHashLinkedLookup.Node.mk stored.key.val stored.value.val stored.next.val=node := by
  cases node
  simp only [record,word_value,hk,hv,hn]

theorem read_view (width : Nat) (records : List Entry) (address : Word width)
    (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : records.length+1<2^width) :
    (read (create width records) address).map
      (fun node => WordHashLinkedLookup.Node.mk node.key.val node.value.val node.next.val)=
      (WordHashLinkedBuild.build records 1).2 address.val := by
  have hh := WordHashLookupMachineConstructed.heap_fits width records 1 hv (by omega)
  by_cases hz : address.val=0
  · simp only [read,hz,ite_true,Option.map_none]
    symm
    exact WordHashLinkedBuild.below_empty records 1 0 (by omega)
  · by_cases hi : address.val-1<records.length
    · have he : address.val-1+1=address.val := by omega
      have hi' : address.val-1<(create width records).size := by rw [size];exact hi
      simp only [read,hz,ite_false]
      rw [Array.getElem?_eq_getElem hi']
      simp only [Option.getD_some,create,Array.getElem_ofFn]
      rw [he,Option.map_map]
      cases hm : (WordHashLinkedBuild.build records 1).2 address.val with
      | none => rfl
      | some node =>
        simp only [Option.map_some]
        obtain ⟨hk,hv,hn⟩ := hh address.val node hm
        exact congrArg some (record_view width node hk hv hn)
    · have hi' : (create width records).size≤address.val-1 := by rw [size];omega
      simp only [read,hz,ite_false,Array.getElem?_eq_none hi',Option.getD_none,Option.map_none]
      cases hm : (WordHashLinkedBuild.build records 1).2 address.val with
      | none => rfl
      | some node =>
        have hb := WordHashLinkedBuild.support records 1 address.val node hm
        omega

theorem heap_view (width : Nat) (records : List Entry) (address : Nat)
    (ha : address<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : records.length+1<2^width) :
    WordHashLookupPacketExec.heapView (read (create width records)) address=
      (WordHashLinkedBuild.build records 1).2 address := by
  have h := read_view width records (word width address) hv hc
  simpa only [WordHashLookupPacketExec.heapView,word_value width address ha] using h

theorem chain_transport (width : Nat) (source : WordHashLinkedLookup.Heap)
    (heap : WordHashLookupPacketExec.Heap width) (address : Nat) (records : List Entry)
    (hh : HeapFits width source) (ha : address<2^width)
    (he : ∀ address,address<2^width → WordHashLookupPacketExec.heapView heap address=source address)
    (hc : WordHashLinkedLookup.Chain source address records) :
    WordHashLinkedLookup.Chain (WordHashLookupPacketExec.heapView heap) address records := by
  induction hc with
  | nil => exact WordHashLinkedLookup.Chain.nil
  | cons address node rest hn hs ht ih =>
    exact WordHashLinkedLookup.Chain.cons address node rest hn
      (by rw [he address ha];exact hs) (ih (hh address node hs).2.2)

theorem chain (width : Nat) (records : List Entry)
    (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width) (hc : records.length+1<2^width) :
    WordHashLinkedLookup.Chain (WordHashLookupPacketExec.heapView (read (create width records)))
      (WordHashLinkedBuild.build records 1).1 records := by
  have hh := WordHashLookupMachineConstructed.heap_fits width records 1 hv (by omega)
  have ha := WordHashLookupMachineConstructed.head_range records 1
  have hb : (WordHashLinkedBuild.build records 1).1<2^width := by
    rcases ha with hz | ho
    · rw [hz];omega
    · rw [ho];omega
  exact chain_transport width _ _ _ records hh hb
    (fun address ha => heap_view width records address ha hv hc)
    (WordHashLinkedBuild.chain records 1 (by omega))

def storageWords {width : Nat} (data : Array (Option (WordHashLookupPacketExec.Record width))) : Nat :=
  4*data.size+1

theorem storage (width : Nat) (records : List Entry) : storageWords (create width records)=4*records.length+1 := by
  simp only [storageWords,size]

end DynamicLexBFS.WordHashLookupArray
