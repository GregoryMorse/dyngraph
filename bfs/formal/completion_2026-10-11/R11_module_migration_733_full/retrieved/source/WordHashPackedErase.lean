module
public import WordHashChainErase

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashPackedErase
open WordHashLookupPacket

abbrev Records (width : Nat) := Array (Option (WordHashLookupPacketExec.Record width))

def typed {width : Nat} : Nat → Records width → Word width → Word width → Word width × Records width
  | 0,data,address,_ => (address,data)
  | fuel+1,data,address,key =>
    if address.val=0 then (address,data) else
      match WordHashLookupArray.read data address with
      | none => (address,data)
      | some node =>
        if node.key.val=key.val then (node.next,data.setIfInBounds (address.val-1) none) else
          let tail := typed fuel data node.next key
          if tail.1.val=node.next.val then (address,tail.2)
          else (address,tail.2.setIfInBounds (address.val-1) (some {node with next:=tail.1}))

def packed {width : Nat} : Nat → Array (Word width) → Word width → Word width →
    Word width × Array (Word width)
  | 0,data,address,_ => (address,data)
  | fuel+1,data,address,key =>
    if address.val=0 then (address,data) else
      match WordHashPackedArray.read width data address with
      | none => (address,data)
      | some node =>
        if node.key.val=key.val then
          (node.next,WordHashPackedWrite.write width data (word width (address.val-1)) none) else
          let tail := packed fuel data node.next key
          if tail.1.val=node.next.val then (address,tail.2)
          else (address,WordHashPackedWrite.write width tail.2 (word width (address.val-1))
            (some {node with next:=tail.1}))

theorem typed_size (width fuel : Nat) (data : Records width) (address key : Word width) :
    (typed fuel data address key).2.size=data.size := by
  induction fuel generalizing data address with
  | zero => rfl
  | succ fuel ih =>
    simp only [typed]
    split
    · rfl
    · split
      · rfl
      · split
        · exact Array.size_setIfInBounds
        · split
          · exact ih data _
          · rw [Array.size_setIfInBounds];exact ih data _

theorem read_some (width : Nat) (data : Records width) (address : Word width)
    (node : WordHashLookupPacketExec.Record width)
    (hs : WordHashLookupArray.read data address=some node) :
    address.val≠0 ∧ address.val-1<data.size := by
  by_cases hz : address.val=0
  · simp only [WordHashLookupArray.read,hz,ite_true] at hs;cases hs
  · refine ⟨hz,?_⟩
    by_cases hi : address.val-1<data.size
    · exact hi
    · have hb : data.size≤address.val-1 := by omega
      simp only [WordHashLookupArray.read,hz,ite_false,Array.getElem?_eq_none hb,Option.getD_none] at hs
      cases hs

theorem heap_clear (width : Nat) (data : Records width) (index : Nat) (hi : index<data.size) :
    WordHashSharedHeap.heap (data.setIfInBounds index none)=
      WordHashChainErase.clear (WordHashSharedHeap.heap data) (index+1) := by
  funext address
  by_cases hz : address=0
  · subst address
    simp only [WordHashSharedHeap.heap,ite_true,WordHashChainErase.clear]
    rw [ite_eq_right (by omega)]
  · by_cases he : address=index+1
    · subst address
      have hn : index+1≠0 := by omega
      simp only [WordHashSharedHeap.heap,hn,ite_false,Nat.add_sub_cancel,
        Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some,Option.map_none,
        WordHashChainErase.clear,ite_true]
    · have hn : index≠address-1 := by omega
      simp only [WordHashSharedHeap.heap,hz,ite_false,Array.getElem?_setIfInBounds_ne hn,
        WordHashChainErase.clear,he]

theorem typed_view (width fuel : Nat) (data : Records width) (address key : Word width) :
    ((typed fuel data address key).1.val,WordHashSharedHeap.heap (typed fuel data address key).2)=
      WordHashChainErase.erase fuel (WordHashSharedHeap.heap data) address.val key.val := by
  induction fuel generalizing data address with
  | zero => rfl
  | succ fuel ih =>
    by_cases hz : address.val=0
    · simp only [typed,WordHashChainErase.erase,hz,ite_true]
    · cases hs : WordHashLookupArray.read data address with
      | none =>
        have hh := (WordHashSharedHeap.read_view width data address).symm
        rw [hs] at hh
        simp only [Option.map_none] at hh
        simp only [typed,WordHashChainErase.erase,hz,ite_false,hs,hh]
      | some node =>
        have hh := (WordHashSharedHeap.read_view width data address).symm
        rw [hs] at hh
        simp only [Option.map_some] at hh
        have hb := read_some width data address node hs
        have ha : address.val-1+1=address.val := by omega
        by_cases he : node.key.val=key.val
        · simp only [typed,WordHashChainErase.erase,hz,ite_false,hs,hh,WordHashSharedHeap.node,he,ite_true]
          rw [heap_clear width data (address.val-1) hb.2,ha]
        · have ht := ih data node.next
          simp only [typed,WordHashChainErase.erase,hz,ite_false,hs,hh,WordHashSharedHeap.node,he]
          rw [←ht]
          split
          · rfl
          · have hi : address.val-1<(typed fuel data node.next key).2.size := by
              rw [typed_size];exact hb.2
            rw [WordHashSharedHeap.write width _ (address.val-1) _ hi,ha]
            rfl

theorem packed_size (width fuel : Nat) (data : Array (Word width)) (address key : Word width) :
    (packed fuel data address key).2.size=data.size := by
  induction fuel generalizing data address with
  | zero => rfl
  | succ fuel ih =>
    simp only [packed]
    split
    · rfl
    · split
      · rfl
      · split
        · simp only [WordHashPackedWrite.write,Array.size_setIfInBounds]
        · split
          · exact ih data _
          · simp only [WordHashPackedWrite.write,Array.size_setIfInBounds];exact ih data _

theorem refinement (width fuel : Nat) (data : Records width) (address key : Word width)
    (hw : 1<2^width) (hc : 4*data.size<2^width) :
    packed fuel (WordHashPackedArray.pack width data) address key=
      ((typed fuel data address key).1,WordHashPackedArray.pack width (typed fuel data address key).2) := by
  induction fuel generalizing data address with
  | zero => rfl
  | succ fuel ih =>
    by_cases hz : address.val=0
    · simp only [packed,typed,hz,ite_true]
    · have hr := WordHashPackedArray.read_pack width data address hw hc
      cases hs : WordHashLookupArray.read data address with
      | none => simp only [packed,typed,hz,ite_false,hr,hs]
      | some node =>
        have hb := read_some width data address node hs
        have hv : (word width (address.val-1)).val=address.val-1 :=
          word_value width _ (by have h:=address.isLt;omega)
        by_cases he : node.key.val=key.val
        · simp only [packed,typed,hz,ite_false,hr,hs,he,ite_true]
          rw [WordHashPackedWrite.word_refinement width data _ none (by rw [hv];exact hb.2) hc,hv]
        · have ht := ih data node.next hc
          simp only [packed,typed,hz,ite_false,hr,hs,he]
          rw [ht]
          split
          · rfl
          · have hi : (word width (address.val-1)).val<(typed fuel data node.next key).2.size := by
              rw [hv,typed_size];exact hb.2
            have hc' : 4*(typed fuel data node.next key).2.size<2^width := by rw [typed_size];exact hc
            rw [WordHashPackedWrite.word_refinement width _ _ _ hi hc',hv]

theorem chain (width fuel : Nat) (data : Records width) (address key : Word width)
    (records : List WordHashBucketLookup.Entry)
    (hc : WordHashLinkedLookup.Chain (WordHashSharedHeap.heap data) address.val records)
    (hf : records.length≤fuel) (hu : (records.map Prod.fst).Nodup)
    (hw : 1<2^width) (hb : 4*data.size<2^width) :
    ∃ changed : Records width,
      packed fuel (WordHashPackedArray.pack width data) address key=
        ((typed fuel data address key).1,WordHashPackedArray.pack width changed) ∧
      changed.size=data.size ∧
      WordHashLinkedLookup.Chain (WordHashSharedHeap.heap changed)
        (typed fuel data address key).1.val (WordHashChainErase.remove key.val records) := by
  refine ⟨(typed fuel data address key).2,refinement width fuel data address key hw hb,
    typed_size width fuel data address key,?_⟩
  have h:=WordHashChainErase.chain (WordHashSharedHeap.heap data) address.val records key.val fuel hc hf hu
  rw [←typed_view width fuel data address key] at h
  exact h

end DynamicLexBFS.WordHashPackedErase
