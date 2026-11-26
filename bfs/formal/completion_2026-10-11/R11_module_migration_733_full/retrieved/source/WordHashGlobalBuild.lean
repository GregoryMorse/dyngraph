module
public import WordHashSharedHeap

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashGlobalBuild
open WordHashLookupPacket WordHashLinkedLookup

abbrev Entry (width : Nat) := Word width × Word width

structure State (width : Nat) where
  heads : Array (Word width)
  data : Array (Option (WordHashLookupPacketExec.Record width))
  count : Nat

def head {width buckets : Nat} (state : State width) (bucket : Fin buckets) : Word width :=
  (state.heads[bucket.val]?).getD (word width 0)

def bucket {width buckets : Nat} (hash : Word width → Fin buckets) (records : List (Entry width)) (index : Fin buckets) :
    List WordHashBucketLookup.Entry :=
  (records.filter fun pair => decide (hash pair.1=index)).map fun pair => (pair.1.val,pair.2.val)

def seed (width capacity buckets : Nat) : State width :=
  ⟨Array.replicate buckets (word width 0),Array.replicate capacity none,0⟩

def add {width buckets : Nat} (hash : Word width → Fin buckets) (state : State width) (entry : Entry width) : State width :=
  let index := hash entry.1
  let stored : WordHashLookupPacketExec.Record width := ⟨entry.1,entry.2,head state index⟩
  ⟨state.heads.setIfInBounds index.val (word width (state.count+1)),
    state.data.setIfInBounds state.count (some stored),state.count+1⟩

structure Model {width buckets : Nat} (hash : Word width → Fin buckets) (capacity : Nat)
    (records : List (Entry width)) (state : State width) : Prop where
  heads_size : state.heads.size=buckets
  data_size : state.data.size=capacity
  count_eq : state.count=records.length
  count_le : state.count≤capacity
  heads_bound : ∀ index : Fin buckets,(head state index).val≤state.count
  unused : ∀ index,state.count≤index → (state.data[index]?).getD none=none
  chains : ∀ index : Fin buckets,Chain (WordHashSharedHeap.heap state.data) (head state index).val (bucket hash records index)

theorem bucket_cons (width buckets : Nat) (hash : Word width → Fin buckets) (entry : Entry width)
    (records : List (Entry width)) (index : Fin buckets) :
    bucket hash (entry::records) index=
      if hash entry.1=index then (entry.1.val,entry.2.val)::bucket hash records index else bucket hash records index := by
  by_cases he : hash entry.1=index <;> simp [bucket,he]

theorem bucket_length (width buckets : Nat) (hash : Word width → Fin buckets) (records : List (Entry width)) (index : Fin buckets) :
    (bucket hash records index).length≤records.length := by
  simp only [bucket,List.length_map]
  exact List.length_filter_le _ _

theorem seed_model (width capacity buckets : Nat) (hash : Word width → Fin buckets) :
    Model hash capacity [] (seed width capacity buckets) := by
  refine ⟨by simp [seed],by simp [seed],rfl,Nat.zero_le _,?_,?_,?_⟩
  · intro index
    simp only [head,seed,Array.getElem?_replicate,index.isLt,ite_true,Option.getD_some,word_value width 0 (Nat.two_pow_pos width)]
    exact Nat.le_refl _
  · intro index _
    simp only [seed,Array.getElem?_replicate]
    split <;> rfl
  · intro index
    have hh : (head (seed width capacity buckets) index).val=0 := by
      simp only [head,seed,Array.getElem?_replicate,index.isLt,ite_true,Option.getD_some,word_value width 0 (Nat.two_pow_pos width)]
    rw [hh]
    exact Chain.nil

theorem add_head (width buckets : Nat) (hash : Word width → Fin buckets) (state : State width) (entry : Entry width)
    (hs : state.heads.size=buckets) (index : Fin buckets) :
    head (add hash state entry) index=
      if hash entry.1=index then word width (state.count+1) else head state index := by
  have hi : (hash entry.1).val<state.heads.size := by rw [hs];exact (hash entry.1).isLt
  by_cases he : hash entry.1=index
  · subst index
    simp only [head,add,Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some,ite_true]
  · have hn : (hash entry.1).val≠index.val := by intro hv;exact he (Fin.ext hv)
    simp only [head,add,Array.getElem?_setIfInBounds_ne hn,he,ite_false]

theorem add_model (width buckets : Nat) (hash : Word width → Fin buckets) (capacity : Nat)
    (records : List (Entry width)) (state : State width) (entry : Entry width)
    (hm : Model hash capacity records state) (hi : state.count<capacity) (hw : capacity+1<2^width) :
    Model hash capacity (entry::records) (add hash state entry) := by
  have hid : state.count<state.data.size := by rw [hm.data_size];exact hi
  have ha : state.count+1<2^width := by omega
  have hp : state.count+1≠0 := by omega
  let stored : WordHashLookupPacketExec.Record width := ⟨entry.1,entry.2,head state (hash entry.1)⟩
  have he : WordHashSharedHeap.heap (add hash state entry).data=
      WordHashLinkedBuild.write (WordHashSharedHeap.heap state.data) (state.count+1) (WordHashSharedHeap.node stored) :=
    WordHashSharedHeap.write width state.data state.count stored hid
  have hf : WordHashSharedHeap.heap state.data (state.count+1)=none := by
    simp only [WordHashSharedHeap.heap,hp,ite_false,Nat.add_sub_cancel,hm.unused state.count (Nat.le_refl _),Option.map_none]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [add,Array.size_setIfInBounds,hm.heads_size]
  · simp only [add,Array.size_setIfInBounds,hm.data_size]
  · simp only [add,List.length_cons,hm.count_eq]
  · change state.count+1≤capacity;omega
  · intro index
    rw [add_head width buckets hash state entry hm.heads_size index]
    split
    · rw [word_value width _ ha];change state.count+1≤state.count+1;omega
    · have h := hm.heads_bound index;change (head state index).val≤state.count+1;omega
  · intro index hindex
    change state.count+1≤index at hindex
    have hn : state.count≠index := by omega
    simp only [add,Array.getElem?_setIfInBounds_ne hn,hm.unused index (by omega)]
  · intro index
    have ht := WordHashLinkedBuild.chain_write_fresh _ _ _ (hm.chains index) (state.count+1)
      (WordHashSharedHeap.node stored) hf
    rw [←he] at ht
    rw [add_head width buckets hash state entry hm.heads_size index,bucket_cons width buckets hash entry records index]
    by_cases hb : hash entry.1=index
    · simp only [hb,ite_true,word_value width _ ha]
      have hh : WordHashSharedHeap.heap (add hash state entry).data (state.count+1)=some (WordHashSharedHeap.node stored) := by
        rw [he];simp only [WordHashLinkedBuild.write,ite_true]
      have htail : Chain (WordHashSharedHeap.heap (add hash state entry).data) (WordHashSharedHeap.node stored).next
          (bucket hash records index) := by
        simpa only [stored,WordHashSharedHeap.node,hb] using ht
      exact Chain.cons (state.count+1) (WordHashSharedHeap.node stored) _ hp hh htail
    · simp only [hb,ite_false]
      exact ht

end DynamicLexBFS.WordHashGlobalBuild
