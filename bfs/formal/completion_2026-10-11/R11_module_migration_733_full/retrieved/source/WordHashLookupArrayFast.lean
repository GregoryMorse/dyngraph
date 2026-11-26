module
public import WordHashLookupArray

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLookupArrayFast
open WordHashBucketLookup WordHashLookupPacket

def entries (width : Nat) : Nat → List Entry → List (Option (WordHashLookupPacketExec.Record width))
  | _,[] => []
  | base,(key,value)::rest =>
      some ⟨word width key,word width value,word width (if rest.isEmpty then 0 else base+1)⟩::entries width (base+1) rest

def create (width : Nat) (records : List Entry) : Array (Option (WordHashLookupPacketExec.Record width)) :=
  (entries width 1 records).toArray

theorem length (width base : Nat) (records : List Entry) : (entries width base records).length=records.length := by
  induction records generalizing base with
  | nil => rfl
  | cons pair rest ih => rcases pair with ⟨key,value⟩;simp only [entries,List.length_cons,ih]

theorem read_index (width base : Nat) (records : List Entry) (index : Nat) :
    ((entries width base records)[index]?).getD none=
      ((WordHashLinkedBuild.build records base).2 (base+index)).map (WordHashLookupArray.record width) := by
  induction records generalizing base index with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨key,value⟩
    cases index with
    | zero =>
      cases rest <;> simp only [entries,List.getElem?_cons_zero,Option.getD_some,WordHashLinkedBuild.build,
        WordHashLinkedBuild.write,Nat.add_zero,ite_true] <;> rfl
    | succ index =>
      have he : base+(index+1)≠base := by omega
      have ha : base+(index+1)=base+1+index := by omega
      simp only [entries,List.getElem?_cons_succ,WordHashLinkedBuild.build,WordHashLinkedBuild.write,he,ite_false]
      rw [ha]
      exact ih (base+1) index

theorem size (width : Nat) (records : List Entry) : (create width records).size=records.length := by
  simp only [create,List.size_toArray,length]

theorem equivalent (width : Nat) (records : List Entry) : create width records=WordHashLookupArray.create width records := by
  apply Array.ext
  · rw [size,WordHashLookupArray.size]
  · intro index hfast hslow
    have hb : index<(entries width 1 records).length := by
      simpa only [create,List.size_toArray] using hfast
    have h := read_index width 1 records index
    rw [List.getElem?_eq_getElem hb,Option.getD_some] at h
    simpa only [create,List.getElem_toArray,WordHashLookupArray.create,Array.getElem_ofFn,Nat.add_comm 1 index] using h

end DynamicLexBFS.WordHashLookupArrayFast
