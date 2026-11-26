module
public import WordHashGlobalBuild

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashGlobalTable
open WordHashLookupPacket WordHashGlobalBuild

def build {width buckets : Nat} (hash : Word width → Fin buckets) :
    List (Entry width) → WordHashGlobalBuild.State width → WordHashGlobalBuild.State width
  | [],state => state
  | entry::rest,state => build hash rest (add hash state entry)

theorem build_model (width buckets : Nat) (hash : Word width → Fin buckets) (capacity : Nat)
    (rest records : List (Entry width)) (state : WordHashGlobalBuild.State width)
    (hm : Model hash capacity records state) (hc : state.count+rest.length≤capacity) (hw : capacity+1<2^width) :
    Model hash capacity (rest.reverse++records) (build hash rest state) := by
  induction rest generalizing records state with
  | nil => simpa only [build,List.reverse_nil,List.nil_append] using hm
  | cons entry rest ih =>
    have hi : state.count<capacity := by simp only [List.length_cons] at hc;omega
    have hn := add_model width buckets hash capacity records state entry hm hi hw
    have hcap : (add hash state entry).count+rest.length≤capacity := by
      change state.count+1+rest.length≤capacity
      simp only [List.length_cons] at hc;omega
    simpa only [build,List.reverse_cons,List.append_assoc,List.singleton_append] using ih (entry::records) (add hash state entry) hn hcap

def create (width buckets : Nat) (hash : Word width → Fin buckets) (records : List (Entry width)) :
    WordHashGlobalBuild.State width :=
  build hash records (seed width records.length buckets)

theorem create_model (width buckets : Nat) (hash : Word width → Fin buckets) (records : List (Entry width))
    (hw : records.length+1<2^width) : Model hash records.length records.reverse (create width buckets hash records) := by
  have h := build_model width buckets hash records.length records [] (seed width records.length buckets)
    (seed_model width records.length buckets hash) (by change 0+records.length≤records.length;omega) hw
  simpa only [List.append_nil,create] using h

structure Table (width : Nat) where
  heads : Array (Word width)
  data : Array (Word width)
  count : Word width

def finish (width : Nat) (state : WordHashGlobalBuild.State width) : Table width :=
  ⟨state.heads,WordHashPackedArray.pack width state.data,word width state.count⟩

def table (width buckets : Nat) (hash : Word width → Fin buckets) (records : List (Entry width)) : Table width :=
  finish width (create width buckets hash records)

theorem sizes (width buckets : Nat) (hash : Word width → Fin buckets) (records : List (Entry width))
    (hw : records.length+1<2^width) :
    (table width buckets hash records).heads.size=buckets ∧
      (table width buckets hash records).data.size=4*records.length ∧
      (table width buckets hash records).count.val=records.length := by
  have hm := create_model width buckets hash records hw
  dsimp only [table,finish]
  rw [WordHashPackedArray.size,hm.data_size,word_value width _ (by rw [hm.count_eq,List.length_reverse];omega)]
  exact ⟨hm.heads_size,rfl,by simpa only [List.length_reverse] using hm.count_eq⟩

theorem visits (width buckets : Nat) (hash : Word width → Fin buckets) (records : List (Entry width))
    (state : WordHashGlobalBuild.State width) :
    (build hash records state).count=state.count+records.length := by
  induction records generalizing state with
  | nil => simp only [build,List.length_nil,Nat.add_zero]
  | cons entry rest ih =>
    rw [build,ih]
    change state.count+1+rest.length=state.count+(rest.length+1)
    omega

end DynamicLexBFS.WordHashGlobalTable
