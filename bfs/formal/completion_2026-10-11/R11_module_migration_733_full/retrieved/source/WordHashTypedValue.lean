module
public import WordHashValueResult

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashTypedValue
open WordHashLookupPacket

def replace {width : Nat} (key value : Word width) (entry : WordHashGlobalBuild.Entry width) :
    WordHashGlobalBuild.Entry width :=
  if entry.1=key then (entry.1,value) else entry

theorem key_replace (width : Nat) (key value : Word width) (entry : WordHashGlobalBuild.Entry width) :
    (replace key value entry).1=entry.1 := by
  by_cases he : entry.1=key <;> simp only [replace,he,ite_true,ite_false]

theorem logical_entry (width : Nat) (key value : Word width) (entry : WordHashGlobalBuild.Entry width) :
    ((replace key value entry).1.val,(replace key value entry).2.val)=
      WordHashChainValue.replace key.val value.val (entry.1.val,entry.2.val) := by
  by_cases he : entry.1=key
  · simp only [replace,WordHashChainValue.replace,he,ite_true]
  · have hv : entry.1.val≠key.val := by intro h;exact he (Fin.ext h)
    simp only [replace,WordHashChainValue.replace,he,hv,ite_false]

theorem logical (width : Nat) (key value : Word width) (records : List (WordHashGlobalBuild.Entry width)) :
    WordHashLogicalRecords.logical (records.map (replace key value))=
      (WordHashLogicalRecords.logical records).map (WordHashChainValue.replace key.val value.val) := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    change ((replace key value entry).1.val,(replace key value entry).2.val)::
      WordHashLogicalRecords.logical (rest.map (replace key value))=
      WordHashChainValue.replace key.val value.val (entry.1.val,entry.2.val)::
        (WordHashLogicalRecords.logical rest).map (WordHashChainValue.replace key.val value.val)
    rw [logical_entry,ih]

theorem bucket (width buckets : Nat) (hash : Word width → Fin buckets) (key value : Word width)
    (records : List (WordHashGlobalBuild.Entry width)) (index : Fin buckets) :
    WordHashGlobalBuild.bucket hash (records.map (replace key value)) index=
      (WordHashGlobalBuild.bucket hash records index).map (WordHashChainValue.replace key.val value.val) := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    rw [List.map_cons,WordHashGlobalBuild.bucket_cons,WordHashGlobalBuild.bucket_cons,key_replace,ih]
    by_cases he : hash entry.1=index
    · have ht := logical_entry width key value entry
      rw [key_replace] at ht
      simp only [he,ite_true,List.map_cons]
      rw [ht]
    · simp only [he,ite_false]

theorem keys (width : Nat) (key value : Word width) (records : List (WordHashGlobalBuild.Entry width)) :
    WordHashArrayKeys.keys (records.map (replace key value))=WordHashArrayKeys.keys records := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    change (replace key value entry).1.val::WordHashArrayKeys.keys (rest.map (replace key value))=
      entry.1.val::WordHashArrayKeys.keys rest
    rw [key_replace,ih]

theorem lookup_none (records : List WordHashBucketLookup.Entry) (query : Nat)
    (ha : WordHashBucketLookup.lookup records query=none) : query∉records.map Prod.fst := by
  induction records with
  | nil => exact List.not_mem_nil
  | cons entry rest ih =>
    rcases entry with ⟨key,value⟩
    by_cases he : key=query
    · simp only [WordHashBucketLookup.lookup,he,ite_true] at ha;cases ha
    · simp only [WordHashBucketLookup.lookup,he,ite_false] at ha
      intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact he hm.symm
      · exact ih ha hm

theorem miss (width : Nat) (key value : Word width) (records : List (WordHashGlobalBuild.Entry width))
    (ha : key.val∉WordHashArrayKeys.keys records) :
    records.map (replace key value)=records := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    have he : entry.1≠key := by
      intro he
      apply ha
      change key.val∈entry.1.val::WordHashArrayKeys.keys rest
      rw [he]
      exact List.mem_cons_self
    have ht : key.val∉WordHashArrayKeys.keys rest := by
      intro hm;exact ha (List.mem_cons_of_mem _ hm)
    rw [List.map_cons]
    simp only [replace,he,ite_false,ih ht]

end DynamicLexBFS.WordHashTypedValue
