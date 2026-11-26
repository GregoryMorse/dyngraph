module
public import WordHashGlobalTable

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLogicalRecords
open WordHashLookupPacket

def logical {width : Nat} (records : List (WordHashGlobalBuild.Entry width)) : List WordHashBucketLookup.Entry :=
  records.map fun pair => (pair.1.val,pair.2.val)

def hashView {width buckets : Nat} (hash : Word width → Fin buckets) : Nat → Nat :=
  fun key => (hash (word width key)).val

theorem bucket_query (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (query : Word width) :
    WordHashGlobalBuild.bucket hash records (hash query)=
      WordHashBucketLookup.bucket (hashView hash) (logical records) query.val := by
  induction records with
  | nil => rfl
  | cons pair rest ih =>
    simp only [WordHashGlobalBuild.bucket,WordHashBucketLookup.bucket,logical,hashView,
      WordHashLookupPacketExec.cursor_word] at ih
    by_cases he : hash pair.1=hash query
    · simp [WordHashGlobalBuild.bucket,WordHashBucketLookup.bucket,logical,hashView,
        WordHashLookupPacketExec.cursor_word,he,ih]
    · have hn : (hash pair.1).val≠(hash query).val := by intro hv;exact he (Fin.ext hv)
      simp [WordHashGlobalBuild.bucket,WordHashBucketLookup.bucket,logical,hashView,
        WordHashLookupPacketExec.cursor_word,he,hn,ih]

theorem lookup_member (records : List WordHashBucketLookup.Entry) (query value : Nat)
    (hn : (records.map Prod.fst).Nodup) :
    WordHashBucketLookup.lookup records query=some value ↔ (query,value)∈records := by
  induction records with
  | nil => simp only [WordHashBucketLookup.lookup,List.not_mem_nil,reduceCtorEq]
  | cons pair rest ih =>
    rcases pair with ⟨key,stored⟩
    have hp := List.nodup_cons.mp hn
    by_cases he : key=query
    · subst key
      constructor
      · intro hl
        simp only [WordHashBucketLookup.lookup,ite_true] at hl
        have hv := Option.some.inj hl
        subst value
        exact List.mem_cons_self
      · intro hm
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm;simp only [WordHashBucketLookup.lookup,ite_true]
        · have hk : query∈rest.map Prod.fst := List.mem_map.mpr ⟨(query,value),hm,rfl⟩
          exact False.elim (hp.1 hk)
    · simp only [WordHashBucketLookup.lookup,he,ite_false]
      rw [ih hp.2]
      constructor
      · intro hm;exact List.mem_cons_of_mem _ hm
      · intro hm
        rcases List.mem_cons.mp hm with hm | hm
        · have hk : query=key := congrArg Prod.fst hm
          exact False.elim (he hk.symm)
        · exact hm

theorem lookup_reverse (records : List WordHashBucketLookup.Entry) (query : Nat)
    (hn : (records.map Prod.fst).Nodup) :
    WordHashBucketLookup.lookup records.reverse query=WordHashBucketLookup.lookup records query := by
  have hr : (records.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse]
    exact hn.perm (List.reverse_perm _).symm
  cases hs : WordHashBucketLookup.lookup records query with
  | none =>
    cases ht : WordHashBucketLookup.lookup records.reverse query with
    | none => rfl
    | some value =>
      have hm := (lookup_member records.reverse query value hr).mp ht
      have hp : (query,value)∈records := by simpa only [List.mem_reverse] using hm
      have h := (lookup_member records query value hn).mpr hp
      rw [hs] at h;cases h
  | some value =>
    have hm := (lookup_member records query value hn).mp hs
    have hp : (query,value)∈records.reverse := by simpa only [List.mem_reverse] using hm
    exact (lookup_member records.reverse query value hr).mpr hp

theorem logical_reverse (width : Nat) (records : List (WordHashGlobalBuild.Entry width)) :
    logical records.reverse=(logical records).reverse := by exact List.map_reverse

end DynamicLexBFS.WordHashLogicalRecords
