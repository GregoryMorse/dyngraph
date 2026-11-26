module
public import WordHashPackedCompact
public import WordHashMixedHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashEraseAPI
open WordHashLookupPacket WordHashGlobalBuild WordHashBoundedMap WordHashMixedHistory

def eraseNat {width buckets : Nat} (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key : Nat) : Reply × WordHashGlobalTable.Table width :=
  if key<2^width then (.done,WordHashPackedCompact.erase stored hash (word width key))
  else (.reject .outOfRange,stored)

theorem reject (width buckets : Nat) (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key : Nat) (hk : ¬key<2^width) :
    eraseNat stored hash key=(.reject .outOfRange,stored) := by simp only [eraseNat,hk,ite_false]

theorem admitted (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : WordHashDenseBank.Rep hash capacity records stored) (key : Nat) (hk : key<2^width) :
    ∃ changed,WordHashDenseBank.Rep hash capacity changed (eraseNat stored hash key).2 ∧
      (eraseNat stored hash key).1=.done ∧
      WordHashBoundedAPI.lookupNat (eraseNat stored hash key).2 hash=
        CertificateCellMap.put (view records) key none := by
  obtain ⟨changed,hrep,hmap⟩:=WordHashPackedCompact.erase_rep width capacity buckets hash records stored hr (word width key)
  simp only [eraseNat,hk,ite_true]
  refine ⟨changed,hrep,True.intro,?_⟩
  funext query
  rw [WordHashBoundedAPI.query width capacity buckets hash changed _ hrep query]
  change WordHashBucketLookup.lookup (WordHashLogicalRecords.logical changed) query=
    if query=key then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query
  have result:=hmap query
  rw [word_value width key hk] at result
  exact result

theorem total (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : WordHashDenseBank.Rep hash capacity records stored) (key : Nat) :
    ∃ changed,WordHashDenseBank.Rep hash capacity changed (eraseNat stored hash key).2 ∧
      (eraseNat stored hash key).1=(if key<2^width then .done else .reject .outOfRange) ∧
      WordHashBoundedAPI.lookupNat (eraseNat stored hash key).2 hash=
        if key<2^width then CertificateCellMap.put (view records) key none else view records := by
  by_cases hk : key<2^width
  · obtain ⟨changed,hrep,hreply,hmap⟩:=admitted width capacity buckets hash records stored hr key hk
    simp only [hk,ite_true];exact ⟨changed,hrep,hreply,hmap⟩
  · simp only [eraseNat,hk,ite_false]
    refine ⟨records,hr,True.intro,?_⟩
    funext query
    exact WordHashBoundedAPI.query width capacity buckets hash records stored hr query

theorem miss (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : WordHashDenseBank.Rep hash capacity records stored) (key : Nat) (hk : key<2^width)
    (hm : view records key=none) : eraseNat stored hash key=(.done,stored) := by
  have query:= (WordHashDenseBank.query width capacity buckets hash records stored hr (word width key)).1
  rw [word_value width key hk] at query
  have answer : (decode (WordHashReservedLookup.lookup stored hash (word width key))).answer=none := query.trans hm
  have hz : (WordHashReservedLookup.lookup stored hash (word width key)).answerTag.val=0 := by
    by_cases hz : (WordHashReservedLookup.lookup stored hash (word width key)).answerTag.val=0
    · exact hz
    · simp only [decode,hz,ite_false] at answer;cases answer
  simp only [eraseNat,hk,ite_true,WordHashPackedCompact.erase,hz,ite_true]

end DynamicLexBFS.WordHashEraseAPI
