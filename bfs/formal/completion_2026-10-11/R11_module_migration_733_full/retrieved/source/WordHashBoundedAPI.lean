module
public import WordHashBoundedMap

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashBoundedAPI
open WordHashLookupPacket WordHashBoundedMap WordHashDenseBank

inductive Error where
  | outOfRange
  | full

def lookupNat {width buckets : Nat} (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key : Nat) : Option Nat :=
  if key < 2^width then
    (decode (WordHashReservedLookup.lookup stored hash (word width key))).answer
  else none

def putWord {width buckets : Nat} (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key value : Word width) :
    Except Error (WordHashGlobalTable.Table width) :=
  match (decode (WordHashReservedLookup.lookup stored hash key)).answer with
  | some _ => .ok (WordHashValueStore.overwrite stored hash key value)
  | none =>
    if stored.count.val < stored.data.size/4 then .ok (WordHashFlatBuild.add hash stored (key,value))
    else .error .full

def putNat {width buckets : Nat} (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key value : Nat) :
    Except Error (WordHashGlobalTable.Table width) :=
  if key < 2^width ∧ value < 2^width then putWord stored hash (word width key) (word width value)
  else .error .outOfRange

def Admitted {width : Nat} (capacity : Nat)
    (records : List (WordHashGlobalBuild.Entry width)) (key value : Nat) : Prop :=
  key < 2^width ∧ value < 2^width ∧ (view records key ≠ none ∨ records.length < capacity)

theorem layout (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) :
    stored.count.val = records.length ∧ stored.data.size/4 = capacity ∧ records.length ≤ capacity := by
  rcases hr with ⟨_,hp,_,state,he,hm,_⟩
  rw [he]
  have hc := hm.count_le
  have hw : state.count < 2^width := by omega
  have hcount : (WordHashGlobalTable.finish width state).count.val = state.count := word_value width _ hw
  refine ⟨hcount.trans hm.count_eq,?_,?_⟩
  · change (WordHashPackedArray.pack width state.data).size/4 = capacity
    rw [WordHashPackedArray.size,hm.data_size,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  · rw [←hm.count_eq];exact hc

theorem query (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (key : Nat) : lookupNat stored hash key = view records key := by
  by_cases hk : key < 2^width
  · simp only [lookupNat,hk,ite_true]
    have h := (WordHashDenseBank.query width capacity buckets hash records stored hr (word width key)).1
    rw [word_value width key hk] at h
    exact h
  · simp only [lookupNat,hk,ite_false]
    exact (outside width records key (by omega)).symm

theorem word_preserves (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (key value : Word width)
    (hs : view records key.val ≠ none ∨ records.length < capacity) :
    ∃ updated, putWord stored hash key value = .ok updated ∧
      Rep hash capacity (putRecords records key value) updated := by
  have hanswer := (WordHashDenseBank.query width capacity buckets hash records stored hr key).1
  cases ha : view records key.val with
  | none =>
    have hactual : (decode (WordHashReservedLookup.lookup stored hash key)).answer = none := hanswer.trans ha
    have hl : records.length < capacity := by
      rcases hs with hh | hh
      · exact False.elim (hh ha)
      · exact hh
    have hlayout := layout width capacity buckets hash records stored hr
    have hfree : stored.count.val < stored.data.size/4 := by rw [hlayout.1,hlayout.2.1];exact hl
    have hf : key.val ∉ WordHashArrayKeys.keys records :=
      WordHashTypedValue.lookup_none (WordHashLogicalRecords.logical records) key.val ha
    refine ⟨WordHashFlatBuild.add hash stored (key,value),?_,?_⟩
    · simp only [putWord,hactual,hfree,ite_true]
    · simp only [putRecords,ha]
      exact WordHashDenseBank.fresh width capacity buckets hash records stored hr (key,value) hf hl
  | some previous =>
    have hactual : (decode (WordHashReservedLookup.lookup stored hash key)).answer = some previous := hanswer.trans ha
    refine ⟨WordHashValueStore.overwrite stored hash key value,?_,?_⟩
    · simp only [putWord,hactual]
    · simp only [putRecords,ha]
      exact WordHashDenseBank.overwrite width capacity buckets hash records stored hr key value

theorem correct (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (key value : Nat) (hs : Admitted capacity records key value) :
    ∃ updated, putNat stored hash key value = .ok updated ∧
      Rep hash capacity (putRecords records (word width key) (word width value)) updated ∧
      lookupNat updated hash = CertificateCellMap.put (view records) key (some value) := by
  rcases hs with ⟨hk,hv,hs⟩
  have hkw := word_value width key hk
  have hvw := word_value width value hv
  obtain ⟨updated,he,hm⟩ := word_preserves width capacity buckets hash records stored hr
    (word width key) (word width value) (by rw [hkw];exact hs)
  refine ⟨updated,?_,hm,?_⟩
  · simp only [putNat,hk,hv,and_self,ite_true];exact he
  · funext other
    rw [query width capacity buckets hash _ updated hm other,put_effect,hkw,hvw]

theorem reject (width buckets : Nat) (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key value : Nat)
    (hs : ¬(key < 2^width ∧ value < 2^width)) : putNat stored hash key value = .error .outOfRange := by
  simp only [putNat,hs,ite_false]

theorem full (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (key value : Word width)
    (ha : view records key.val = none) (hc : records.length = capacity) :
    putWord stored hash key value = .error .full := by
  have hactual := (WordHashDenseBank.query width capacity buckets hash records stored hr key).1.trans ha
  have hl := layout width capacity buckets hash records stored hr
  have hfull : ¬stored.count.val < stored.data.size/4 := by rw [hl.1,hl.2.1,hc];omega
  simp only [putWord,hactual,hfull,ite_false]

theorem initial (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hw : 18 < 2^width)
    (hp : 5*(capacity+1)+1 < 2^width) (hl : records.length ≤ capacity)
    (hn : (WordHashArrayKeys.keys records).Nodup) (key : Nat) :
    lookupNat (WordHashReservedTable.table width capacity buckets hash records) hash key = view records key := by
  rw [query width capacity buckets hash records.reverse _ (WordHashDenseBank.initial width capacity buckets hash records hw hp hl hn)]
  change WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records.reverse) key = _
  rw [WordHashLogicalRecords.logical_reverse,WordHashLogicalRecords.lookup_reverse _ key hn]
  rfl

end DynamicLexBFS.WordHashBoundedAPI
