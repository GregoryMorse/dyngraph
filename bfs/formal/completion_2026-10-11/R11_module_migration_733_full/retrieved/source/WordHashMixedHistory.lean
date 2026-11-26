module
public import WordHashBoundedAPI

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashMixedHistory
open WordHashLookupPacket WordHashBoundedMap WordHashDenseBank

inductive Request where
  | query (key : Nat)
  | put (key value : Nat)
  | fresh (key value : Nat)
  | overwrite (key value : Nat)

inductive Reply where
  | answer (value : Option Nat)
  | done
  | reject (error : WordHashBoundedAPI.Error)
  | duplicate

def nativePut {width buckets : Nat} (hash : Word width → Fin buckets)
    (stored : WordHashGlobalTable.Table width) (key value : Nat) :
    Reply × WordHashGlobalTable.Table width :=
  match WordHashBoundedAPI.putNat stored hash key value with
  | .ok updated => (.done,updated)
  | .error error => (.reject error,stored)

def sourcePut {width : Nat} (capacity : Nat) (records : List (WordHashGlobalBuild.Entry width))
    (key value : Nat) : Reply × List (WordHashGlobalBuild.Entry width) :=
  if key < 2^width ∧ value < 2^width then
    if view records key ≠ none ∨ records.length < capacity then
      (.done,putRecords records (word width key) (word width value))
    else (.reject .full,records)
  else (.reject .outOfRange,records)

def nativeOverwrite {width buckets : Nat} (hash : Word width → Fin buckets)
    (stored : WordHashGlobalTable.Table width) (key value : Nat) :
    Reply × WordHashGlobalTable.Table width :=
  if key < 2^width ∧ value < 2^width then
    (.done,WordHashValueStore.overwrite stored hash (word width key) (word width value))
  else (.reject .outOfRange,stored)

def sourceOverwrite {width : Nat} (records : List (WordHashGlobalBuild.Entry width))
    (key value : Nat) : Reply × List (WordHashGlobalBuild.Entry width) :=
  if key < 2^width ∧ value < 2^width then
    (.done,records.map (WordHashTypedValue.replace (word width key) (word width value)))
  else (.reject .outOfRange,records)

def step {width buckets : Nat} (hash : Word width → Fin buckets)
    (request : Request) (stored : WordHashGlobalTable.Table width) :
    Reply × WordHashGlobalTable.Table width :=
  match request with
  | .query key => (.answer (WordHashBoundedAPI.lookupNat stored hash key),stored)
  | .put key value => nativePut hash stored key value
  | .overwrite key value => nativeOverwrite hash stored key value
  | .fresh key value =>
    match WordHashBoundedAPI.lookupNat stored hash key with
    | some _ => (.duplicate,stored)
    | none => nativePut hash stored key value

def sourceStep {width : Nat} (capacity : Nat) (request : Request)
    (records : List (WordHashGlobalBuild.Entry width)) :
    Reply × List (WordHashGlobalBuild.Entry width) :=
  match request with
  | .query key => (.answer (view records key),records)
  | .put key value => sourcePut capacity records key value
  | .overwrite key value => sourceOverwrite records key value
  | .fresh key value =>
    match view records key with
    | some _ => (.duplicate,records)
    | none => sourcePut capacity records key value

theorem put_correct (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (key value : Nat) :
    (nativePut hash stored key value).1 = (sourcePut capacity records key value).1 ∧
    Rep hash capacity (sourcePut capacity records key value).2 (nativePut hash stored key value).2 := by
  by_cases hf : key < 2^width ∧ value < 2^width
  · by_cases hs : view records key ≠ none ∨ records.length < capacity
    · obtain ⟨updated,he,hm,_⟩ := WordHashBoundedAPI.correct width capacity buckets hash records stored hr key value ⟨hf.1,hf.2,hs⟩
      simpa only [nativePut,he,sourcePut,hf,and_self,hs,ite_true] using (And.intro True.intro hm)
    · have ha : view records key = none := by
        by_cases hnone : view records key = none
        · exact hnone
        · exact False.elim (hs (Or.inl hnone))
      have hc : records.length = capacity := by
        have hl := (WordHashBoundedAPI.layout width capacity buckets hash records stored hr).2.2
        have hn : ¬records.length < capacity := by intro hn;exact hs (Or.inr hn)
        omega
      have he := WordHashBoundedAPI.full width capacity buckets hash records stored hr
        (word width key) (word width value) (by rw [word_value width key hf.1];exact ha) hc
      have hn : WordHashBoundedAPI.putNat stored hash key value = .error .full := by
        simp only [WordHashBoundedAPI.putNat,hf]
        exact he
      simpa only [nativePut,hn,sourcePut,hf,and_self,hs,ite_true,ite_false] using (And.intro True.intro hr)
  · have he := WordHashBoundedAPI.reject width buckets stored hash key value hf
    simpa only [nativePut,he,sourcePut,hf,ite_false] using (And.intro True.intro hr)

theorem overwrite_correct (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (key value : Nat) :
    (nativeOverwrite hash stored key value).1 = (sourceOverwrite records key value).1 ∧
    Rep hash capacity (sourceOverwrite records key value).2 (nativeOverwrite hash stored key value).2 := by
  by_cases hf : key < 2^width ∧ value < 2^width
  · have hm := WordHashDenseBank.overwrite width capacity buckets hash records stored hr (word width key) (word width value)
    simpa only [nativeOverwrite,sourceOverwrite,hf,and_self,ite_true] using (And.intro True.intro hm)
  · simpa only [nativeOverwrite,sourceOverwrite,hf,ite_false] using (And.intro True.intro hr)

theorem step_correct (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (request : Request) :
    (step hash request stored).1 = (sourceStep capacity request records).1 ∧
    Rep hash capacity (sourceStep capacity request records).2 (step hash request stored).2 := by
  cases request with
  | query key =>
    have hq := WordHashBoundedAPI.query width capacity buckets hash records stored hr key
    exact ⟨congrArg Reply.answer hq,hr⟩
  | put key value => exact put_correct width capacity buckets hash records stored hr key value
  | overwrite key value => exact overwrite_correct width capacity buckets hash records stored hr key value
  | fresh key value =>
    have hq := WordHashBoundedAPI.query width capacity buckets hash records stored hr key
    cases ha : view records key with
    | none =>
      simpa only [step,sourceStep,hq,ha] using put_correct width capacity buckets hash records stored hr key value
    | some previous =>
      simp only [step,sourceStep,hq,ha]
      exact ⟨True.intro,hr⟩

def run {width buckets : Nat} (hash : Word width → Fin buckets) :
    List Request → WordHashGlobalTable.Table width → List Reply × WordHashGlobalTable.Table width
  | [],stored => ([],stored)
  | request::rest,stored =>
    let first := step hash request stored
    let remaining := run hash rest first.2
    (first.1::remaining.1,remaining.2)

def sourceRun {width : Nat} (capacity : Nat) :
    List Request → List (WordHashGlobalBuild.Entry width) → List Reply × List (WordHashGlobalBuild.Entry width)
  | [],records => ([],records)
  | request::rest,records =>
    let first := sourceStep capacity request records
    let remaining := sourceRun capacity rest first.2
    (first.1::remaining.1,remaining.2)

theorem history (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (requests : List Request) (records : List (WordHashGlobalBuild.Entry width))
    (stored : WordHashGlobalTable.Table width) (hr : Rep hash capacity records stored) :
    (run hash requests stored).1 = (sourceRun capacity requests records).1 ∧
    Rep hash capacity (sourceRun capacity requests records).2 (run hash requests stored).2 ∧
    ∀ queryKey, WordHashBoundedAPI.lookupNat (run hash requests stored).2 hash queryKey =
      view (sourceRun capacity requests records).2 queryKey := by
  induction requests generalizing records stored with
  | nil =>
    refine ⟨rfl,hr,?_⟩
    intro queryKey
    exact WordHashBoundedAPI.query width capacity buckets hash records stored hr queryKey
  | cons request rest ih =>
    have hf := step_correct width capacity buckets hash records stored hr request
    have ht := ih (sourceStep capacity request records).2 (step hash request stored).2 hf.2
    refine ⟨?_,ht.2⟩
    change (step hash request stored).1 :: (run hash rest (step hash request stored).2).1 =
      (sourceStep capacity request records).1 :: (sourceRun capacity rest (sourceStep capacity request records).2).1
    rw [hf.1,ht.1]

theorem constructed_history (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (requests : List Request) (records : List (WordHashGlobalBuild.Entry width))
    (hw : 18 < 2^width) (hp : 5*(capacity+1)+1 < 2^width) (hl : records.length ≤ capacity)
    (hn : (WordHashArrayKeys.keys records).Nodup) :
    let initial := WordHashReservedTable.table width capacity buckets hash records
    (run hash requests initial).1 = (sourceRun capacity requests records.reverse).1 ∧
    Rep hash capacity (sourceRun capacity requests records.reverse).2 (run hash requests initial).2 ∧
    ∀ queryKey, WordHashBoundedAPI.lookupNat (run hash requests initial).2 hash queryKey =
      view (sourceRun capacity requests records.reverse).2 queryKey :=
  history width capacity buckets hash requests records.reverse _
    (WordHashDenseBank.initial width capacity buckets hash records hw hp hl hn)

theorem constructed_prefixes (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (requests : List Request) (records : List (WordHashGlobalBuild.Entry width))
    (hw : 18 < 2^width) (hp : 5*(capacity+1)+1 < 2^width) (hl : records.length ≤ capacity)
    (hn : (WordHashArrayKeys.keys records).Nodup) :
    ∀ length, let initial := WordHashReservedTable.table width capacity buckets hash records
      (run hash (requests.take length) initial).1 = (sourceRun capacity (requests.take length) records.reverse).1 ∧
      Rep hash capacity (sourceRun capacity (requests.take length) records.reverse).2 (run hash (requests.take length) initial).2 ∧
      ∀ queryKey, WordHashBoundedAPI.lookupNat (run hash (requests.take length) initial).2 hash queryKey =
        view (sourceRun capacity (requests.take length) records.reverse).2 queryKey := by
  intro length
  exact constructed_history width capacity buckets hash (requests.take length) records hw hp hl hn

theorem overwrite_miss (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (key value : Nat)
    (hf : key < 2^width ∧ value < 2^width) (ha : view records key = none) :
    step hash (.overwrite key value) stored = (.done,stored) := by
  have hq := (WordHashDenseBank.query width capacity buckets hash records stored hr (word width key)).1
  rw [word_value width key hf.1] at hq
  have hm := WordHashValueStore.miss width buckets stored hash (word width key) (word width value) (hq.trans ha)
  simp only [step,nativeOverwrite,hf,and_self,ite_true,hm]

end DynamicLexBFS.WordHashMixedHistory
