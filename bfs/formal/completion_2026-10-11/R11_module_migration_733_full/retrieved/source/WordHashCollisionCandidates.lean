module
public import WordHashWordSlotTrace

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashCollisionCandidates
open WordHashLookupPacket WordHashGlobalBuild

def collisions (hash : Nat → Nat) (query : Nat) : List Nat → Nat
  | [] => 0
  | key::rest => (if key≠query ∧ hash key=hash query then 1 else 0)+collisions hash query rest

theorem collisions_perm (hash : Nat → Nat) (query : Nat) (left right : List Nat) (hp : left.Perm right) :
    collisions hash query left=collisions hash query right := by
  induction hp with
  | nil => rfl
  | cons key _ ih => simp only [collisions,ih]
  | swap first second rest => simp only [collisions];omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem collisions_filter_le (hash : Nat → Nat) (query : Nat) (names : List Nat) (keep : Nat → Bool) :
    collisions hash query (names.filter keep)≤collisions hash query names := by
  induction names with
  | nil => exact Nat.le_refl _
  | cons key rest ih =>
    cases hk : keep key <;> simp only [List.filter_cons,hk,Bool.false_eq_true,ite_false,ite_true,collisions] <;> omega

theorem records_collisions (hash : Nat → Nat) (query : Nat) (records : List WordHashBucketLookup.Entry) :
    WordHashBucketLookup.collisions hash query records=collisions hash query (records.map Prod.fst) := by
  induction records with
  | nil => rfl
  | cons pair rest ih => simp only [WordHashBucketLookup.collisions,collisions,List.map,ih]

theorem erase_keys {width : Nat} (key : Word width) (records : List (Entry width)) :
    WordHashArrayKeys.keys (WordHashEraseState.eraseRecords key records)=
      (WordHashArrayKeys.keys records).filter (fun name=>decide (name≠key.val)) := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    by_cases he : entry.1.val≠key.val <;>
      simp [WordHashEraseState.eraseRecords,WordHashArrayKeys.keys,WordHashLogicalRecords.logical,he] at ih ⊢
    all_goals exact ih

theorem erased_collisions_le {width : Nat} (hash : Nat → Nat) (query : Nat) (key : Word width) (records : List (Entry width)) :
    collisions hash query (WordHashArrayKeys.keys (WordHashEraseState.eraseRecords key records))≤
      collisions hash query (WordHashArrayKeys.keys records) := by
  rw [erase_keys]
  exact collisions_filter_le _ _ _ _

theorem keys_mem_coupled {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : State width)
    (hl : Model leftHash capacity leftNames left) (hr : Model rightHash capacity rightNames right)
    (hlk : WordHashArrayKeys.Model left (WordHashArrayKeys.keys leftNames))
    (hrk : WordHashArrayKeys.Model right (WordHashArrayKeys.keys rightNames))
    (hc : WordHashSlotPayload.Coupled left right) (name : Nat) :
    name∈WordHashArrayKeys.keys leftNames ↔ name∈WordHashArrayKeys.keys rightNames := by
  constructor
  · intro hm
    obtain ⟨row,node,hs,hkey,_⟩:=WordHashDenseOccupancy.key_stored width capacity leftBuckets leftHash leftNames left hl name hm
    obtain ⟨other,ho,hpayload⟩:=WordHashSlotCoupling.transfer_record left right hc row node hs
    have he:=congrArg (fun pair : Entry width=>pair.1.val) hpayload
    change node.key.val=other.key.val at he
    have hk : other.key.val=name:=he.symm.trans hkey
    exact hk ▸ hrk.present row other ho
  · intro hm
    obtain ⟨row,node,hs,hkey,_⟩:=WordHashDenseOccupancy.key_stored width capacity rightBuckets rightHash rightNames right hr name hm
    have hc' : WordHashSlotPayload.Coupled right left:=⟨hc.1.symm,hc.2.1.symm,fun row=>(hc.2.2 row).symm⟩
    obtain ⟨other,ho,hpayload⟩:=WordHashSlotCoupling.transfer_record right left hc' row node hs
    have he:=congrArg (fun pair : Entry width=>pair.1.val) hpayload
    change node.key.val=other.key.val at he
    have hk : other.key.val=name:=he.symm.trans hkey
    exact hk ▸ hlk.present row other ho

theorem keys_perm {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : State width)
    (hl : Model leftHash capacity leftNames left) (hr : Model rightHash capacity rightNames right)
    (hlk : WordHashArrayKeys.Model left (WordHashArrayKeys.keys leftNames))
    (hrk : WordHashArrayKeys.Model right (WordHashArrayKeys.keys rightNames))
    (hln : (WordHashArrayKeys.keys leftNames).Nodup) (hrn : (WordHashArrayKeys.keys rightNames).Nodup)
    (hc : WordHashSlotPayload.Coupled left right) :
    (WordHashArrayKeys.keys leftNames).Perm (WordHashArrayKeys.keys rightNames) := by
  apply (List.perm_ext_iff_of_nodup hln hrn).mpr
  exact keys_mem_coupled capacity leftHash rightHash leftNames rightNames left right hl hr hlk hrk hc

theorem lazy_keys_perm {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : WordHashLazyBank.State width)
    (hl : WordHashLazyAPI.Rep leftHash capacity leftNames left) (hr : WordHashLazyAPI.Rep rightHash capacity rightNames right)
    (hc : WordHashSlotPayload.Coupled (WordHashLazyBank.project leftBuckets left) (WordHashLazyBank.project rightBuckets right)) :
    (WordHashArrayKeys.keys leftNames).Perm (WordHashArrayKeys.keys rightNames) :=
  keys_perm capacity leftHash rightHash leftNames rightNames _ _ hl.model hr.model hl.keys hr.keys hl.nodup hr.nodup hc

theorem coupled_candidate_collisions {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : WordHashLazyBank.State width)
    (hl : WordHashLazyAPI.Rep leftHash capacity leftNames left) (hr : WordHashLazyAPI.Rep rightHash capacity rightNames right)
    (hc : WordHashSlotPayload.Coupled (WordHashLazyBank.project leftBuckets left) (WordHashLazyBank.project rightBuckets right))
    (evaluateHash : Nat → Nat) (query : Nat) :
    collisions evaluateHash query (WordHashArrayKeys.keys leftNames)=
      collisions evaluateHash query (WordHashArrayKeys.keys rightNames) :=
  collisions_perm evaluateHash query _ _ (lazy_keys_perm capacity leftHash rightHash leftNames rightNames left right hl hr hc)

end DynamicLexBFS.WordHashCollisionCandidates
