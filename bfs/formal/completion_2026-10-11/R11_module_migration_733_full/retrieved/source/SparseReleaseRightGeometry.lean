module
public import SparseClearReservations
public import SparseListInsert
public import SparseGeometryFacts

@[expose] public section


set_option autoImplicit false

/-! A release adjacent only on its right lowers that interval's start
by one. The old indexed record is removed and the new start is installed. -/
namespace DynamicLexBFS.SparseReleaseRightGeometry
open SparseGeometry SparseIntervalPool

theorem release (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (pre post before after : List Nat) (handle high : Nat)
    (hm : Model capacity reserved upper (pre++handle::post) (before++(handle+1)::after))
    (hu : upper (handle+1)=some high)
    (hleft : ∀ start∈before++(handle+1)::after, ∀ last, upper start=some last → last+1≠handle) :
    Model capacity (set reserved handle false)
      (set (set upper (handle+1) none) handle (some high)) (pre++post) (before++handle::after) := by
  have hk : handle+1∈before++(handle+1)::after := by simp
  have hlive := (hm.liveFields handle).mpr (by simp)
  have hb := hm.liveBounds handle (by simp)
  obtain ⟨oldHigh,hold,_,hspan,hcapacity⟩ := hm.rangeBounds (handle+1) hk
  have hhigh : oldHigh=high := Option.some.inj (hold.symm.trans hu)
  rw [hhigh] at hspan hcapacity
  have hfresh : handle∉before++(handle+1)::after := by
    intro hs
    obtain ⟨last,hupper,_,hl,_⟩ := hm.rangeBounds handle hs
    have hf := SparseGeometryFacts.covered_free capacity reserved upper _ _ hm
      handle last handle hs hupper (Nat.le_refl _) hl
    rw [hlive] at hf
    cases hf
  have hfreshRest : handle∉before++after := by
    intro hs
    exact hfresh ((SparseListRemove.member before after (handle+1) handle hm.startsNodup).mp hs).1
  have hres := SparseClearReservations.clear capacity reserved upper pre post _ handle hm
  have holdMissing := SparseListRemove.missing before after (handle+1) hm.startsNodup
  have hsurvive : ∀ query∈before++after,
      query∈before++(handle+1)::after ∧ query≠handle+1 ∧ query≠handle := by
    intro query hq
    have hx := (SparseListRemove.member before after (handle+1) query hm.startsNodup).mp hq
    exact ⟨hx.1,hx.2,fun he => hfreshRest (he ▸ hq)⟩
  have hread : ∀ query∈before++after,
      set (set upper (handle+1) none) handle (some high) query=upper query := by
    intro query hq
    have hx := hsurvive query hq
    rw [set_other _ _ _ _ hx.2.2,set_other _ _ _ _ hx.2.1]
  have hmember : ∀ query,
      query∈before++handle::after ↔ query=handle ∨ query∈before++after := by
    intro query
    simp only [List.mem_append,List.mem_cons,or_left_comm]
  have hneq : handle+1≠handle := by omega
  refine ⟨hres.1,SparseListInsert.replace_nodup before after (handle+1) handle hm.startsNodup hfreshRest,
    hres.2.1,?_,hres.2.2,?_,?_,?_⟩
  · intro query
    by_cases he : query=handle
    · subst query
      rw [set_same,hmember]
      simp only [Option.isSome_some,true_or]
    · by_cases ho : query=handle+1
      · subst query
        rw [set_other _ _ _ _ hneq,set_same,hmember]
        simp only [Option.isSome_none,Bool.false_eq_true,hneq,false_or,holdMissing]
      · simpa only [SparseIntervalPool.set,ite_eq_right he,ite_eq_right ho,List.mem_append,List.mem_cons,
          he,ho,false_or,ite_false] using hm.rangeFields query
  · intro start hs
    rcases (hmember start).mp hs with he | ht
    · subst start; exact ⟨high,set_same _ _ _,hb.1,by omega,hcapacity⟩
    · obtain ⟨last,hr,hp,hl,hc⟩ := hm.rangeBounds start (hsurvive start ht).1
      exact ⟨last,by rw [hread start ht]; exact hr,hp,hl,hc⟩
  · intro left hl right hr lowHigh highHigh hlookupLeft hlookupRight hless
    by_cases hln : left=handle
    · subst left
      have hrn : right≠handle := by omega
      have hrt := ((hmember right).mp hr).resolve_left hrn
      rw [set_same] at hlookupLeft
      rw [hread right hrt] at hlookupRight
      have hvalue := Option.some.inj hlookupLeft
      have hbefore : handle+1<right := by have hx := (hsurvive right hrt).2.1; omega
      have hgap := hm.separation (handle+1) hk right (hsurvive right hrt).1
        high highHigh hu hlookupRight hbefore
      omega
    · have hlt := ((hmember left).mp hl).resolve_left hln
      rw [hread left hlt] at hlookupLeft
      by_cases hrn : right=handle
      · subst right
        have hbelow : lowHigh<handle := by
          by_cases hh : handle≤lowHigh
          · have hf := SparseGeometryFacts.covered_free capacity reserved upper _ _ hm
              left lowHigh handle (hsurvive left hlt).1 hlookupLeft (by omega) hh
            rw [hlive] at hf
            cases hf
          · omega
        have hgap := hleft left (hsurvive left hlt).1 lowHigh hlookupLeft
        omega
      · have hrt := ((hmember right).mp hr).resolve_left hrn
        rw [hread right hrt] at hlookupRight
        exact hm.separation left (hsurvive left hlt).1 right (hsurvive right hrt).1
          lowHigh highHigh hlookupLeft hlookupRight hless
  · intro query hp hc
    constructor
    · intro hf
      by_cases hq : query=handle
      · subst query
        exact ⟨handle,(hmember handle).mpr (Or.inl rfl),high,set_same _ _ _,Nat.le_refl _,by omega⟩
      · rw [set_other _ _ _ _ hq] at hf
        obtain ⟨oldStart,hs,last,hupper,hl,hh⟩ := (hm.covers query hp hc).mp hf
        by_cases he : oldStart=handle+1
        · subst oldStart
          have hlast : last=high := Option.some.inj (hupper.symm.trans hu)
          exact ⟨handle,(hmember handle).mpr (Or.inl rfl),high,set_same _ _ _,by omega,by omega⟩
        · have ht := (SparseListRemove.member before after (handle+1) oldStart hm.startsNodup).mpr ⟨hs,he⟩
          refine ⟨oldStart,(hmember oldStart).mpr (Or.inr ht),last,?_,hl,hh⟩
          rw [hread oldStart ht]
          exact hupper
    · rintro ⟨oldStart,hs,last,hupper,hl,hh⟩
      by_cases he : oldStart=handle
      · subst oldStart
        rw [set_same] at hupper
        have hlast : high=last := Option.some.inj hupper
        by_cases hq : query=handle
        · subst query; exact set_same _ _ _
        · rw [set_other _ _ _ _ hq]
          exact (hm.covers query hp hc).mpr ⟨handle+1,hk,high,hu,by omega,by omega⟩
      · have ht := ((hmember oldStart).mp hs).resolve_left he
        rw [hread oldStart ht] at hupper
        have holdFree := (hm.covers query hp hc).mpr ⟨oldStart,(hsurvive oldStart ht).1,last,hupper,hl,hh⟩
        have hq : query≠handle := by
          intro h
          subst query
          rw [hlive] at holdFree
          cases holdFree
        rw [set_other _ _ _ _ hq]
        exact holdFree

end DynamicLexBFS.SparseReleaseRightGeometry
