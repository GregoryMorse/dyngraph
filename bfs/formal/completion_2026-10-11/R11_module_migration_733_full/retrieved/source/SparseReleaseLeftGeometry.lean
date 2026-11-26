module
public import SparseClearReservations
public import SparseGeometryFacts

@[expose] public section


set_option autoImplicit false

/-! A release adjacent only on its left extends that interval by one.
The right-start absence is exactly the non-merging branch condition. -/
namespace DynamicLexBFS.SparseReleaseLeftGeometry
open SparseGeometry SparseIntervalPool

theorem release (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (pre post starts : List Nat) (handle start : Nat)
    (hm : Model capacity reserved upper (pre++handle::post) starts)
    (hs : start∈starts) (hu : upper start=some (handle-1)) (hright : handle+1∉starts) :
    Model capacity (set reserved handle false) (set upper start (some handle)) (pre++post) starts := by
  have hlive := (hm.liveFields handle).mpr (by simp)
  have hb := hm.liveBounds handle (by simp)
  obtain ⟨oldHigh,hold,hpositive,hspan,_⟩ := hm.rangeBounds start hs
  have hhigh : oldHigh=handle-1 := Option.some.inj (hold.symm.trans hu)
  rw [hhigh] at hspan
  have hres := SparseClearReservations.clear capacity reserved upper pre post starts handle hm
  have hpresence : ∀ query,
      (set upper start (some handle) query).isSome=(upper query).isSome := by
    intro query
    by_cases he : query=start
    · subst query; rw [set_same,hu]; rfl
    · rw [set_other _ _ _ _ he]
  refine ⟨hres.1,hm.startsNodup,hres.2.1,?_,hres.2.2,?_,?_,?_⟩
  · intro query; rw [hpresence]; exact hm.rangeFields query
  · intro query hq
    by_cases he : query=start
    · subst query; exact ⟨handle,set_same _ _ _,hpositive,by omega,hb.2⟩
    · obtain ⟨high,hr,hp,hl,hc⟩ := hm.rangeBounds query hq
      exact ⟨high,by rw [set_other _ _ _ _ he]; exact hr,hp,hl,hc⟩
  · intro left hl right hr lowHigh highHigh hlookupLeft hlookupRight hless
    by_cases hls : left=start
    · subst left
      have hrs : right≠start := by omega
      rw [set_same] at hlookupLeft
      rw [set_other _ _ _ _ hrs] at hlookupRight
      have hvalue := Option.some.inj hlookupLeft
      have hgap := hm.separation start hs right hr (handle-1) highHigh hu hlookupRight hless
      have hneighbor : right≠handle+1 := fun he => hright (he ▸ hr)
      omega
    · rw [set_other _ _ _ _ hls] at hlookupLeft
      by_cases hrs : right=start
      · subst right
        exact hm.separation left hl start hs lowHigh (handle-1) hlookupLeft hu hless
      · rw [set_other _ _ _ _ hrs] at hlookupRight
        exact hm.separation left hl right hr lowHigh highHigh hlookupLeft hlookupRight hless
  · intro query hp hc
    constructor
    · intro hf
      by_cases hq : query=handle
      · subst query
        exact ⟨start,hs,handle,set_same _ _ _,by omega,Nat.le_refl _⟩
      · rw [set_other _ _ _ _ hq] at hf
        obtain ⟨oldStart,hmem,high,hupper,hl,hh⟩ := (hm.covers query hp hc).mp hf
        by_cases he : oldStart=start
        · subst oldStart
          have hlast : high=handle-1 := Option.some.inj (hupper.symm.trans hu)
          exact ⟨start,hs,handle,set_same _ _ _,hl,by omega⟩
        · refine ⟨oldStart,hmem,high,?_,hl,hh⟩
          rw [set_other _ _ _ _ he]
          exact hupper
    · rintro ⟨oldStart,hmem,high,hupper,hl,hh⟩
      by_cases he : oldStart=start
      · subst oldStart
        rw [set_same] at hupper
        have hlast : handle=high := Option.some.inj hupper
        by_cases hq : query=handle
        · subst query; exact set_same _ _ _
        · rw [set_other _ _ _ _ hq]
          exact (hm.covers query hp hc).mpr ⟨start,hs,handle-1,hu,hl,by omega⟩
      · rw [set_other _ _ _ _ he] at hupper
        have holdFree := (hm.covers query hp hc).mpr ⟨oldStart,hmem,high,hupper,hl,hh⟩
        have hq : query≠handle := by
          intro h
          subst query
          rw [hlive] at holdFree
          cases holdFree
        rw [set_other _ _ _ _ hq]
        exact holdFree

end DynamicLexBFS.SparseReleaseLeftGeometry
