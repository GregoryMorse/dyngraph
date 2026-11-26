module
public import SparseClearReservations
public import SparseGeometryFacts

@[expose] public section


set_option autoImplicit false

/-! Releasing between two free intervals joins their spans and removes
exactly the right start. This proves the complete geometric partition. -/
namespace DynamicLexBFS.SparseReleaseJoinGeometry
open SparseGeometry SparseIntervalPool

theorem release (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (pre post before after : List Nat) (handle start high : Nat)
    (hm : Model capacity reserved upper (pre++handle::post) (before++(handle+1)::after))
    (hs : start∈before++(handle+1)::after) (hl : upper start=some (handle-1))
    (hr : upper (handle+1)=some high) :
    Model capacity (set reserved handle false)
      (set (set upper (handle+1) none) start (some high)) (pre++post) (before++after) := by
  have hk : handle+1∈before++(handle+1)::after := by simp
  have hlive := (hm.liveFields handle).mpr (by simp)
  have hb := hm.liveBounds handle (by simp)
  obtain ⟨oldLeft,hleft,hpositive,hleftSpan,_⟩ := hm.rangeBounds start hs
  have hleftHigh : oldLeft=handle-1 := Option.some.inj (hleft.symm.trans hl)
  rw [hleftHigh] at hleftSpan
  obtain ⟨oldRight,hright,_,hrightSpan,hcapacity⟩ := hm.rangeBounds (handle+1) hk
  have hrightHigh : oldRight=high := Option.some.inj (hright.symm.trans hr)
  rw [hrightHigh] at hrightSpan hcapacity
  have hdistinct : start≠handle+1 := by omega
  have hleftMember := (SparseListRemove.member before after (handle+1) start hm.startsNodup).mpr ⟨hs,hdistinct⟩
  have hmissing := SparseListRemove.missing before after (handle+1) hm.startsNodup
  have hsurvive : ∀ query∈before++after,
      query∈before++(handle+1)::after ∧ query≠handle+1 := by
    intro query hq
    exact (SparseListRemove.member before after (handle+1) query hm.startsNodup).mp hq
  have hread : ∀ query∈before++after, query≠start →
      set (set upper (handle+1) none) start (some high) query=upper query := by
    intro query hq hne
    rw [set_other _ _ _ _ hne,set_other _ _ _ _ (hsurvive query hq).2]
  have hres := SparseClearReservations.clear capacity reserved upper pre post _ handle hm
  refine ⟨hres.1,SparseListRemove.nodup before after (handle+1) hm.startsNodup,hres.2.1,?_,hres.2.2,?_,?_,?_⟩
  · intro query
    by_cases hqs : query=start
    · subst query
      simp only [set_same,Option.isSome_some,hleftMember]
    · by_cases hqr : query=handle+1
      · subst query
        rw [set_other _ _ _ _ (Ne.symm hdistinct),set_same]
        simp only [Option.isSome_none,Bool.false_eq_true,hmissing]
      · simpa only [SparseIntervalPool.set,ite_eq_right hqs,ite_eq_right hqr,List.mem_append,List.mem_cons,
          hqr,false_or,ite_false] using hm.rangeFields query
  · intro query hq
    by_cases he : query=start
    · subst query
      exact ⟨high,set_same _ _ _,hpositive,by omega,hcapacity⟩
    · obtain ⟨last,hupper,hp,hspan,hc⟩ := hm.rangeBounds query (hsurvive query hq).1
      exact ⟨last,by rw [hread query hq he]; exact hupper,hp,hspan,hc⟩
  · intro left hleftMember right hrightMember lowHigh highHigh hlookupLeft hlookupRight hless
    by_cases hls : left=start
    · subst left
      have hrs : right≠start := by omega
      rw [set_same] at hlookupLeft
      rw [hread right hrightMember hrs] at hlookupRight
      have hvalue := Option.some.inj hlookupLeft
      have hgap := hm.separation start hs right (hsurvive right hrightMember).1
        (handle-1) highHigh hl hlookupRight hless
      have hbefore : handle+1<right := by
        have hne := (hsurvive right hrightMember).2
        omega
      have hrightGap := hm.separation (handle+1) hk right (hsurvive right hrightMember).1
        high highHigh hr hlookupRight hbefore
      omega
    · rw [hread left hleftMember hls] at hlookupLeft
      by_cases hrs : right=start
      · subst right
        exact hm.separation left (hsurvive left hleftMember).1 start hs
          lowHigh (handle-1) hlookupLeft hl hless
      · rw [hread right hrightMember hrs] at hlookupRight
        exact hm.separation left (hsurvive left hleftMember).1 right (hsurvive right hrightMember).1
          lowHigh highHigh hlookupLeft hlookupRight hless
  · intro query hp hc
    constructor
    · intro hf
      by_cases hq : query=handle
      · subst query
        exact ⟨start,hleftMember,high,set_same _ _ _,by omega,by omega⟩
      · rw [set_other _ _ _ _ hq] at hf
        obtain ⟨oldStart,hmem,last,hupper,hlo,hhi⟩ := (hm.covers query hp hc).mp hf
        by_cases hls : oldStart=start
        · subst oldStart
          have hlast : last=handle-1 := Option.some.inj (hupper.symm.trans hl)
          exact ⟨start,hleftMember,high,set_same _ _ _,hlo,by omega⟩
        · by_cases hrs : oldStart=handle+1
          · subst oldStart
            have hlast : last=high := Option.some.inj (hupper.symm.trans hr)
            exact ⟨start,hleftMember,high,set_same _ _ _,by omega,by omega⟩
          · have hrest := (SparseListRemove.member before after (handle+1) oldStart hm.startsNodup).mpr ⟨hmem,hrs⟩
            refine ⟨oldStart,hrest,last,?_,hlo,hhi⟩
            rw [hread oldStart hrest hls]
            exact hupper
    · rintro ⟨oldStart,hmem,last,hupper,hlo,hhi⟩
      by_cases hls : oldStart=start
      · subst oldStart
        rw [set_same] at hupper
        have hlast : high=last := Option.some.inj hupper
        by_cases hq : query=handle
        · subst query; exact set_same _ _ _
        · rw [set_other _ _ _ _ hq]
          by_cases hbelow : query<handle
          · exact (hm.covers query hp hc).mpr ⟨start,hs,handle-1,hl,hlo,by omega⟩
          · exact (hm.covers query hp hc).mpr ⟨handle+1,hk,high,hr,by omega,by omega⟩
      · rw [hread oldStart hmem hls] at hupper
        have holdFree := (hm.covers query hp hc).mpr ⟨oldStart,(hsurvive oldStart hmem).1,last,hupper,hlo,hhi⟩
        have hq : query≠handle := by
          intro he
          subst query
          rw [hlive] at holdFree
          cases holdFree
        rw [set_other _ _ _ _ hq]
        exact holdFree

end DynamicLexBFS.SparseReleaseJoinGeometry
