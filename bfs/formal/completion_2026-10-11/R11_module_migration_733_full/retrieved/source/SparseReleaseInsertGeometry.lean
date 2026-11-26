module
public import SparseClearReservations
public import SparseGeometryFacts

@[expose] public section


set_option autoImplicit false

/-! Releasing a reserved address with no adjacent free interval creates
one singleton interval. The two absence premises are branch guards. -/
namespace DynamicLexBFS.SparseReleaseInsertGeometry
open SparseGeometry SparseIntervalPool

theorem release (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (pre post starts : List Nat) (handle : Nat)
    (hm : Model capacity reserved upper (pre++handle::post) starts)
    (hleft : ∀ start∈starts, ∀ high, upper start=some high → high+1≠handle)
    (hright : handle+1∉starts) :
    Model capacity (set reserved handle false) (set upper handle (some handle))
      (pre++post) (handle::starts) := by
  have hlive := (hm.liveFields handle).mpr (by simp)
  have hb := hm.liveBounds handle (by simp)
  have hfresh : handle∉starts := by
    intro hs
    obtain ⟨high,hu,_,hspan,_⟩ := hm.rangeBounds handle hs
    have hf := SparseGeometryFacts.covered_free capacity reserved upper _ starts hm
      handle high handle hs hu (Nat.le_refl _) hspan
    rw [hlive] at hf
    cases hf
  have hres := SparseClearReservations.clear capacity reserved upper pre post starts handle hm
  refine ⟨hres.1,List.nodup_cons.mpr ⟨hfresh,hm.startsNodup⟩,hres.2.1,?_,hres.2.2,?_,?_,?_⟩
  · intro query
    by_cases he : query=handle
    · subst query; simp only [set_same,Option.isSome_some,List.mem_cons_self]
    · simpa only [SparseIntervalPool.set,ite_eq_right he,List.mem_cons,he,false_or,ite_false]
        using hm.rangeFields query
  · intro start hs
    rcases List.mem_cons.mp hs with he | ht
    · subst start; exact ⟨handle,set_same _ _ _,hb.1,Nat.le_refl _,hb.2⟩
    · have hne : start≠handle := fun h => hfresh (h ▸ ht)
      obtain ⟨high,hu,hp,hl,hc⟩ := hm.rangeBounds start ht
      exact ⟨high,by rw [set_other _ _ _ _ hne]; exact hu,hp,hl,hc⟩
  · intro left hl right hr lowHigh highHigh hlookupLeft hlookupRight hless
    by_cases hln : left=handle
    · subst left
      have hrn : right≠handle := by omega
      have hrt := (List.mem_cons.mp hr).resolve_left hrn
      rw [set_same] at hlookupLeft
      have hvalue := Option.some.inj hlookupLeft
      have hneighbor : right≠handle+1 := fun he => hright (he ▸ hrt)
      omega
    · have hlt := (List.mem_cons.mp hl).resolve_left hln
      rw [set_other _ _ _ _ hln] at hlookupLeft
      by_cases hrn : right=handle
      · subst right
        have hbelow : lowHigh<handle := by
          by_cases hh : handle≤lowHigh
          · have hf := SparseGeometryFacts.covered_free capacity reserved upper _ starts hm
              left lowHigh handle hlt hlookupLeft (by omega) hh
            rw [hlive] at hf
            cases hf
          · omega
        have hgap := hleft left hlt lowHigh hlookupLeft
        omega
      · have hrt := (List.mem_cons.mp hr).resolve_left hrn
        rw [set_other _ _ _ _ hrn] at hlookupRight
        exact hm.separation left hlt right hrt lowHigh highHigh hlookupLeft hlookupRight hless
  · intro query hp hc
    constructor
    · intro hf
      by_cases hq : query=handle
      · subst query
        exact ⟨handle,List.mem_cons_self,handle,set_same _ _ _,Nat.le_refl _,Nat.le_refl _⟩
      · rw [set_other _ _ _ _ hq] at hf
        obtain ⟨start,hs,high,hu,hl,hh⟩ := (hm.covers query hp hc).mp hf
        have hne : start≠handle := fun he => hfresh (he ▸ hs)
        refine ⟨start,List.mem_cons_of_mem handle hs,high,?_,hl,hh⟩
        rw [set_other _ _ _ _ hne]
        exact hu
    · rintro ⟨start,hs,high,hu,hl,hh⟩
      by_cases hstart : start=handle
      · subst start
        rw [set_same] at hu
        have heHigh : handle=high := Option.some.inj hu
        have hquery : query=handle := by omega
        subst query
        exact set_same _ _ _
      · have htail := (List.mem_cons.mp hs).resolve_left hstart
        rw [set_other _ _ _ _ hstart] at hu
        have hold := (hm.covers query hp hc).mpr ⟨start,htail,high,hu,hl,hh⟩
        have hq : query≠handle := by
          intro he
          subst query
          rw [hlive] at hold
          cases hold
        rw [set_other _ _ _ _ hq]
        exact hold

end DynamicLexBFS.SparseReleaseInsertGeometry
