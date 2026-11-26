module
public import SparseListRemove
public import SparseGeometryFacts

@[expose] public section


set_option autoImplicit false

/-! Reserving a singleton free interval removes exactly that interval
and marks its address reserved, preserving every geometric clause. -/
namespace DynamicLexBFS.SparseSingletonGeometry
open SparseGeometry SparseIntervalPool

theorem reserve (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (live pre post : List Nat) (key : Nat) (hm : Model capacity reserved upper live (pre++key::post))
    (hu : upper key=some key) :
    Model capacity (set reserved key true) (set upper key none) (key::live) (pre++post) := by
  have hk : key∈pre++key::post := by simp
  obtain ⟨high,hupper,hpositive,_,hbound⟩ := hm.rangeBounds key hk
  have hehigh : high=key := Option.some.inj (hupper.symm.trans hu)
  rw [hehigh] at hbound
  have hfree := SparseGeometryFacts.covered_free capacity reserved upper live _ hm key key key hk hu
    (Nat.le_refl _) (Nat.le_refl _)
  have hfresh : key∉live := by
    intro hl
    have ht := (hm.liveFields key).mpr hl
    rw [ht] at hfree
    cases hfree
  have hremoved := SparseListRemove.missing pre post key hm.startsNodup
  refine ⟨List.nodup_cons.mpr ⟨hfresh,hm.liveNodup⟩,
    SparseListRemove.nodup pre post key hm.startsNodup,?_,?_,?_,?_,?_,?_⟩
  · intro query
    by_cases he : query=key
    · subst query
      simp only [set_same,List.mem_cons_self]
    · simpa only [SparseIntervalPool.set,ite_eq_right he,List.mem_cons,he,false_or,ite_false]
        using hm.liveFields query
  · intro query
    by_cases he : query=key
    · subst query
      simp only [set_same,Option.isSome_none,Bool.false_eq_true,hremoved]
    · simpa only [SparseIntervalPool.set,ite_eq_right he,List.mem_append,List.mem_cons,
        he,false_or,ite_false] using hm.rangeFields query
  · intro query hq
    rcases List.mem_cons.mp hq with he | hl
    · subst query; exact ⟨hpositive,hbound⟩
    · exact hm.liveBounds query hl
  · intro start hs
    have hmem := (SparseListRemove.member pre post key start hm.startsNodup).mp hs
    obtain ⟨last,hr,hp,hl,hc⟩ := hm.rangeBounds start hmem.1
    exact ⟨last,by rw [set_other _ _ _ _ hmem.2]; exact hr,hp,hl,hc⟩
  · intro left hl right hr lowHigh highHigh hleft hright hless
    have hleftMem := (SparseListRemove.member pre post key left hm.startsNodup).mp hl
    have hrightMem := (SparseListRemove.member pre post key right hm.startsNodup).mp hr
    rw [set_other _ _ _ _ hleftMem.2] at hleft
    rw [set_other _ _ _ _ hrightMem.2] at hright
    exact hm.separation left hleftMem.1 right hrightMem.1 lowHigh highHigh hleft hright hless
  · intro query hp hc
    constructor
    · intro hqfree
      have hq : query≠key := by
        intro he
        subst query
        rw [set_same] at hqfree
        cases hqfree
      rw [set_other _ _ _ _ hq] at hqfree
      obtain ⟨start,hs,last,hr,hl,hh⟩ := (hm.covers query hp hc).mp hqfree
      have hstart : start≠key := by
        intro he
        subst start
        have heLast : last=key := Option.some.inj (hr.symm.trans hu)
        omega
      refine ⟨start,(SparseListRemove.member pre post key start hm.startsNodup).mpr ⟨hs,hstart⟩,
        last,?_,hl,hh⟩
      rw [set_other _ _ _ _ hstart]
      exact hr
    · rintro ⟨start,hs,last,hr,hl,hh⟩
      have hmem := (SparseListRemove.member pre post key start hm.startsNodup).mp hs
      rw [set_other _ _ _ _ hmem.2] at hr
      have hq : query≠key := by
        intro he
        subst query
        exact hmem.2 (SparseGeometryFacts.overlap_unique capacity reserved upper live _ hm
          start key last key key hmem.1 hk hr hu hl hh (Nat.le_refl _) (Nat.le_refl _))
      rw [set_other _ _ _ _ hq]
      exact (hm.covers query hp hc).mpr ⟨start,hmem.1,last,hr,hl,hh⟩

end DynamicLexBFS.SparseSingletonGeometry
