module
public import SparseGeometryFacts

@[expose] public section


set_option autoImplicit false

/-! Reserving the first address of a longer free interval shifts its
lower endpoint by one and preserves the exact maximal partition. -/
namespace DynamicLexBFS.SparseShortenGeometry
open SparseGeometry SparseIntervalPool

theorem next_absent (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (live post : List Nat) (key high : Nat) (hm : Model capacity reserved upper live (key::post))
    (hu : upper key=some high) (hw : key<high) : key+1∉key::post := by
  intro hnew
  obtain ⟨last,hr,_,hl,_⟩ := hm.rangeBounds (key+1) hnew
  have hbound : key+1≤high := by omega
  have he := SparseGeometryFacts.overlap_unique capacity reserved upper live _ hm
    key (key+1) high last (key+1) List.mem_cons_self hnew hu hr
    (by omega) hbound (Nat.le_refl _) hl
  omega

theorem reserve (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (live post : List Nat) (key high : Nat) (hm : Model capacity reserved upper live (key::post))
    (hu : upper key=some high) (hw : key<high) :
    Model capacity (set reserved key true) (set (set upper key none) (key+1) (some high))
      (key::live) ((key+1)::post) := by
  obtain ⟨oldHigh,hold,hpositive,hspan,hcapacity⟩ := hm.rangeBounds key List.mem_cons_self
  have hhigh : oldHigh=high := Option.some.inj (hold.symm.trans hu)
  rw [hhigh] at hcapacity hspan
  have hwide : key+1≤high := by omega
  have hnew := next_absent capacity reserved upper live post key high hm hu hw
  have hnewPost : key+1∉post := fun h => hnew (List.mem_cons_of_mem key h)
  have hkeyPost := (List.nodup_cons.mp hm.startsNodup).1
  have hfresh : key∉live := by
    intro hl
    have ht := (hm.liveFields key).mpr hl
    have hf := SparseGeometryFacts.covered_free capacity reserved upper live _ hm key high key
      List.mem_cons_self hu (Nat.le_refl _) hspan
    rw [ht] at hf
    cases hf
  have htail : ∀ query∈post, query∈key::post ∧ query≠key ∧ query≠key+1 := by
    intro query hq
    exact ⟨List.mem_cons_of_mem key hq,fun h => hkeyPost (h ▸ hq),fun h => hnewPost (h ▸ hq)⟩
  have hread : ∀ query∈post,
      set (set upper key none) (key+1) (some high) query=upper query := by
    intro query hq
    have hb := htail query hq
    rw [set_other _ _ _ _ hb.2.2,set_other _ _ _ _ hb.2.1]
  have hkeyNew : key≠key+1 := by omega
  refine ⟨List.nodup_cons.mpr ⟨hfresh,hm.liveNodup⟩,
    List.nodup_cons.mpr ⟨hnewPost,(List.nodup_cons.mp hm.startsNodup).2⟩,?_,?_,?_,?_,?_,?_⟩
  · intro query
    by_cases he : query=key
    · subst query; simp only [set_same,List.mem_cons_self]
    · simpa only [SparseIntervalPool.set,ite_eq_right he,List.mem_cons,he,false_or,ite_false]
        using hm.liveFields query
  · intro query
    by_cases hn : query=key+1
    · subst query; simp only [set_same,Option.isSome_some,List.mem_cons_self]
    · by_cases ho : query=key
      · subst query
        rw [set_other _ _ _ _ hkeyNew,set_same]
        simp only [Option.isSome_none,Bool.false_eq_true,List.mem_cons,hkeyNew,false_or,hkeyPost]
      · simpa only [SparseIntervalPool.set,ite_eq_right hn,ite_eq_right ho,List.mem_cons,hn,ho,false_or,ite_false]
          using hm.rangeFields query
  · intro query hq
    rcases List.mem_cons.mp hq with he | hl
    · subst query; exact ⟨hpositive,by omega⟩
    · exact hm.liveBounds query hl
  · intro query hq
    rcases List.mem_cons.mp hq with he | ht
    · subst query
      exact ⟨high,set_same _ _ _,by omega,hwide,hcapacity⟩
    · obtain ⟨last,hr,hp,hl,hc⟩ := hm.rangeBounds query (htail query ht).1
      exact ⟨last,by rw [hread query ht]; exact hr,hp,hl,hc⟩
  · intro left hl right hr lowHigh highHigh hleft hright hless
    by_cases hln : left=key+1
    · subst left
      have hrn : right≠key+1 := by omega
      have hrt := (List.mem_cons.mp hr).resolve_left hrn
      rw [set_same] at hleft
      rw [hread right hrt] at hright
      have hb := hm.separation key List.mem_cons_self right (htail right hrt).1
        high highHigh hu hright (by omega)
      have he := Option.some.inj hleft
      omega
    · have hlt := (List.mem_cons.mp hl).resolve_left hln
      rw [hread left hlt] at hleft
      by_cases hrn : right=key+1
      · subst right
        rw [set_same] at hright
        have hbefore : left<key := by have hb := (htail left hlt).2.1; omega
        have hb := hm.separation left (htail left hlt).1 key List.mem_cons_self
          lowHigh high hleft hu hbefore
        omega
      · have hrt := (List.mem_cons.mp hr).resolve_left hrn
        rw [hread right hrt] at hright
        exact hm.separation left (htail left hlt).1 right (htail right hrt).1
          lowHigh highHigh hleft hright hless
  · intro query hp hc
    constructor
    · intro hf
      have hq : query≠key := by
        intro he; subst query; rw [set_same] at hf; cases hf
      rw [set_other _ _ _ _ hq] at hf
      obtain ⟨start,hs,last,hr,hl,hh⟩ := (hm.covers query hp hc).mp hf
      by_cases hstart : start=key
      · subst start
        have heLast : last=high := Option.some.inj (hr.symm.trans hu)
        refine ⟨key+1,List.mem_cons_self,high,set_same _ _ _,by omega,?_⟩
        omega
      · have ht := (List.mem_cons.mp hs).resolve_left hstart
        refine ⟨start,List.mem_cons_of_mem (key+1) ht,last,?_,hl,hh⟩
        rw [hread start ht]
        exact hr
    · rintro ⟨start,hs,last,hr,hl,hh⟩
      by_cases hstart : start=key+1
      · subst start
        rw [set_same] at hr
        have heLast : high=last := Option.some.inj hr
        have hq : query≠key := by omega
        rw [set_other _ _ _ _ hq]
        exact (hm.covers query hp hc).mpr
          ⟨key,List.mem_cons_self,high,hu,by omega,by omega⟩
      · have ht := (List.mem_cons.mp hs).resolve_left hstart
        rw [hread start ht] at hr
        have hq : query≠key := by
          intro he
          subst query
          have heStart := SparseGeometryFacts.overlap_unique capacity reserved upper live _ hm
            start key last high key (htail start ht).1 List.mem_cons_self hr hu hl hh
            (Nat.le_refl _) hspan
          exact (htail start ht).2.1 heStart
        rw [set_other _ _ _ _ hq]
        exact (hm.covers query hp hc).mpr ⟨start,(htail start ht).1,last,hr,hl,hh⟩

end DynamicLexBFS.SparseShortenGeometry
