module

import LNF.Reducible.DfsDeletionMin
public import LNF.Reducible.DfsDeletionWF

public section

/-! The trigger chosen by `locateNext` has the least earliest-visit time: no pending `vc` vertex has
    a potential parent outside `vc` visitable earlier.  First half of the trigger-minimality argument. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem minPair_some (c : Cfg W) (l : List (Nat × W)) (h : l ≠ []) : ∃ m, minPair c l = some m := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact ⟨_, rfl⟩

theorem keyLt_false_le (c : Cfg W) (a b : Nat × W) (h : keyLt c a b = false) : b.1 ≤ a.1 := by
  simp only [keyLt, decide_eq_false_iff_not] at h
  omega

theorem candLt_false_le (c : Cfg W) (a b : Nat × W × Nat × W) (h : candLt c a b = false) : b.1 ≤ a.1 := by
  simp only [candLt, decide_eq_false_iff_not] at h
  omega

/-- for every pending `vc` vertex and every potential parent outside `vc`, the chosen earliest visit
    time is at most that parent's local earliest visit time -/
theorem locateNext_ev_le (c : Cfg W) (hinj : ∀ x y : W, c.lab x = c.lab y → x = y) (s : DS W)
    (m : Nat × W × Nat × W)
    (hm : minCand c (cand c s) = some m) (v q : W) (hv : v ∈ s.vc)
    (hq : q ∈ c.root :: c.gpred v) (hqv : q ∉ s.vc) : m.1 ≤ lev c s q := by
  have hl : ((c.root :: c.gpred v).filter (fun p => decide (p ∉ s.vc))).map (fun p => (lev c s p, p)) ≠ [] := by
    intro e
    have : (lev c s q, q) ∈ ((c.root :: c.gpred v).filter (fun p => decide (p ∉ s.vc))).map (fun p => (lev c s p, p)) :=
      List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hqv⟩, rfl⟩
    rw [e] at this
    exact absurd this (by simp)
  obtain ⟨e, he⟩ := minPair_some c _ hl
  have hpot : potPar c s v = some e := by unfold potPar; exact he
  have h1 := (minPair_min c _ e he).2 (lev c s q, q) (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hqv⟩, rfl⟩)
  have h2 := keyLt_false_le c _ _ h1
  have hmem : (e.1, e.2, s.pre v, v) ∈ cand c s :=
    List.mem_filterMap.mpr ⟨v, hv, by simp [hpot]⟩
  have h3 := (minCand_min c hinj _ m hm).2 _ hmem
  have h4 := candLt_false_le c _ _ h3
  simp only at h2 h4
  omega

/-- the chosen tuple: `t` is pending, `p` a potential parent outside `vc` with `ev = lev p` -/
theorem minCand_parent (c : Cfg W) (s : DS W) (ev : Nat) (p : W) (k : Nat) (t : W)
    (hm : minCand c (cand c s) = some (ev, p, k, t)) :
    t ∈ s.vc ∧ p ∈ c.root :: c.gpred t ∧ p ∉ s.vc ∧ ev = lev c s p ∧ k = s.pre t := by
  have hmem := minCand_mem c _ _ hm
  unfold cand at hmem
  obtain ⟨v, hv, hv2⟩ := List.mem_filterMap.mp hmem
  cases hpp : potPar c s v with
  | none => simp [hpp] at hv2
  | some e =>
    simp only [hpp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv2
    obtain ⟨he1, he2, he3, he4⟩ := hv2
    subst he4
    have hmn : minPair c (((c.root :: c.gpred v).filter (fun p => decide (p ∉ s.vc))).map fun p => (lev c s p, p)) = some e := hpp
    have hin := (minPair_min c _ e hmn).1
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hin
    obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
    have hq2' : q ∉ s.vc := by simpa using hq2
    have hqe1 : lev c s q = e.1 := congrArg Prod.fst hqe
    have hqe2 : q = e.2 := congrArg Prod.snd hqe
    subst he2
    refine ⟨hv, ?_, ?_, ?_, he3.symm⟩
    · rw [← hqe2]; exact hq1
    · rw [← hqe2]; exact hq2'
    · rw [← he1, ← hqe1, hqe2]

end LNF.Reducible.DfsDel
