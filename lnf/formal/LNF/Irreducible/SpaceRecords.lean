module

public import LNF.Irreducible.SpaceJungle
import LNF.Irreducible.RecordSize
import LNF.Irreducible.ForestInvariants

public section

/-! The tightness family realized as a configuration: its collapse has exactly `d·k²` records
(`irred:inline:space_family`, tightness half of `irred:prop:space`).

The family jungle `famConf` (`SpaceJungle.lean`) is a genuine `NConf Nat` with the DFS-jungle
axioms; its vertex list is `0..d+2k` and the processing order is the descending list (preorder
increases with the vertex number).  By `records_exact` the records of the collapse are the
true records, which `fam_records` determines at the nested headers and which vanish at every other
header. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

@[expose] def fverts (d k : Nat) : List Nat := List.range (d + 2 * k + 1)

@[expose] def fO (d k : Nat) : List Nat := (fverts d k).reverse

section
variable (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k)

include hd hk in
theorem fam_anc_char (h u : Nat) :
    (famConf d k hd hk).jungle.Anc h u ↔
      ((h = 0 ∧ u ≤ d + 2 * k) ∨ (1 ≤ h ∧ h ≤ d + k ∧ h ≤ u ∧ u ≤ d + k) ∨
       (d + k < h ∧ h ≤ d + 2 * k ∧ h ≤ u ∧ u ≤ d + 2 * k) ∨ (d + 2 * k < h ∧ u = h)) := by
  show (famJungle d k hd hk).Anc h u ↔ _
  rw [ancestor_iff_interval']
  show (fpre d k (some h) ≤ fpre d k (some u) ∧ fpost d k (some u) ≤ fpost d k (some h)) ↔ _
  simp only [fpre, fpost]
  splom

include hd hk in
theorem fam_edgeIn (a b : Nat) (e : fE d k a b) : a ∈ fverts d k ∧ b ∈ fverts d k := by
  unfold fverts
  simp only [List.mem_range]
  unfold fE at e
  omega

include hd hk in
theorem fam_parentIn (y p : Nat) (_ : y ∈ fverts d k) (h : (famConf d k hd hk).jungle.parent y = some p) :
    p ∈ fverts d k :=
  (fam_edgeIn d k hd hk p y (fam_tree_edge d k hd hk p y h)).1

theorem fam_memO (v : Nat) : v ∈ fO d k ↔ v ∈ fverts d k := by
  unfold fO; simp

include hd hk in
theorem fam_sort : (fO d k).Pairwise
    (fun a b => (famConf d k hd hk).jungle.pre (some b) < (famConf d k hd hk).jungle.pre (some a)) := by
  unfold fO fverts
  rw [List.pairwise_reverse]
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range)
  intro a b ha hb lt
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  show fpre d k (some a) < fpre d k (some b)
  simp only [fpre]
  splom

include hd hk in
/-- Inside edges of a subtree rooted above the nested headers increase the vertex number. -/
theorem fam_inside_mono (h a b : Nat) (hh : d < h) (e : fE d k a b)
    (ha : (famConf d k hd hk).jungle.Anc h a) (hb : (famConf d k hd hk).jungle.Anc h b) : a ≤ b := by
  rw [fam_anc_char d k hd hk] at ha hb
  unfold fE at e
  omega

include hd hk in
theorem fam_reach_mono (h : Nat) (hh : d < h) {u x : Nat}
    (r : Reach (inside (famConf d k hd hk).edge ((famConf d k hd hk).jungle.Anc h)) u x) : u ≤ x := by
  induction r with
  | refl => exact Nat.le_refl _
  | @tail b c _ e ih =>
    exact Nat.le_trans ih (fam_inside_mono d k hd hk h b c hh e.2.2 e.1 e.2.1)

include hd hk in
/-- No records at the root or below the nested headers. -/
theorem fam_no_rec (h w u : Nat) (hv : h ≤ d + 2 * k) (hc : h = 0 ∨ d < h) :
    ¬ (u ≠ h ∧ LocalBody (famConf d k hd hk).edge ((famConf d k hd hk).jungle.Anc h) h u ∧
       (famConf d k hd hk).edge w u ∧ ¬ (famConf d k hd hk).jungle.Anc h w) := by
  rintro ⟨ne, lb, e, nw⟩
  have e' : fE d k w u := e
  rcases hc with rfl | hh
  · apply nw
    rw [fam_anc_char d k hd hk]
    have := fam_edgeIn d k hd hk w u e'
    simp only [fverts, List.mem_range] at this
    omega
  · have le := fam_reach_mono d k hd hk h hh lb.2
    have := (fam_anc_char d k hd hk h u).mp lb.1
    omega

include hd hk in
theorem fam_anc_nested (ℓ : Nat) (hℓ : 1 ≤ ℓ) (hℓd : ℓ ≤ d) :
    (famConf d k hd hk).jungle.Anc ℓ = fP d k ℓ := by
  funext u
  apply propext
  rw [fam_anc_char d k hd hk]
  unfold fP
  omega

/-! ### The record count of the collapse -/

open Classical in
include hd hk in
theorem fam_recCount_nested (ℓ : Nat) (hℓ : 1 ≤ ℓ) (hℓd : ℓ ≤ d) :
    recCount (KK (famConf d k hd hk) (fverts d k) (fO d k)) (fverts d k) ℓ = k * k := by
  have gO : ℓ ∈ fO d k := (fam_memO d k ℓ).mpr (by simp [fverts]; omega)
  have re := (records_exact (famConf d k hd hk) (fverts d k) (fam_edgeIn d k hd hk)
    (fam_parentIn d k hd hk) (fam_memO d k) (fam_sort d k hd hk) gO).1
  have anc := fam_anc_nested d k hd hk ℓ hℓ hℓd
  unfold recCount
  have eq : (pairs (fverts d k)).countP
      (fun p => decide (p ∈ (KK (famConf d k hd hk) (fverts d k) (fO d k)).ent ℓ)) =
      (pairs (fverts d k)).countP
        (fun p => decide (d + k < p.1 ∧ p.1 ≤ d + 2 * k) && decide (d < p.2 ∧ p.2 ≤ d + k)) := by
    apply List.countP_congr
    intro p _
    have hr := re p.1 p.2
    rw [anc] at hr
    have fr := fam_records d k ℓ p.2 p.1 hℓ hℓd
    have key : p ∈ (KK (famConf d k hd hk) (fverts d k) (fO d k)).ent ℓ ↔
        (d + k < p.1 ∧ p.1 ≤ d + 2 * k) ∧ (d < p.2 ∧ p.2 ≤ d + k) := by
      constructor
      · intro m
        obtain ⟨a, b, c, e⟩ := hr.mp m
        have := fr.mp ⟨b, a, c, e⟩
        exact ⟨⟨this.2.2.1, this.2.2.2⟩, this.1, this.2.1⟩
      · rintro ⟨⟨a1, a2⟩, b1, b2⟩
        obtain ⟨b, a, c, e⟩ := fr.mpr ⟨b1, b2, a1, a2⟩
        exact hr.mpr ⟨a, b, c, e⟩
    simp only [decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
    simp only [Bool.decide_and, key]
  rw [eq]
  unfold pairs
  rw [countP_pairs_prod (fun x => decide (d + k < x ∧ x ≤ d + 2 * k))
    (fun x => decide (d < x ∧ x ≤ d + k))]
  unfold fverts
  rw [countP_range_interval (d + k) (d + 2 * k), countP_range_interval d (d + k)]
  have a1 : min (d + 2 * k + 1) (d + 2 * k + 1) - min (d + 2 * k + 1) (d + k + 1) = k := by omega
  have a2 : min (d + 2 * k + 1) (d + k + 1) - min (d + 2 * k + 1) (d + 1) = k := by omega
  rw [a1, a2]

open Classical in
include hd hk in
theorem fam_recCount_other (h : Nat) (hv : h ≤ d + 2 * k) (hc : h = 0 ∨ d < h) :
    recCount (KK (famConf d k hd hk) (fverts d k) (fO d k)) (fverts d k) h = 0 := by
  have gO : h ∈ fO d k := (fam_memO d k h).mpr (by simp [fverts]; omega)
  have re := (records_exact (famConf d k hd hk) (fverts d k) (fam_edgeIn d k hd hk)
    (fam_parentIn d k hd hk) (fam_memO d k) (fam_sort d k hd hk) gO).1
  unfold recCount
  rw [List.countP_eq_zero]
  intro p _ m
  have m' : p ∈ (KK (famConf d k hd hk) (fverts d k) (fO d k)).ent h := of_decide_eq_true m
  exact fam_no_rec d k hd hk h p.1 p.2 hv hc ((re p.1 p.2).mp m')

theorem sum_range_ite (d c : Nat) : ∀ N, ((List.range N).map fun h => if 1 ≤ h ∧ h ≤ d then c else 0).sum =
    (min N (d + 1) - min N 1) * c := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h : 1 ≤ N ∧ N ≤ d
    · have h1 : min (N + 1) (d + 1) - min (N + 1) 1 = (min N (d + 1) - min N 1) + 1 := by omega
      simp only [h, and_self, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, h1, Nat.add_mul, Nat.one_mul]
    · have h1 : min (N + 1) (d + 1) - min (N + 1) 1 = (min N (d + 1) - min N 1) := by omega
      simp only [h, ite_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, h1]

include hd hk in
/-- **`R = d·k²` for the actual collapse of the family configuration.** -/
theorem fam_recSize :
    recSize (KK (famConf d k hd hk) (fverts d k) (fO d k)) (fverts d k) (fO d k) = d * (k * k) := by
  unfold recSize fO
  rw [List.map_reverse, List.sum_reverse]
  have each : ∀ h ∈ fverts d k,
      recCount (KK (famConf d k hd hk) (fverts d k) (fverts d k).reverse) (fverts d k) h =
        (if 1 ≤ h ∧ h ≤ d then k * k else 0) := by
    intro h hm
    have hv : h ≤ d + 2 * k := by simp [fverts] at hm; omega
    by_cases c : 1 ≤ h ∧ h ≤ d
    · rw [if_pos c]; exact fam_recCount_nested d k hd hk h c.1 c.2
    · rw [if_neg c]
      exact fam_recCount_other d k hd hk h hv (by omega)
  rw [List.map_congr_left each]
  unfold fverts
  rw [sum_range_ite d (k * k) (d + 2 * k + 1)]
  have a1 : min (d + 2 * k + 1) (d + 1) - min (d + 2 * k + 1) 1 = d := by omega
  rw [a1]

end

end LNF.Irreducible
