module

public import LNF.Irreducible.RescanFamily
import LNF.Irreducible.SpaceRecords
import LNF.Irreducible.ForestInvariants

public section

/-! Record counts of the rescan family (`irred:prop:rescan`): before the insertion of `x → h` the
collapse has exactly `q` records (`(v, a, t_i)`), and after it `p + q` (the same `q` plus the new
`(h, v, u_j)`), in the actual collapse of the family configuration `rConf`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

@[expose] def rverts (P Q : Nat) : List Nat := List.range (4 + P + Q)

@[expose] def rO (P Q : Nat) : List Nat := (rverts P Q).reverse

theorem reach_last_pred {α : Type} {R : α → α → Prop} {a b : α} (r : Reach R a b) (ne : a ≠ b) :
    ∃ c, R c b := by
  cases r with
  | refl => exact absurd rfl ne
  | @tail c _ _ e => exact ⟨c, e⟩

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

include hP hQ in
theorem rf_anc_char (h u : Nat) :
    (rJungle P Q hP hQ).Anc h u ↔
      ((h = 0 ∧ u ≤ 3 + Q) ∨ (h = 1 ∧ 1 ≤ u ∧ u ≤ 3) ∨ (h = 2 ∧ 2 ≤ u ∧ u ≤ 3) ∨
       (h = 3 ∧ u = 3) ∨ (3 < h ∧ u = h)) := by
  rw [ancestor_iff_interval']
  show (rpre P Q (some h) ≤ rpre P Q (some u) ∧ rpost P Q (some u) ≤ rpost P Q (some h)) ↔ _
  simp only [rpre, rpost]
  splom

include hP hQ in
theorem rf_edgeIn (ins : Bool) (a b : Nat) (e : rE P Q ins a b) :
    a ∈ rverts P Q ∧ b ∈ rverts P Q := by
  unfold rverts
  simp only [List.mem_range]
  unfold rE at e
  omega

include hP hQ in
theorem rf_parentIn (ins : Bool) (y p : Nat) (_ : y ∈ rverts P Q)
    (h : (rConf P Q hP hQ ins).jungle.parent y = some p) : p ∈ rverts P Q :=
  (rf_edgeIn P Q hP hQ ins p y (rf_tree_edge P Q hP hQ ins p y h)).1

theorem rf_memO (v : Nat) : v ∈ rO P Q ↔ v ∈ rverts P Q := by
  unfold rO; simp

include hP hQ in
theorem rf_sort (ins : Bool) : (rO P Q).Pairwise
    (fun a b => (rConf P Q hP hQ ins).jungle.pre (some b) < (rConf P Q hP hQ ins).jungle.pre (some a)) := by
  unfold rO rverts
  rw [List.pairwise_reverse]
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range)
  intro a b ha hb lt
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  show rpre P Q (some a) < rpre P Q (some b)
  simp only [rpre]
  splom

include hP hQ in
/-- The record set of the family, before (`ins = false`) and after (`ins = true`) the insertion. -/
theorem rf_records (ins : Bool) (h e f : Nat) :
    Records (rE P Q ins) ((rJungle P Q hP hQ).Anc h) h f e ↔
      ((h = 1 ∧ e = 2 ∧ 4 ≤ f ∧ f ≤ 3 + Q) ∨
       (ins = true ∧ h = 0 ∧ e = 1 ∧ 4 + Q ≤ f ∧ f ≤ 3 + Q + P)) := by
  constructor
  · rintro ⟨⟨ah, rc⟩, ne, ed, nf⟩
    rw [rf_anc_char P Q hP hQ] at ah nf
    unfold rE at ed
    by_cases h0 : h = 0
    · subst h0
      have e1 : e = 1 ∧ 4 + Q ≤ f ∧ f ≤ 3 + Q + P := by omega
      right
      refine ⟨?_, rfl, e1⟩
      cases ins with
      | true => rfl
      | false =>
        obtain ⟨c, _, _, ec⟩ := reach_last_pred rc ne
        unfold rE at ec
        first | omega | (simp at ec <;> omega)
    · left
      omega
  · rintro (⟨rfl, rfl, a, b⟩ | ⟨rfl, rfl, rfl, a, b⟩)
    · refine ⟨⟨(rf_anc_char P Q hP hQ _ _).mpr (by omega), ?_⟩, by omega, ?_, ?_⟩
      · have s1 : inside (rE P Q ins) ((rJungle P Q hP hQ).Anc 1) 2 3 := by
          refine ⟨(rf_anc_char P Q hP hQ _ _).mpr (by omega), (rf_anc_char P Q hP hQ _ _).mpr (by omega), ?_⟩
          unfold rE; first | omega | (simp <;> omega)
        have s2 : inside (rE P Q ins) ((rJungle P Q hP hQ).Anc 1) 3 1 := by
          refine ⟨(rf_anc_char P Q hP hQ _ _).mpr (by omega), (rf_anc_char P Q hP hQ _ _).mpr (by omega), ?_⟩
          unfold rE; first | omega | (simp <;> omega)
        exact Reach.tail (reach_edge s1) s2
      · unfold rE; first | omega | (simp <;> omega)
      · intro an
        have := (rf_anc_char P Q hP hQ _ _).mp an
        omega
    · refine ⟨⟨(rf_anc_char P Q hP hQ _ _).mpr (by omega), ?_⟩, by omega, ?_, ?_⟩
      · have s1 : inside (rE P Q true) ((rJungle P Q hP hQ).Anc 0) 1 2 := by
          refine ⟨(rf_anc_char P Q hP hQ _ _).mpr (by omega), (rf_anc_char P Q hP hQ _ _).mpr (by omega), ?_⟩
          unfold rE; first | omega | (simp <;> omega)
        have s2 : inside (rE P Q true) ((rJungle P Q hP hQ).Anc 0) 2 3 := by
          refine ⟨(rf_anc_char P Q hP hQ _ _).mpr (by omega), (rf_anc_char P Q hP hQ _ _).mpr (by omega), ?_⟩
          unfold rE; first | omega | (simp <;> omega)
        have s3 : inside (rE P Q true) ((rJungle P Q hP hQ).Anc 0) 3 0 := by
          refine ⟨(rf_anc_char P Q hP hQ _ _).mpr (by omega), (rf_anc_char P Q hP hQ _ _).mpr (by omega), ?_⟩
          unfold rE; first | omega | (simp <;> omega)
        exact Reach.tail (Reach.tail (reach_edge s1) s2) s3
      · unfold rE; first | omega | (simp <;> omega)
      · intro an
        have := (rf_anc_char P Q hP hQ _ _).mp an
        omega

open Classical in
include hP hQ in
theorem rf_ent (ins : Bool) (h : Nat) (hv : h ∈ rverts P Q) (p : Nat × Nat) :
    p ∈ (KK (rConf P Q hP hQ ins) (rverts P Q) (rO P Q)).ent h ↔
      ((h = 1 ∧ p.2 = 2 ∧ 4 ≤ p.1 ∧ p.1 ≤ 3 + Q) ∨
       (ins = true ∧ h = 0 ∧ p.2 = 1 ∧ 4 + Q ≤ p.1 ∧ p.1 ≤ 3 + Q + P)) := by
  have gO : h ∈ rO P Q := (rf_memO P Q h).mpr hv
  have re := (records_exact (rConf P Q hP hQ ins) (rverts P Q) (rf_edgeIn P Q hP hQ ins)
    (rf_parentIn P Q hP hQ ins) (rf_memO P Q) (rf_sort P Q hP hQ ins) gO).1
  rw [re p.1 p.2]
  refine Iff.trans ⟨fun ⟨a, b, c, d⟩ => ⟨b, a, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨b, a, c, d⟩⟩
    (rf_records P Q hP hQ ins h p.2 p.1)

open Classical in
include hP hQ in
theorem rf_recCount (ins : Bool) (h : Nat) (hv : h ∈ rverts P Q) :
    recCount (KK (rConf P Q hP hQ ins) (rverts P Q) (rO P Q)) (rverts P Q) h =
      (if h = 1 then Q else 0) + (if ins = true ∧ h = 0 then P else 0) := by
  have hv' : h < 4 + P + Q := by simpa [rverts] using hv
  unfold recCount
  by_cases h1 : h = 1
  · subst h1
    have key : ∀ p : Nat × Nat, p ∈ (KK (rConf P Q hP hQ ins) (rverts P Q) (rO P Q)).ent 1 ↔
        (3 < p.1 ∧ p.1 ≤ 3 + Q) ∧ (1 < p.2 ∧ p.2 ≤ 2) := by
      intro p
      rw [rf_ent P Q hP hQ ins 1 hv p]
      constructor
      · rintro (⟨_, a, b, c⟩ | ⟨_, h, _⟩) <;> first | omega | (exfalso; omega)
      · rintro ⟨⟨a, b⟩, c, d⟩
        exact Or.inl ⟨rfl, by omega, by omega, by omega⟩
    have eq : (pairs (rverts P Q)).countP
        (fun p => decide (p ∈ (KK (rConf P Q hP hQ ins) (rverts P Q) (rO P Q)).ent 1)) =
        (pairs (rverts P Q)).countP
          (fun p => decide (3 < p.1 ∧ p.1 ≤ 3 + Q) && decide (1 < p.2 ∧ p.2 ≤ 2)) := by
      apply List.countP_congr
      intro p _
      simp only [decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
      simp only [Bool.decide_and, key]
    rw [eq]
    unfold pairs
    rw [countP_pairs_prod (fun x => decide (3 < x ∧ x ≤ 3 + Q)) (fun x => decide (1 < x ∧ x ≤ 2))]
    unfold rverts
    rw [countP_range_interval 3 (3 + Q), countP_range_interval 1 2]
    have a1 : min (4 + P + Q) (3 + Q + 1) - min (4 + P + Q) (3 + 1) = Q := by omega
    have a2 : min (4 + P + Q) (2 + 1) - min (4 + P + Q) (1 + 1) = 1 := by omega
    rw [a1, a2]
    simp
  · by_cases h0 : ins = true ∧ h = 0
    · obtain ⟨rfl, rfl⟩ := h0
      have key : ∀ p : Nat × Nat, p ∈ (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)).ent 0 ↔
          (3 + Q < p.1 ∧ p.1 ≤ 3 + Q + P) ∧ (0 < p.2 ∧ p.2 ≤ 1) := by
        intro p
        rw [rf_ent P Q hP hQ true 0 hv p]
        constructor
        · rintro (⟨h, _⟩ | ⟨_, _, a, b, c⟩) <;> first | omega | (exfalso; omega)
        · rintro ⟨⟨a, b⟩, c, d⟩
          exact Or.inr ⟨rfl, rfl, by omega, by omega, by omega⟩
      have eq : (pairs (rverts P Q)).countP
          (fun p => decide (p ∈ (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)).ent 0)) =
          (pairs (rverts P Q)).countP
            (fun p => decide (3 + Q < p.1 ∧ p.1 ≤ 3 + Q + P) && decide (0 < p.2 ∧ p.2 ≤ 1)) := by
        apply List.countP_congr
        intro p _
        simp only [decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
        simp only [Bool.decide_and, key]
      rw [eq]
      unfold pairs
      rw [countP_pairs_prod (fun x => decide (3 + Q < x ∧ x ≤ 3 + Q + P))
        (fun x => decide (0 < x ∧ x ≤ 1))]
      unfold rverts
      rw [countP_range_interval (3 + Q) (3 + Q + P), countP_range_interval 0 1]
      have a1 : min (4 + P + Q) (3 + Q + P + 1) - min (4 + P + Q) (3 + Q + 1) = P := by omega
      have a2 : min (4 + P + Q) (1 + 1) - min (4 + P + Q) (0 + 1) = 1 := by omega
      rw [a1, a2]
      simp
    · have z : (pairs (rverts P Q)).countP
          (fun p => decide (p ∈ (KK (rConf P Q hP hQ ins) (rverts P Q) (rO P Q)).ent h)) = 0 := by
        rw [List.countP_eq_zero]
        intro p _ m
        rcases (rf_ent P Q hP hQ ins h hv p).mp (of_decide_eq_true m) with ⟨a, _⟩ | ⟨i, b, _⟩
        · exact h1 a
        · exact h0 ⟨i, b⟩
      rw [z]
      simp [h1, h0]

theorem sum_range_two (a b : Nat) : ∀ N,
    ((List.range N).map fun h => (if h = 1 then a else 0) + (if h = 0 then b else 0)).sum =
      (if 1 < N then a else 0) + (if 0 < N then b else 0) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    splom

include hP hQ in
/-- **`R_before = q` and `R_after = p + q`** for the actual collapses of the rescan family. -/
theorem rf_recSize (ins : Bool) :
    recSize (KK (rConf P Q hP hQ ins) (rverts P Q) (rO P Q)) (rverts P Q) (rO P Q) =
      Q + (if ins = true then P else 0) := by
  unfold recSize rO
  rw [List.map_reverse, List.sum_reverse]
  have each : ∀ h ∈ rverts P Q,
      recCount (KK (rConf P Q hP hQ ins) (rverts P Q) (rverts P Q).reverse) (rverts P Q) h =
        (if h = 1 then Q else 0) + (if h = 0 then (if ins = true then P else 0) else 0) := by
    intro h hm
    have := rf_recCount P Q hP hQ ins h hm
    unfold rO at this
    rw [this]
    cases ins <;> simp
  rw [List.map_congr_left each]
  unfold rverts
  rw [sum_range_two Q (if ins = true then P else 0) (4 + P + Q)]
  rw [if_pos (by omega), if_pos (by omega)]

open Classical in
include hP hQ in
/-- The closure at `h` reads the external edges into `v`: there are exactly `p` of them. -/
theorem rf_reads :
    (rverts P Q).countP (fun u => decide (rE P Q true u 1 ∧ ¬ (rJungle P Q hP hQ).Anc 0 u)) = P := by
  have : (rverts P Q).countP (fun u => decide (rE P Q true u 1 ∧ ¬ (rJungle P Q hP hQ).Anc 0 u)) =
      (rverts P Q).countP (fun u => decide (3 + Q < u ∧ u ≤ 3 + Q + P)) := by
    apply List.countP_congr
    intro u _
    simp only [decide_eq_true_eq]
    rw [rf_anc_char P Q hP hQ]
    unfold rE
    constructor
    · rintro ⟨e, n⟩
      omega
    · intro h
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)))))), ?_⟩
      omega
  rw [this]
  unfold rverts
  rw [countP_range_interval (3 + Q) (3 + Q + P)]
  omega

open Classical in
include hP hQ in
/-- **Record examinations of the rescan family.**  Each of the `p` external reads `(u_j, v)` at the
closure of `h` calls `propagateIrreducible(h, v, u_j)`, whose inheritance step scans all records
stored at `v` (`q` of them in the pre-insertion collapse): `X_rec = p · q`, while
`R_before = q` and `R_after = p + q` (`rf_recSize`). -/
theorem rf_xrec :
    (rverts P Q).countP (fun u => decide (rE P Q true u 1 ∧ ¬ (rJungle P Q hP hQ).Anc 0 u)) *
        recCount (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)) (rverts P Q) 1 = P * Q := by
  rw [rf_reads P Q hP hQ, rf_recCount P Q hP hQ false 1 (by simp [rverts]; omega)]
  simp

end

end LNF.Irreducible
