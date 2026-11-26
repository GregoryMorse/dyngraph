module

public import LNF.Reducible.DfsDeletionWalkTree

public section

/-! Exit cover of the oracle walk (`DFS_DELETION_PROOF.md` Theorem A, cases `C -> C` and `P -> C`): when a
    vertex exits, every `C`-successor it examines (graph successors for blocks, the group for walk
    calls) has already been entered.  Proved by induction over the walk with the global prefix `A` of
    earlier events as a parameter; the marked list `M` of a call only holds vertices entered in `A`.
    Blocks need enough fuel: more than the number of unmarked `C`-vertices. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- `e1` occurs before `e2` in `L` -/
@[expose] def Before {α : Type _} (L : List α) (e1 e2 : α) : Prop := ∃ L1 L2, L = L1 ++ e2 :: L2 ∧ e1 ∈ L1

theorem before_left {α : Type _} (X L : List α) (e1 e2 : α) (h : Before L e1 e2) : Before (X ++ L) e1 e2 := by
  obtain ⟨L1, L2, rfl, hm⟩ := h
  exact ⟨X ++ L1, L2, by simp, List.mem_append_right _ hm⟩

theorem before_right {α : Type _} (L R : List α) (e1 e2 : α) (h : Before L e1 e2) : Before (L ++ R) e1 e2 := by
  obtain ⟨L1, L2, rfl, hm⟩ := h
  exact ⟨L1, L2 ++ R, by simp, hm⟩

theorem before_of_mem {α : Type _} (A E : List α) (e1 e2 : α) (h1 : e1 ∈ A) (h2 : e2 ∈ E) :
    Before (A ++ E) e1 e2 := by
  obtain ⟨E1, E2, rfl⟩ := List.append_of_mem h2
  exact ⟨A ++ E1, E2, by simp, List.mem_append_left _ h1⟩

/-- number of unmarked `C`-vertices -/
@[expose] def unmarked (I : WIn W) (M : List W) : Nat := (I.cl.filter (fun z => decide (z ∉ M))).length

theorem filter_len_le {α : Type _} (p q : α → Bool) : ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
    (l.filter p).length ≤ (l.filter q).length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro h
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x <;> cases hq : q x <;> simp [List.filter_cons, hp, hq] <;> try omega
    have := h x List.mem_cons_self hp
    rw [hq] at this; exact absurd this (by simp)

theorem filter_len_lt {α : Type _} (p q : α → Bool) : ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
    (∃ x ∈ l, q x = true ∧ p x = false) → (l.filter p).length < (l.filter q).length := by
  intro l
  induction l with
  | nil => intro _ h; obtain ⟨x, hx, _⟩ := h; simp at hx
  | cons y l ih =>
    intro h hex
    obtain ⟨x, hx, hqx, hpx⟩ := hex
    have hle := filter_len_le p q l (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.mp hx with e | e
    · subst e
      simp [List.filter_cons, hpx, hqx]; omega
    · have hlt := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) ⟨x, e, hqx, hpx⟩
      cases hp : p y <;> cases hq : q y <;> simp [List.filter_cons, hp, hq] <;> try omega
      have := h y List.mem_cons_self hp
      rw [hq] at this; exact absurd this (by simp)

theorem unmarked_mono (I : WIn W) (M M' : List W) (h : ∀ z, z ∈ M → z ∈ M') : unmarked I M' ≤ unmarked I M := by
  unfold unmarked
  apply filter_len_le
  intro z _ hz
  simp only [decide_eq_true_eq] at hz ⊢
  exact fun m => hz (h z m)

theorem unmarked_cons_lt (I : WIn W) (M : List W) (z : W) (hz : z ∈ I.cl) (hzM : z ∉ M) :
    unmarked I (z :: M) < unmarked I M := by
  unfold unmarked
  apply filter_len_lt
  · intro w _ hw
    simp only [decide_eq_true_eq, List.mem_cons, not_or] at hw ⊢
    exact hw.2
  · exact ⟨z, hz, by simp [hzM], by simp⟩

/-- `C`-exit cover of a list of events (with the global prefix `A`) -/
@[expose] def CoverC (c : Cfg W) (I : WIn W) (A E : List (W × Bool)) : Prop :=
  ∀ u, (u, true) ∈ E → inCW I u = true → ∀ v ∈ c.gsucc u, inCW I v = true → Before (A ++ E) (v, false) (u, true)

theorem coverC_nil (c : Cfg W) (I : WIn W) (A : List (W × Bool)) : CoverC c I A [] := by
  intro u hu; simp at hu

theorem coverC_seq (c : Cfg W) (I : WIn W) (A E1 E2 : List (W × Bool)) (h1 : CoverC c I A E1)
    (h2 : CoverC c I (A ++ E1) E2) : CoverC c I A (E1 ++ E2) := by
  intro u hu hC v hv hvC
  rcases List.mem_append.mp hu with h | h
  · rw [← List.append_assoc]; exact before_right _ _ _ _ (h1 u h hC v hv hvC)
  · rw [← List.append_assoc]; exact h2 u h hC v hv hvC

/-- blocks: exit cover, every unmarked `C`-element of the loop list ends up marked, marks stay in the
    prefix (given enough fuel) -/
theorem blockW_cover (c : Cfg W) (I : WIn W) :
    ∀ (n : Nat) (z : W) (M : List W) (A : List (W × Bool)), inCW I z = true → z ∉ M → unmarked I M ≤ n →
      (∀ w ∈ M, (w, false) ∈ A) →
      CoverC c I A (blockW c (inCW I) n z M).1 ∧ z ∈ (blockW c (inCW I) n z M).2 := by
  intro n
  induction n with
  | zero =>
    intro z M A hz hzM hf _
    have := unmarked_cons_lt I M z ((inCW_iff2 I z).mp hz) hzM
    omega
  | succ n ih =>
    intro z M A hz hzM hf hA
    -- the loop over `gsucc z`, started on `z :: M` with prefix `A ++ [(z,false)]`
    have loop : ∀ (l : List W) (M' : List W) (A' : List (W × Bool)), (∀ w ∈ M', (w, false) ∈ A') →
        unmarked I M' ≤ n →
        CoverC c I A' (blkL (inCW I) (blockW c (inCW I) n) l M').1 ∧
          (∀ v ∈ l, inCW I v = true → v ∈ (blkL (inCW I) (blockW c (inCW I) n) l M').2) := by
      intro l
      induction l with
      | nil => intro M' A' _ _; exact ⟨coverC_nil c I A', fun v hv => by simp at hv⟩
      | cons v l ihl =>
        intro M' A' hA' hf'
        unfold blkL
        split
        · rename_i hc
          obtain ⟨hcov1, hmark1⟩ := ih v M' A' hc.1 hc.2 hf' hA'
          have hok := blockW_markOK c (inCW I) n v M' hc.1 hc.2
          have hA2 : ∀ w ∈ (blockW c (inCW I) n v M').2, (w, false) ∈ A' ++ (blockW c (inCW I) n v M').1 := by
            intro w hw
            rcases (hok.marks w).mp hw with h | h
            · exact List.mem_append_left _ (hA' w h)
            · exact List.mem_append_right _ h
          have hf2 : unmarked I (blockW c (inCW I) n v M').2 ≤ n :=
            Nat.le_trans (unmarked_mono I _ _ (fun w hw => (hok.marks w).mpr (Or.inl hw))) hf'
          obtain ⟨hcov2, hmark2⟩ := ihl _ _ hA2 hf2
          refine ⟨coverC_seq c I A' _ _ hcov1 hcov2, ?_⟩
          intro w hw hwC
          rcases List.mem_cons.mp hw with e | e
          · subst e
            exact blkL_mono (inCW I) (blockW c (inCW I) n) (blockW_mono c (inCW I) n) l _ w hmark1
          · exact hmark2 w e hwC
        · rename_i hc
          obtain ⟨hcov, hmark⟩ := ihl M' A' hA' hf'
          refine ⟨hcov, ?_⟩
          intro w hw hwC
          rcases List.mem_cons.mp hw with e | e
          · subst e
            have hm : w ∈ M' := by
              by_cases hm : w ∈ M'
              · exact hm
              · exact absurd ⟨hwC, hm⟩ hc
            exact blkL_mono (inCW I) (blockW c (inCW I) n) (blockW_mono c (inCW I) n) l M' w hm
          · exact hmark w e hwC
    have hA0 : ∀ w ∈ z :: M, (w, false) ∈ A ++ [(z, false)] := by
      intro w hw
      rcases List.mem_cons.mp hw with e | e
      · subst e; simp
      · exact List.mem_append_left _ (hA w e)
    have hf0 : unmarked I (z :: M) ≤ n := by
      have := unmarked_cons_lt I M z ((inCW_iff2 I z).mp hz) hzM; omega
    obtain ⟨hcov, hmark⟩ := loop (c.gsucc z) (z :: M) (A ++ [(z, false)]) hA0 hf0
    have hok := blkL_markOK (inCW I) (blockW c (inCW I) n)
      (fun v M hv hvM => blockW_markOK c (inCW I) n v M hv hvM) (c.gsucc z) (z :: M)
    refine ⟨?_, blockW_marks c (inCW I) n z M⟩
    simp only [blockW]
    intro u hu huC v hv hvC
    have e1 : A ++ (z, false) :: ((blkL (inCW I) (blockW c (inCW I) n) (c.gsucc z) (z :: M)).1 ++ [(z, true)]) =
        (A ++ [(z, false)] ++ (blkL (inCW I) (blockW c (inCW I) n) (c.gsucc z) (z :: M)).1) ++ [(z, true)] := by simp
    rw [e1]
    rcases (mem_ev_true z u _).mp hu with h | h
    · have hvz : v ∈ c.gsucc z := h ▸ hv
      rw [h]
      apply before_of_mem
      · have hm := hmark v hvz hvC
        rcases (hok.marks v).mp hm with h' | h'
        · exact List.mem_append_left _ (hA0 v h')
        · exact List.mem_append_right _ h'
      · simp
    · exact before_right _ _ _ _ (hcov u h huC v hv hvC)

theorem unmarked_le_len (I : WIn W) (M : List W) : unmarked I M ≤ I.cl.length := by
  unfold unmarked; exact List.length_filter_le _ _

/-- the graph-search loop over blocks: exit cover, and every `C`-element of the list ends up marked -/
theorem blkL_cover (c : Cfg W) (I : WIn W) (n : Nat) :
    ∀ (l M' : List W) (A' : List (W × Bool)), (∀ w ∈ M', (w, false) ∈ A') → unmarked I M' ≤ n →
      CoverC c I A' (blkL (inCW I) (blockW c (inCW I) n) l M').1 ∧
        (∀ v ∈ l, inCW I v = true → v ∈ (blkL (inCW I) (blockW c (inCW I) n) l M').2) := by
  intro l
  induction l with
  | nil => intro M' A' _ _; exact ⟨coverC_nil c I A', fun v hv => by simp at hv⟩
  | cons v l ihl =>
    intro M' A' hA' hf'
    unfold blkL
    split
    · rename_i hc
      obtain ⟨hcov1, hmark1⟩ := blockW_cover c I n v M' A' hc.1 hc.2 hf' hA'
      have hok := blockW_markOK c (inCW I) n v M' hc.1 hc.2
      have hA2 : ∀ w ∈ (blockW c (inCW I) n v M').2, (w, false) ∈ A' ++ (blockW c (inCW I) n v M').1 := by
        intro w hw
        rcases (hok.marks w).mp hw with h | h
        · exact List.mem_append_left _ (hA' w h)
        · exact List.mem_append_right _ h
      have hf2 : unmarked I (blockW c (inCW I) n v M').2 ≤ n :=
        Nat.le_trans (unmarked_mono I _ _ (fun w hw => (hok.marks w).mpr (Or.inl hw))) hf'
      obtain ⟨hcov2, hmark2⟩ := ihl _ _ hA2 hf2
      refine ⟨coverC_seq c I A' _ _ hcov1 hcov2, ?_⟩
      intro w hw hwC
      rcases List.mem_cons.mp hw with e | e
      · rw [e]
        exact blkL_mono (inCW I) (blockW c (inCW I) n) (blockW_mono c (inCW I) n) l _ v hmark1
      · exact hmark2 w e hwC
    · rename_i hc
      obtain ⟨hcov, hmark⟩ := ihl M' A' hA' hf'
      refine ⟨hcov, ?_⟩
      intro w hw hwC
      rcases List.mem_cons.mp hw with e | e
      · have hm : w ∈ M' := by
          by_cases hm : w ∈ M'
          · exact hm
          · rw [e] at hwC hm; exact absurd ⟨hwC, hm⟩ hc
        exact blkL_mono (inCW I) (blockW c (inCW I) n) (blockW_mono c (inCW I) n) l M' w hm
      · exact hmark w e hwC

/-- `P`-exit cover: a non-`C` vertex exits only after its whole group is entered -/
@[expose] def CoverP (c : Cfg W) (I : WIn W) (A E : List (W × Bool)) : Prop :=
  ∀ u, (u, true) ∈ E → inCW I u = false → ∀ v ∈ grpOf c I u, Before (A ++ E) (v, false) (u, true)

theorem coverP_seq (c : Cfg W) (I : WIn W) (A E1 E2 : List (W × Bool)) (h1 : CoverP c I A E1)
    (h2 : CoverP c I (A ++ E1) E2) : CoverP c I A (E1 ++ E2) := by
  intro u hu hC v hv
  rcases List.mem_append.mp hu with h | h
  · rw [← List.append_assoc]; exact before_right _ _ _ _ (h1 u h hC v hv)
  · rw [← List.append_assoc]; exact h2 u h hC v hv

theorem coverP_blkL (c : Cfg W) (I : WIn W) (nb : Nat) (l M : List W) (A : List (W × Bool)) :
    CoverP c I A (blkL (inCW I) (blockW c (inCW I) nb) l M).1 := by
  intro u hu hC
  have := blkL_events c (inCW I) nb l M (u, true) hu
  simp only at this
  rw [hC] at this; exact absurd this (by simp)

theorem grpOf_inC (c : Cfg W) (I : WIn W) (q v : W) (h : v ∈ grpOf c I q) : inCW I v = true := by
  unfold grpOf at h
  exact (inCW_iff2 I v).mpr (List.mem_filter.mp h).1

/-- a children loop of the walk over non-`C` kids, given the per-call covers -/
theorem seqL_cover (c : Cfg W) (I : WIn W) (H : WHyp c I) (nb n : Nat)
    (ih : ∀ (q : W) (M : List W) (A : List (W × Bool)), inCW I q = false → (∀ w ∈ M, (w, false) ∈ A) →
      CoverC c I A (walkW c I nb n q M).1 ∧ CoverP c I A (walkW c I nb n q M).1) :
    ∀ (l : List W), (∀ k ∈ l, inCW I k = false) → ∀ (M' : List W) (A' : List (W × Bool)),
      (∀ w ∈ M', (w, false) ∈ A') →
      CoverC c I A' (seqL (walkW c I nb n) l M').1 ∧ CoverP c I A' (seqL (walkW c I nb n) l M').1 ∧
        (∀ w ∈ (seqL (walkW c I nb n) l M').2, (w, false) ∈ A' ++ (seqL (walkW c I nb n) l M').1) := by
  intro l
  induction l with
  | nil =>
    intro _ M' A' hA'
    refine ⟨coverC_nil c I A', fun u hu => by simp [seqL] at hu, fun w hw => ?_⟩
    simp only [seqL, List.append_nil] at hw ⊢
    exact hA' w hw
  | cons v l ihl =>
    intro hl M' A' hA'
    have hv := hl v List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih v M' A' hv hA'
    have hok := walkW_markC c I H nb n v M' hv
    have hA2 : ∀ w ∈ (walkW c I nb n v M').2, (w, false) ∈ A' ++ (walkW c I nb n v M').1 := by
      intro w hw
      rcases (hok.marks w).mp hw with h | h
      · exact List.mem_append_left _ (hA' w h)
      · exact List.mem_append_right _ (List.mem_filter.mp h).1
    obtain ⟨h3, h4, h5⟩ := ihl (fun k hk => hl k (List.mem_cons_of_mem _ hk)) _ _ hA2
    refine ⟨coverC_seq c I A' _ _ h1 h3, coverP_seq c I A' _ _ h2 h4, ?_⟩
    intro w hw
    have := h5 w hw
    simp only [seqL]
    rw [← List.append_assoc]; exact this

/-- walk calls: both exit covers, with the global prefix `A` (blocks need fuel `cl.length ≤ nb`) -/
theorem walkW_cover (c : Cfg W) (I : WIn W) (H : WHyp c I) (nb : Nat) (hnb : I.cl.length ≤ nb) :
    ∀ (n : Nat) (q : W) (M : List W) (A : List (W × Bool)), inCW I q = false →
      (∀ w ∈ M, (w, false) ∈ A) →
      CoverC c I A (walkW c I nb n q M).1 ∧ CoverP c I A (walkW c I nb n q M).1 := by
  intro n
  induction n with
  | zero => intro q M A _ _; exact ⟨coverC_nil c I A, fun u hu => by simp [walkW] at hu⟩
  | succ n ih =>
    intro q M A hq hA
    have hseq := seqL_cover c I H nb n ih
    have hkb : ∀ k ∈ kidsBefore c I q, inCW I k = false := by
      intro k hk
      have hk' := (List.mem_filter.mp hk).1
      have := List.mem_filter.mp hk'
      exact kid_notC c I H q hq k this.1 (by simpa using this.2)
    have hka : ∀ k ∈ kidsAfter c I q, inCW I k = false := by
      intro k hk
      have hk' := (List.mem_filter.mp hk).1
      have := List.mem_filter.mp hk'
      exact kid_notC c I H q hq k this.1 (by simpa using this.2)
    have hA1 : ∀ w ∈ M, (w, false) ∈ A ++ [(q, false)] := fun w hw => List.mem_append_left _ (hA w hw)
    obtain ⟨c1, p1, m1⟩ := hseq _ hkb M (A ++ [(q, false)]) hA1
    generalize hr1 : seqL (walkW c I nb n) (kidsBefore c I q) M = r1 at c1 p1 m1
    obtain ⟨c2, g2⟩ := blkL_cover c I nb (grpOf c I q) r1.2 (A ++ [(q, false)] ++ r1.1) m1
      (Nat.le_trans (unmarked_le_len I _) hnb)
    have hok2 := blkL_markOK (inCW I) (blockW c (inCW I) nb)
      (fun v M hv hvM => blockW_markOK c (inCW I) nb v M hv hvM) (grpOf c I q) r1.2
    generalize hr2 : blkL (inCW I) (blockW c (inCW I) nb) (grpOf c I q) r1.2 = r2 at c2 g2 hok2
    have hA3 : ∀ w ∈ r2.2, (w, false) ∈ A ++ [(q, false)] ++ r1.1 ++ r2.1 := by
      intro w hw
      rcases (hok2.marks w).mp hw with h | h
      · exact List.mem_append_left _ (m1 w h)
      · exact List.mem_append_right _ h
    obtain ⟨c3, p3, _⟩ := hseq _ hka r2.2 _ hA3
    generalize hr3 : seqL (walkW c I nb n) (kidsAfter c I q) r2.2 = r3 at c3 p3
    have hEc : (walkW c I nb (n + 1) q M).1 = [(q, false)] ++ (r1.1 ++ (r2.1 ++ (r3.1 ++ [(q, true)]))) := by
      simp only [walkW]; rw [hr1, hr2, hr3]; simp
    have tail : CoverC c I (A ++ [(q, false)] ++ r1.1 ++ r2.1 ++ r3.1) [(q, true)] := by
      intro u hu hC; simp at hu; rw [hu, hq] at hC; exact absurd hC (by simp)
    have h0 : CoverC c I A [(q, false)] := by intro u hu; simp at hu
    have h0p : CoverP c I A [(q, false)] := by intro u hu; simp at hu
    have p2 : CoverP c I (A ++ [(q, false)] ++ r1.1) r2.1 := by
      rw [← hr2]; exact coverP_blkL c I nb _ _ _
    have tailP : CoverP c I (A ++ [(q, false)] ++ r1.1 ++ r2.1 ++ r3.1) [(q, true)] := by
      intro u hu _ v hv
      simp at hu
      rw [hu] at hv ⊢
      have hm := g2 v hv (grpOf_inC c I q v hv)
      have hpre : (v, false) ∈ A ++ [(q, false)] ++ r1.1 ++ r2.1 := by
        rcases (hok2.marks v).mp hm with h | h
        · exact List.mem_append_left _ (m1 v h)
        · exact List.mem_append_right _ h
      exact before_of_mem _ _ _ _ (List.mem_append_left _ hpre) (by simp)
    refine ⟨?_, ?_⟩
    · rw [hEc]
      exact coverC_seq c I A _ _ h0 (coverC_seq c I _ _ _ c1 (coverC_seq c I _ _ _ c2
        (coverC_seq c I _ _ _ c3 tail)))
    · rw [hEc]
      exact coverP_seq c I A _ _ h0p (coverP_seq c I _ _ _ p1 (coverP_seq c I _ _ _ p2
        (coverP_seq c I _ _ _ p3 tailP)))

end LNF.Reducible.DfsDel
