module

public import Dom.Inc.PiggyBank

/-! `compute_idf`: progress, termination, correctness and cost (round D05, part 2).

* `terminal_empty` -- a state with no step has an empty frontier and an empty bank (a nonempty bank always
  offers a node of maximal level);
* `final` -- at such a state `IdfA y w ↔ (w = y ∨ idf w)`: the algorithm returns exactly `IDF({y})`
  (`final_iff`);
* `mu_step`, `run_mu`, `steps_le` -- every step decreases the measure `|bank| + |frontier ∪ unvisited| +
  |not in idf|`, so a run has at most `3 n` steps; `exists_terminal` -- every state has a terminal
  continuation;
* `work_le` -- the work `Σ_t (scans t + pops t)(1 + wt t)` of a run is at most `Σ_t 2 (1 + wt t)`. -/

namespace Dom

namespace PB

public section

variable {n : Nat}

open Classical in
/-- The number of vertices satisfying a predicate. -/
@[expose] noncomputable def cnt (P : Fin n → Prop) : Nat :=
  (List.finRange n).countP (fun i => decide (P i))

open Classical in
theorem cnt_mono {P Q : Fin n → Prop} (h : ∀ i, P i → Q i) : cnt P ≤ cnt Q := by
  unfold cnt
  apply List.countP_mono_left
  intro i _ hi
  simp only [decide_eq_true_eq] at hi ⊢
  exact h i hi

open Classical in
theorem cnt_lt {P Q : Fin n → Prop} (h : ∀ i, P i → Q i) (x : Fin n) (hq : Q x) (hp : ¬ P x) :
    cnt P < cnt Q := by
  unfold cnt
  exact countP_lt_of_ssub (List.finRange n) P Q h x (List.mem_finRange x) hq hp

open Classical in
theorem cnt_congr {P Q : Fin n → Prop} (h : ∀ i, P i ↔ Q i) : cnt P = cnt Q := by
  unfold cnt
  apply List.countP_congr
  intro i _
  have := h i
  simp [this]

theorem countP_or_le_b {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun a => p a || q a) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

theorem countP_or_eq_b {α : Type} (l : List α) (p q : α → Bool)
    (hd : ∀ a ∈ l, ¬ (p a = true ∧ q a = true)) :
    l.countP (fun a => p a || q a) = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun b hb => hd b (List.mem_cons_of_mem a hb))
    have hda := hd a List.mem_cons_self
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at hda ⊢ <;> omega

open Classical in
theorem cnt_or_bool (P Q : Fin n → Prop) :
    cnt (fun i => P i ∨ Q i) = (List.finRange n).countP (fun i => decide (P i) || decide (Q i)) := by
  unfold cnt
  apply List.countP_congr
  intro i _
  simp

open Classical in
theorem cnt_or_le (P Q : Fin n → Prop) : cnt (fun i => P i ∨ Q i) ≤ cnt P + cnt Q := by
  rw [cnt_or_bool]
  exact countP_or_le_b _ _ _

open Classical in
theorem cnt_or_eq (P Q : Fin n → Prop) (hd : ∀ i, ¬ (P i ∧ Q i)) :
    cnt (fun i => P i ∨ Q i) = cnt P + cnt Q := by
  rw [cnt_or_bool]
  apply countP_or_eq_b
  intro i _ ⟨h1, h2⟩
  exact hd i ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩

open Classical in
theorem cnt_le (P : Fin n → Prop) : cnt P ≤ n := by
  unfold cnt
  have := List.countP_le_length (l := List.finRange n) (p := fun i => decide (P i))
  simpa using this

theorem exists_max (lv : Fin n → Nat) (P : Fin n → Prop) (h : ∃ b, P b) :
    ∃ a, P a ∧ ∀ b, P b → lv b ≤ lv a := by
  have gen : ∀ l : List (Fin n), (∃ b, b ∈ l ∧ P b) →
      ∃ a, a ∈ l ∧ P a ∧ ∀ b, b ∈ l → P b → lv b ≤ lv a := by
    intro l
    induction l with
    | nil => rintro ⟨b, hb, _⟩; cases hb
    | cons x l ih =>
      rintro ⟨b, hb, hPb⟩
      by_cases hl : ∃ b, b ∈ l ∧ P b
      · obtain ⟨a, ha, hPa, hmax⟩ := ih hl
        by_cases hxa : P x ∧ lv a < lv x
        · refine ⟨x, List.mem_cons_self, hxa.1, fun c hc hPc => ?_⟩
          rcases List.mem_cons.mp hc with h1 | hc'
          · rw [h1]; exact Nat.le_refl _
          · have := hmax c hc' hPc
            omega
        · refine ⟨a, List.mem_cons_of_mem x ha, hPa, fun c hc hPc => ?_⟩
          rcases List.mem_cons.mp hc with h1 | hc'
          · rw [h1] at hPc ⊢
            by_cases hlt : lv a < lv x
            · exact absurd ⟨hPc, hlt⟩ hxa
            · omega
          · exact hmax c hc' hPc
      · have hbx : b = x := by
          rcases List.mem_cons.mp hb with h1 | h1
          · exact h1
          · exact absurd ⟨b, h1, hPb⟩ hl
        subst hbx
        refine ⟨b, List.mem_cons_self, hPb, fun c hc hPc => ?_⟩
        rcases List.mem_cons.mp hc with h1 | hc'
        · rw [h1]; exact Nat.le_refl _
        · exact absurd ⟨c, hc', hPc⟩ hl
  obtain ⟨b, hb⟩ := h
  obtain ⟨a, _, hPa, hmax⟩ := gen (List.finRange n) ⟨b, List.mem_finRange b, hb⟩
  exact ⟨a, hPa, fun c hPc => hmax c (List.mem_finRange c) hPc⟩

variable {Ch Jx : Fin n → Fin n → Prop} {lv : Fin n → Nat} {y : Fin n}

open Classical in
theorem exists_scan (s : St n) (t : Fin n) (ht : s.scn t) : ∃ s', Step Ch Jx lv y s s' := by
  refine ⟨{ idf := fun w => s.idf w ∨ (Jx t w ∧ lv w ≤ s.cur),
            bank := fun w => s.bank w ∨ (Jx t w ∧ lv w ≤ s.cur ∧ ¬ s.idf w ∧ w ≠ y),
            scn := fun c => (s.scn c ∧ c ≠ t) ∨ (Ch t c ∧ s.vis c = none),
            vis := fun c => if Ch t c ∧ s.vis c = none then some s.cur else s.vis c,
            cur := s.cur, rt := s.rt, pp := s.pp,
            cs := fun c => if c = t then s.cs c + 1 else s.cs c, ps := s.ps }, ?_⟩
  refine Step.scan t ht (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) ?_ ?_ rfl rfl
    (fun _ => Iff.rfl) ?_ ?_ (fun _ => rfl)
  · intro c hk; exact if_pos hk
  · intro c hk; exact if_neg hk
  · exact if_pos rfl
  · intro c hc; exact if_neg hc

open Classical in
theorem exists_pop (s : St n) (hs : ∀ t, ¬ s.scn t) (hb : ∃ b, s.bank b) :
    ∃ s', Step Ch Jx lv y s s' := by
  obtain ⟨a, ha, hmax⟩ := exists_max lv s.bank hb
  refine ⟨{ idf := s.idf, bank := fun b => s.bank b ∧ b ≠ a,
            scn := fun t => t = a ∧ s.vis a = none,
            vis := fun t => if t = a ∧ s.vis a = none then some (lv a) else s.vis t,
            cur := lv a, rt := a, pp := fun b => s.pp b ∨ b = a, cs := s.cs,
            ps := fun c => if c = a then s.ps c + 1 else s.ps c }, ?_⟩
  refine Step.pop a ha hmax hs (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) ?_ ?_ rfl rfl
    (fun _ => Iff.rfl) (fun _ => rfl) ?_ ?_
  · intro h; exact if_pos ⟨rfl, h⟩
  · intro t ht; exact if_neg ht
  · exact if_pos rfl
  · intro c hc; exact if_neg hc

theorem terminal_empty {s : St n} (hterm : ¬ ∃ s', Step Ch Jx lv y s s') :
    (∀ t, ¬ s.scn t) ∧ (∀ b, ¬ s.bank b) := by
  have hs : ∀ t, ¬ s.scn t := fun t ht => hterm (exists_scan s t ht)
  exact ⟨hs, fun b hb => hterm (exists_pop s hs ⟨b, hb⟩)⟩

/-- **Completeness at a terminal state.** -/
theorem final {s : St n} (I : Inv Ch Jx lv y s) (hterm : ¬ ∃ s', Step Ch Jx lv y s s') :
    ∀ w, IdfA Ch Jx lv y w → (w = y ∨ s.idf w) := by
  obtain ⟨hs, hb⟩ := terminal_empty hterm
  intro w hw
  induction hw with
  | base => exact Or.inl rfl
  | @step a w0 hIa hdf ih =>
    have hpa : s.pp a := by
      rcases I.k1 a ih.symm with h | h
      · exact h
      · exact absurd h (hb a)
    obtain ⟨t, hsub, hj, hl⟩ := hdf
    have cov : ∃ L, lv a ≤ L ∧ s.vis t = some L := by
      by_cases e : a = s.rt
      · subst e; exact cov_rt I hs hpa t hsub
      · exact I.cc a hpa e t hsub
    obtain ⟨L, hL, hv⟩ := cov
    exact Or.inr (I.v1 t L hv (hs t) w0 hj (by omega))

/-- **`compute_idf` returns `IDF({y})`:** at a terminal state `idf ∪ {y} = {y} ∪ IDF({y})`. -/
theorem final_iff {s : St n} (I : Inv Ch Jx lv y s) (hterm : ¬ ∃ s', Step Ch Jx lv y s s') (w : Fin n) :
    IdfA Ch Jx lv y w ↔ (w = y ∨ s.idf w) := by
  constructor
  · exact final I hterm w
  · rintro (h | h)
    · rw [h]; exact IdfA.base
    · exact I.snd w h

/-- The termination measure. -/
@[expose] noncomputable def mu (s : St n) : Nat :=
  cnt s.bank + cnt (fun c => s.scn c ∨ s.vis c = none) + cnt (fun c => ¬ s.idf c)

theorem mu_step {s s' : St n} (I : Inv Ch Jx lv y s) (h : Step Ch Jx lv y s s') : mu s' < mu s := by
  unfold mu
  cases h with
  | pop a hb hmax hs hidf hbank hscn hvis1 hvis2 hcur hrt hpp hcs hps1 hps2 =>
    have h1 : cnt s'.bank < cnt s.bank :=
      cnt_lt (fun b hb' => ((hbank b).mp hb').1) a hb (fun h' => ((hbank a).mp h').2 rfl)
    have h2 : cnt (fun c => s'.scn c ∨ s'.vis c = none) ≤ cnt (fun c => s.scn c ∨ s.vis c = none) := by
      apply cnt_mono
      intro c hc
      rcases hc with hc | hc
      · obtain ⟨e, hf⟩ := (hscn c).mp hc
        exact Or.inr (by rw [e]; exact hf)
      · by_cases hf : c = a ∧ s.vis a = none
        · obtain ⟨e, hf2⟩ := hf
          rw [e, hvis1 hf2] at hc
          cases hc
        · rw [hvis2 c hf] at hc
          exact Or.inr hc
    have h3 : cnt (fun c => ¬ s'.idf c) ≤ cnt (fun c => ¬ s.idf c) :=
      cnt_mono (fun c hc h' => hc ((hidf c).mpr h'))
    omega
  | scan t ht hidf hbank hscn hvis1 hvis2 hcur hrt hpp hcs1 hcs2 hps =>
    have hvt : s.vis t = some s.cur := I.v4 t ht
    have hsub : ∀ c, (s'.scn c ∨ s'.vis c = none) → (s.scn c ∨ s.vis c = none) := by
      intro c hc
      rcases hc with hc | hc
      · rcases (hscn c).mp hc with ⟨h, _⟩ | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      · by_cases hk : Ch t c ∧ s.vis c = none
        · exact Or.inr hk.2
        · rw [hvis2 c hk] at hc
          exact Or.inr hc
    have hP : cnt (fun c => s'.scn c ∨ s'.vis c = none) < cnt (fun c => s.scn c ∨ s.vis c = none) := by
      refine cnt_lt hsub t (Or.inl ht) ?_
      rintro (h' | h')
      · rcases (hscn t).mp h' with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2 rfl
        · rw [hvt] at h2; cases h2
      · have hnk : ¬ (Ch t t ∧ s.vis t = none) := fun hk => by rw [hvt] at hk; cases hk.2
        rw [hvis2 t hnk, hvt] at h'
        cases h'
    let N : Fin n → Prop := fun w => ¬ s.idf w ∧ Jx t w ∧ lv w ≤ s.cur
    have hb : cnt s'.bank ≤ cnt s.bank + cnt N := by
      have : cnt s'.bank ≤ cnt (fun w => s.bank w ∨ N w) := by
        apply cnt_mono
        intro w hw
        rcases (hbank w).mp hw with h | ⟨hj, hl, hni, _⟩
        · exact Or.inl h
        · exact Or.inr ⟨hni, hj, hl⟩
      exact Nat.le_trans this (cnt_or_le _ _)
    have hi : cnt (fun c => ¬ s.idf c) = cnt (fun c => ¬ s'.idf c) + cnt N := by
      rw [← cnt_or_eq (fun c => ¬ s'.idf c) N]
      · apply cnt_congr
        intro w
        constructor
        · intro hni
          by_cases h' : s'.idf w
          · rcases (hidf w).mp h' with h | ⟨hj, hl⟩
            · exact absurd h hni
            · exact Or.inr ⟨hni, hj, hl⟩
          · exact Or.inl h'
        · rintro (h | ⟨hni, _, _⟩)
          · exact fun hh => h ((hidf w).mpr (Or.inl hh))
          · exact hni
      · intro w ⟨h1, h2, h3, h4⟩
        exact h1 ((hidf w).mpr (Or.inr ⟨h3, h4⟩))
    omega

/-- A run decreases the measure by at least its length. -/
theorem run_mu {s s' : St n} {k : Nat} (r : Run Ch Jx lv y s s' k) :
    Inv Ch Jx lv y s → k + mu s' ≤ mu s := by
  induction r with
  | refl => intro _; omega
  | step h r ih =>
    intro I
    have := ih (inv_step I h)
    have := mu_step I h
    omega

/-- Every state has a terminal continuation. -/
theorem exists_terminal (s : St n) (I : Inv Ch Jx lv y s) :
    ∃ k s', Run Ch Jx lv y s s' k ∧ ¬ ∃ s'', Step Ch Jx lv y s' s'' := by
  have main : ∀ m, ∀ s : St n, mu s = m → Inv Ch Jx lv y s →
      ∃ k s', Run Ch Jx lv y s s' k ∧ ¬ ∃ s'', Step Ch Jx lv y s' s'' := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro s hm I
      by_cases hex : ∃ s', Step Ch Jx lv y s s'
      · obtain ⟨s', hs'⟩ := hex
        have I' := inv_step I hs'
        have := mu_step I hs'
        obtain ⟨k, s'', r, ht⟩ := ih (mu s') (by omega) s' rfl I'
        exact ⟨k + 1, s'', Run.step hs' r, ht⟩
      · exact ⟨0, s, Run.refl s, hex⟩
  exact main _ s rfl I

theorem mu_init_le : mu (init (lv y) y : St n) ≤ 3 * n := by
  unfold mu
  have := cnt_le (n := n) (init (lv y) y).bank
  have := cnt_le (n := n) (fun c => (init (lv y) y).scn c ∨ (init (lv y) y).vis c = none)
  have := cnt_le (n := n) (fun c => ¬ (init (lv y) y).idf c)
  omega

/-- **`compute_idf` takes at most `3 n` steps.** -/
theorem steps_le {s : St n} {k : Nat} (r : Run Ch Jx lv y (init (lv y) y) s k) : k ≤ 3 * n := by
  have := run_mu r inv_init
  have := mu_init_le (n := n) (lv := lv) (y := y)
  omega

/-- The work of a run: each scan and each pop of a node `t` costs `1 + wt t` (its DJ out-degree plus one). -/
@[expose] def work (wt : Fin n → Nat) (s : St n) : Nat :=
  ((List.finRange n).map (fun t => (s.cs t + s.ps t) * (1 + wt t))).sum

/-- The bound on the work: every node is scanned at most once and popped at most once. -/
@[expose] def workBound (wt : Fin n → Nat) : Nat :=
  ((List.finRange n).map (fun t => 2 * (1 + wt t))).sum

theorem sum_le (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    ((List.finRange n).map f).sum ≤ ((List.finRange n).map g).sum := by
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a
    omega

/-- **The cost of `compute_idf` is linear in the DJ graph:** at most `Σ_t 2 (1 + wt t)`. -/
theorem work_le {s : St n} (I : Inv Ch Jx lv y s) (wt : Fin n → Nat) : work wt s ≤ workBound wt := by
  unfold work workBound
  apply sum_le
  intro t
  have h1 := I.cs0 t
  have h2 := I.ps0 t
  exact Nat.mul_le_mul_right _ (by omega)

/-- **Specification of `compute_idf`.**  From the initial state some run reaches a terminal state, in at most
`3 n` steps, whose result set is `IDF({y})` and whose work is linear. -/
theorem compute_idf_spec (wt : Fin n → Nat) :
    ∃ k s, Run Ch Jx lv y (init (lv y) y) s k ∧ k ≤ 3 * n ∧ (¬ ∃ s', Step Ch Jx lv y s s') ∧
      (∀ w, IdfA Ch Jx lv y w ↔ (w = y ∨ s.idf w)) ∧ work wt s ≤ workBound wt := by
  obtain ⟨k, s, r, ht⟩ := exists_terminal (init (lv y) y : St n) (inv_init (Ch := Ch) (Jx := Jx))
  have I := inv_run (inv_init (Ch := Ch) (Jx := Jx)) r
  exact ⟨k, s, r, steps_le r, ht, final_iff I ht, work_le I wt⟩

end

end PB

end Dom
