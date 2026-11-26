module

public import Dom.Decremental.TreeRun

/-! `SGL-TREE-MEET`: the bounds (round D09, part 7).

* `chain_shrink` -- an act at `w` never enlarges the chain of a resolved vertex (SHRINK, M4), and the chain of
  `w` itself strictly shrinks at a resolved act;
* `phi_lt` -- the potential `Φ = Σ_{a ∈ Aff} (if resolved then |chain a| else n+1)` drops by at least 1 at every
  act and is unchanged by the other pops, so a run has at most `|Aff|·n` acts (`trun_acts`, **no
  hypothesis**: this is where the repaired rule differs from the unpatched one, whose bound needed the open
  `TreeNRP`);
* `trun_pops` -- a pop that is not an act only removes a listed vertex and an act lists at most `|Aff|`, hence
  `pops ≤ |Aff| + acts·(|Aff|+1) ≤ |Aff| + |Aff|·n·(|Aff|+1)`. -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

theorem sum_le_sum_map {α : Type} (l : List α) (f g : α → Nat) (h : ∀ i ∈ l, g i ≤ f i) :
    (l.map g).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    omega

theorem sum_lt_sum_map {α : Type} (l : List α) (f g : α → Nat) (h : ∀ i ∈ l, g i ≤ f i) (j : α)
    (hj : j ∈ l) (hlt : g j < f j) : (l.map g).sum + 1 ≤ (l.map f).sum := by
  induction l with
  | nil => cases hj
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    by_cases hja : j = a
    · have hlt' : g a < f a := hja ▸ hlt
      have h2 := sum_le_sum_map l f g (fun i hi => h i (List.mem_cons_of_mem a hi))
      omega
    · have hj' : j ∈ l := (List.mem_cons.mp hj).resolve_left hja
      have h2 := ih (fun i hi => h i (List.mem_cons_of_mem a hi)) hj'
      omega

theorem len_le_sum_map {α : Type} (l : List α) (f : α → Nat) (h : ∀ i ∈ l, 1 ≤ f i) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    omega

namespace Ctx

variable {C : Ctx n}

open Classical in
/-- The number of ancestors-or-self of `a` in the live tree. -/
@[expose] noncomputable def chainLen (C : Ctx n) (s : TS n) (a : Fin n) : Nat :=
  (List.finRange n).countP (fun d => decide (C.lAnc s a d))

open Classical in
/-- The term of `a` in the potential: its chain length if resolved, `n + 1` otherwise. -/
@[expose] noncomputable def term (C : Ctx n) (s : TS n) (a : Fin n) : Nat :=
  if s.chg a then C.chainLen s a else n + 1

/-- The potential. -/
@[expose] noncomputable def phiT (C : Ctx n) (idx : List (Fin n)) (s : TS n) : Nat :=
  (idx.map (C.term s)).sum

open Classical in
theorem chainLen_le (s : TS n) (a : Fin n) : C.chainLen s a ≤ n := by
  unfold chainLen
  have := List.countP_le_length (l := List.finRange n)
    (p := fun d => decide (C.lAnc s a d))
  simpa using this

open Classical in
theorem chainLen_pos (s : TS n) (a : Fin n) : 1 ≤ C.chainLen s a := by
  unfold chainLen
  have h := countP_lt_of_ssub (n := n) (List.finRange n) (fun _ => False) (fun d => C.lAnc s a d)
    (fun _ h => h.elim) a (List.mem_finRange a) (lAnc_refl s a) (fun h => h)
  simpa using h

open Classical in
theorem chainLen_mono {s s' : TS n} {a : Fin n} (h : ∀ d, C.lAnc s' a d → C.lAnc s a d) :
    C.chainLen s' a ≤ C.chainLen s a := by
  unfold chainLen
  apply List.countP_mono_left
  intro d _ hd
  simp only [decide_eq_true_eq] at hd ⊢
  exact h d hd

open Classical in
theorem chainLen_lt {s s' : TS n} {a : Fin n} (h : ∀ d, C.lAnc s' a d → C.lAnc s a d) (x : Fin n)
    (hx : C.lAnc s a x) (hnx : ¬ C.lAnc s' a x) : C.chainLen s' a < C.chainLen s a := by
  unfold chainLen
  exact countP_lt_of_ssub (List.finRange n) (fun d => C.lAnc s' a d) (fun d => C.lAnc s a d) h x
    (List.mem_finRange x) hx hnx

theorem term_pos (s : TS n) (a : Fin n) : 1 ≤ C.term s a := by
  unfold term
  by_cases h : s.chg a
  · simp only [h, ↓reduceIte]; exact chainLen_pos s a
  · simp only [h, ↓reduceIte]; omega

namespace ActOK

variable {s : TS n} {w u : Fin n} (h : ActOK C s w u)
include h

/-- A vertex below `w` is below the target of a resolved act. -/
theorem x_u (hch : s.chg w) {a : Fin n} (hX : C.lAnc s a w) : C.lAnc s a u := by
  obtain ⟨t, hc, h1, h2⟩ := h.m
  exact lAnc_trans hX (lAnc_trans (lAnc_par s h.aff) (h1 hch).2.1)

/-- **SHRINK.**  A resolved affected vertex never gains an ancestor. -/
theorem shrink {a : Fin n} (hA : C.Aff a) (hch : s.chg a) :
    ∀ d, C.lAnc (hangSt s w u) a d → C.lAnc s a d := by
  intro d hd
  by_cases hX : C.lAnc s a w
  · rcases (lAnc_hang_on h.inv.ok h.aff h.acyc hX).mp hd with ⟨h1, _⟩ | h1
    · exact h1
    · by_cases hchw : s.chg w
      · exact lAnc_trans (h.x_u hchw hX) h1
      · exact absurd (h.first_aff hchw hX hA ▸ hch) hchw
  · exact (lAnc_hang_off h.aff hX).mp hd

/-- At a resolved act the chain of `w` strictly shrinks. -/
theorem shrink_strict (hch : s.chg w) : C.chainLen (hangSt s w u) w < C.chainLen s w := by
  refine chainLen_lt (h.shrink h.aff hch) (s.par w) (lAnc_par s h.aff) ?_
  intro hp
  rcases (lAnc_hang_w h.aff h.acyc).mp hp with e | hu
  · exact aff_ne_root h.aff (h.inv.ok.self_of_fix (by rw [lp_aff s h.aff]; exact e))
  · obtain ⟨t, hc, h1, h2⟩ := h.m
    have hne : u ≠ s.par w := h.ne.resolve_left (fun hn => hn hch)
    exact hne (h.inv.ok.antisymm (h1 hch).2.1 hu).symm

theorem term_le {a : Fin n} (hA : C.Aff a) : C.term (C.actSt s w u) a ≤ C.term s a := by
  unfold term
  by_cases haw : a = w
  · subst haw
    by_cases hch : s.chg a
    · have := h.shrink_strict hch
      simp only [hch, ↓reduceIte]
      have h' : (C.actSt s a u).chg a := Or.inr rfl
      simp only [h', ↓reduceIte]
      exact Nat.le_of_lt this
    · have h' : (C.actSt s a u).chg a := Or.inr rfl
      simp only [hch, h', ↓reduceIte]
      exact Nat.le_succ_of_le (chainLen_le _ _)
  · have hiff : (C.actSt s w u).chg a ↔ s.chg a := ⟨fun e => e.resolve_right haw, Or.inl⟩
    by_cases hch : s.chg a
    · have h' := hiff.mpr hch
      simp only [hch, h', ↓reduceIte]
      exact chainLen_mono (h.shrink hA hch)
    · have h' : ¬ (C.actSt s w u).chg a := fun e => hch (hiff.mp e)
      simp only [hch, h', ↓reduceIte]
      exact Nat.le_refl _

theorem term_lt : C.term (C.actSt s w u) w < C.term s w := by
  unfold term
  have h' : (C.actSt s w u).chg w := Or.inr rfl
  by_cases hch : s.chg w
  · simp only [hch, h', ↓reduceIte]
    exact h.shrink_strict hch
  · simp only [hch, h', ↓reduceIte]
    exact Nat.lt_succ_of_le (chainLen_le _ _)

/-- **An act lowers the potential by at least 1.** -/
theorem phi_lt (idx : List (Fin n)) (hidx : ∀ c, c ∈ idx ↔ C.Aff c) :
    C.phiT idx (C.actSt s w u) + 1 ≤ C.phiT idx s :=
  sum_lt_sum_map idx (C.term s) (C.term (C.actSt s w u)) (fun i hi => h.term_le ((hidx i).mp hi)) w
    ((hidx w).mpr h.aff) h.term_lt

end ActOK

theorem phi_init (idx : List (Fin n)) : C.phiT idx (tinit C) = idx.length * (n + 1) := by
  unfold phiT
  induction idx with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : C.term (tinit C) a = n + 1 := by
      unfold term
      have : ¬ (tinit C).chg a := fun e => e.elim
      simp only [this, ↓reduceIte]
    rw [this, ih, Nat.add_mul]
    omega

theorem phi_ge (idx : List (Fin n)) (s : TS n) : idx.length ≤ C.phiT idx s :=
  len_le_sum_map idx (C.term s) (fun i _ => term_pos s i)

theorem phi_idle (idx : List (Fin n)) (s : TS n) (f : Fin n → Prop) :
    C.phiT idx { s with wl := f } = C.phiT idx s := rfl

/-- **At most `|Aff|·n` acts** (and the potential is still above `|Aff|`). -/
theorem trun_phi {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) {s s' : TS n} {p a : Nat}
    (hI : TInv C s) (r : TRun C s p a s') : C.phiT idx s' + a ≤ C.phiT idx s := by
  induction r with
  | nil => omega
  | @snoc s2 s3 b p a r st ih =>
    have hI1 := trun_inv hI r
    cases st with
    | skip w hw hno =>
      have e0 : (if (false = true) then 1 else 0 : Nat) = 0 := by simp
      simp only [e0, Nat.add_zero]
      have := phi_idle (C := C) idx s2 (fun i => s2.wl i ∧ i ≠ w)
      omega
    | same w u hw hm hch he =>
      have e0 : (if (false = true) then 1 else 0 : Nat) = 0 := by simp
      simp only [e0, Nat.add_zero]
      have := phi_idle (C := C) idx s2 (fun i => s2.wl i ∧ i ≠ w)
      omega
    | act w u hw hm hne =>
      have := (ActOK.mk hI1 hw hm hne).phi_lt idx hidx
      have e1 : (if (true = true) then 1 else 0 : Nat) = 1 := by simp
      rw [e1]
      omega

theorem trun_acts {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) {s' : TS n} {p a : Nat}
    (r : TRun C (tinit C) p a s') : a ≤ idx.length * n := by
  have h1 := trun_phi hidx tinv_init r
  have h2 := phi_ge (C := C) idx s'
  rw [phi_init] at h1
  have h3 : idx.length * (n + 1) = idx.length * n + idx.length := by rw [Nat.mul_succ]
  omega

/-- **Pops.**  Every pop that is not an act removes a listed vertex; every act lists at most `|Aff|`. -/
theorem trun_pops {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup)
    {s s' : TS n} {p a : Nat} (hI : TInv C s) (r : TRun C s p a s') :
    p + WL.cntP idx s'.wl ≤ WL.cntP idx s.wl + a * (idx.length + 1) := by
  induction r with
  | nil => omega
  | @snoc s2 s3 b p a r st ih =>
    have hI1 := trun_inv hI r
    have hle := WL.cntP_le s3.wl idx
    cases st with
    | skip w hw hno =>
      have := WL.cntP_erase s2.wl w idx hnd ((hidx w).mpr (hI1.wla w hw)) hw
      have e0 : (if (false = true) then 1 else 0 : Nat) = 0 := by simp
      simp only [e0, Nat.add_zero]
      try dsimp only
      omega
    | same w u hw hm hch he =>
      have := WL.cntP_erase s2.wl w idx hnd ((hidx w).mpr (hI1.wla w hw)) hw
      have e0 : (if (false = true) then 1 else 0 : Nat) = 0 := by simp
      simp only [e0, Nat.add_zero]
      try dsimp only
      omega
    | act w u hw hm hne =>
      have e1 : (if (true = true) then 1 else 0 : Nat) = 1 := by simp
      rw [e1]
      have : p ≤ WL.cntP idx s.wl + a * (idx.length + 1) := by omega
      have h2 : (a + 1) * (idx.length + 1) = a * (idx.length + 1) + idx.length + 1 := by
        rw [Nat.add_mul]; omega
      omega

end Ctx

end

end Dec

end Dom
