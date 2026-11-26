module

public import LNF.Reducible.DfsDeletionSimCS

public section

/-! KEY preliminaries (`DFS_DELETION_PROOF.md` 5.6, Steps 1-2):
    * `maxOr` bounds and the least-`p` element of a list;
    * a `C`-vertex's loop position `gp` is monotone, so its `C`-successors are entered before it exits;
    * candidates (potential parents outside `vc`) are `P`-vertices, and their `vc` targets are in their
      groups;
    * the W-top at KEY's two moments (the window start, and right after a block), and class (a): a
      candidate whose group loop runs at `ts` is the W-top. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

theorem foldl_max_ge (l : List Nat) : ∀ a, a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a b)
    refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with e | hx
    · subst e; omega
    · exact h2 x hx

theorem foldl_max_le (l : List Nat) (B : Nat) (hl : ∀ x ∈ l, x ≤ B) : ∀ a, a ≤ B → l.foldl max a ≤ B := by
  induction l with
  | nil => intro a h; simpa using h
  | cons b l ih =>
    intro a h
    simp only [List.foldl_cons]
    exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
      (by have := hl b List.mem_cons_self; omega)

theorem le_maxOr (l : List Nat) (d x : Nat) (hx : x ∈ l) : x ≤ maxOr l d := by
  cases l with
  | nil => simp at hx
  | cons a t =>
    simp only [maxOr]
    obtain ⟨h1, h2⟩ := foldl_max_ge t a
    rcases List.mem_cons.mp hx with e | hx
    · rw [e]; exact h1
    · exact h2 x hx

theorem maxOr_le (l : List Nat) (d B : Nat) (hl : ∀ x ∈ l, x ≤ B) (hd : d ≤ B) : maxOr l d ≤ B := by
  cases l with
  | nil => simpa [maxOr] using hd
  | cons a t =>
    simp only [maxOr]
    exact foldl_max_le t B (fun x hx => hl x (List.mem_cons_of_mem _ hx)) a (hl a List.mem_cons_self)

theorem exists_min {α : Type _} (f : α → Nat) : ∀ l : List α, l ≠ [] → ∃ t ∈ l, ∀ z ∈ l, f t ≤ f z := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _
    by_cases hl : l = []
    · subst hl; exact ⟨a, List.mem_cons_self, fun z hz => by rw [List.mem_singleton.mp hz]; exact Nat.le_refl _⟩
    · obtain ⟨t, ht, hmin⟩ := ih hl
      by_cases h : f a ≤ f t
      · refine ⟨a, List.mem_cons_self, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with e | hz
        · rw [e]; exact Nat.le_refl _
        · have := hmin z hz; omega
      · refine ⟨t, List.mem_cons_of_mem _ ht, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with e | hz
        · rw [e]; omega
        · exact hmin z hz

namespace Tgt
variable (T : Tgt c I)

/-- `T.isTop` is the W-top: open, no kid open -/
theorem gp_step (z : W) (hz : inCW I z = true) (i : Nat) (hi : i < (c.gsucc z).length) :
    T.gp z i ≤ T.gp z (i + 1) := by
  have hg : (c.gsucc z)[i]? = some (c.gsucc z)[i] := List.getElem?_eq_getElem hi
  by_cases h : inCW I (c.gsucc z)[i] = true ∧ T.gp z i ≤ T.p (c.gsucc z)[i]
  · obtain ⟨hp, _, hq⟩ := T.gp_in z i _ hz hg h.1 h.2
    have := T.p_lt_q (c.gsucc z)[i]
    omega
  · rw [T.gp_skip z i _ hz hg h]; exact Nat.le_refl _

theorem gp_le_end (z : W) (hz : inCW I z = true) :
    ∀ d i, i + d = (c.gsucc z).length → T.gp z i ≤ T.q z := by
  intro d
  induction d with
  | zero => intro i h; rw [show i = (c.gsucc z).length by omega, T.gp_end z hz]; exact Nat.le_refl _
  | succ d ih =>
    intro i h
    have := T.gp_step z hz i (by omega)
    have := ih (i + 1) (by omega)
    omega

/-- a `C`-successor of a `C`-vertex is entered before the vertex exits -/
theorem succ_entered (z v : W) (hz : inCW I z = true) (hv : v ∈ c.gsucc z) (hvC : inCW I v = true) :
    T.p v < T.q z := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
  have hlt : i < (c.gsucc z).length := (List.getElem?_eq_some_iff.mp hi).1
  by_cases h : T.gp z i ≤ T.p v
  · obtain ⟨hp, _, hq⟩ := T.gp_in z i v hz hi hvC h
    have := T.gp_le_end z hz ((c.gsucc z).length - (i + 1)) (i + 1) (by omega)
    have := T.p_lt_q v
    omega
  · have := T.gp_le_end z hz ((c.gsucc z).length - i) i (by omega)
    omega

/-- no `C`-vertex is open at the window start -/
theorem BB_init : T.BB (I.a c.y) := by
  intro z hz ⟨a1, _⟩
  have := (T.C_win z hz).1; omega

/-- right after a block root's exit, no `C`-vertex is open -/
theorem BB_afterBR (tp : W) (htp : inCW I tp = true) (hpar : inCW I (T.par tp) = false) :
    T.BB (T.q tp + 1) := by
  intro z hz ⟨a1, a2⟩
  have hne := T.p_ne_q z tp
  have hvr := T.C_ne_root tp htp
  rcases T.lam z tp with h | h | h | h
  · have hzv : z ≠ tp := fun e => by rw [e] at a2; omega
    obtain ⟨b1, b2⟩ := T.strict_of_le z tp h hzv
    have := T.anc_par z tp hvr b1 b2
    have := T.C_sub z (T.par tp) hz this.1 this.2
    rw [hpar] at this; exact absurd this (by simp)
  · omega
  · have := T.p_lt_q tp; omega
  · omega

/-- the W-top at the window start is `x` -/
theorem top_init : T.isTop (I.a c.y) c.x := by
  have hg := T.g_rng c.x T.x_P
  rw [T.g_x] at hg
  refine ⟨⟨hg.1, by omega⟩, fun w hw ⟨a1, a2⟩ => ?_⟩
  cases hC : inCW I w with
  | true => have := (T.C_win w hC).1; omega
  | false =>
    have hpa := T.p_early w a1
    have := T.before_fin c.x w T.x_P hw hC (by omega)
    rw [T.g_x] at this; omega

/-- the W-top right after a block is the block root's parent -/
theorem top_afterBR (tp : W) (htp : inCW I tp = true) : T.isTop (T.q tp + 1) (T.par tp) := by
  have hr := T.C_ne_root tp htp
  have hk := T.kid_par tp hr
  have hin := T.kid_in _ _ hk
  have := T.p_lt_q tp
  refine ⟨⟨by omega, by omega⟩, fun w hw ha => ?_⟩
  have := T.kid_in _ _ hw
  exact T.no_act_after _ tp w hk this.1 this.2 ha

/-- class (a): a `P`-vertex whose group loop runs at `ts` between blocks is the W-top -/
theorem top_of_group (q : W) (hq : inCW I q = false) (t : Nat) (hbb : T.BB t) (hg : T.g q ≤ t)
    (he : t < T.e q) : T.isTop t q := by
  have hr := T.g_rng q hq
  refine ⟨⟨by omega, by omega⟩, fun w hw ⟨a1, a2⟩ => ?_⟩
  cases hC : inCW I w with
  | true => exact hbb w hC ⟨a1, a2⟩
  | false =>
    by_cases ha : I.a w < I.a c.y
    · have := T.before_fin q w hq hw hC ha; omega
    · have := T.after_late q w hq hw hC (by omega); omega

/-- in class (a), W enters a block root of the top at `ts` -/
theorem entry_at_top (q : W) (hq : inCW I q = false) (t : Nat) (htop : T.isTop t q) (hg : T.g q ≤ t)
    (he : t < T.e q) : ∃ w ∈ T.kids q, inCW I w = true ∧ T.p w = t := by
  have hr := T.g_rng q hq
  rcases T.top q t htop.1.1 htop.1.2 htop.2 with ⟨w, hw, hp⟩ | hqt
  · refine ⟨w, hw, ?_, hp⟩
    cases hC : inCW I w with
    | true => rfl
    | false =>
      exfalso
      have := T.p_lt_q w
      by_cases ha : I.a w < I.a c.y
      · have := T.before_fin q w hq hw hC ha; omega
      · have := T.after_late q w hq hw hC (by omega); omega
  · omega

end Tgt

section
variable (T : Tgt c I)

/-- Step 1: every candidate is a `P`-vertex -/
theorem cand_P (s : DS W) (H : GI T s) (hbb : T.BB s.ts) (z : W) (hz : z ∈ s.vc) (q : W)
    (hq : q ∈ c.root :: c.gpred z) (hqv : q ∉ s.vc) : inCW I q = false := by
  rcases List.mem_cons.mp hq with e | hq
  · rw [e]; exact T.root_P
  cases hC : inCW I q with
  | false => rfl
  | true =>
    exfalso
    have hzC := ((H.vc z).mp hz)
    have hpq : T.p q < s.ts := by
      by_cases h : s.ts ≤ T.p q
      · exact absurd ((H.vc q).mpr ⟨hC, h⟩) hqv
      · omega
    have hqq : T.q q < s.ts := by
      by_cases h : s.ts ≤ T.q q
      · exact absurd ⟨hpq, h⟩ (hbb q hC)
      · omega
    have := T.succ_entered q z hC ((T.gsym q z).mp hq) hzC.1
    omega

/-- a `vc` vertex is in the group of each of its candidates -/
theorem cand_grp (s : DS W) (H : GI T s) (z : W) (hz : z ∈ s.vc) (q : W) (hq : q ∈ c.root :: c.gpred z) :
    z ∈ grpOf c I q := by
  have hzC := ((H.vc z).mp hz).1
  unfold grpOf
  refine List.mem_filter.mpr ⟨by unfold inCW at hzC; simpa using hzC, ?_⟩
  rcases List.mem_cons.mp hq with e | hq
  · simp [e]
  · simp [(T.gsym q z).mp hq]

/-- the group end of a candidate is after `ts` -/
theorem cand_e (s : DS W) (H : GI T s) (hbb : T.BB s.ts) (z : W) (hz : z ∈ s.vc) (q : W)
    (hq : q ∈ c.root :: c.gpred z) (hqv : q ∉ s.vc) : s.ts < T.e q := by
  have := T.grp_lt q z (cand_P T s H hbb z hz q hq hqv) (cand_grp T s H z hz q hq)
  have := ((H.vc z).mp hz).2
  omega

end

end LNF.Reducible.DfsDel
