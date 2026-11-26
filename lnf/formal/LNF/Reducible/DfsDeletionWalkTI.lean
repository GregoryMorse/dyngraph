module

public import LNF.Reducible.DfsDeletionWalkTime

public section

/-! The timing identity (`DFS_DELETION_PROOF.md` W3).  For a `P`-event `e` of the old tour:
      position of `e` in the walk = position of `e` in the old tour
                                    - (number of old `C`-events before `e`)
                                    + (number of walk `C`-events before `e`),
    because both lists have the same `P`-events in the same order (`walkW_proj_of`, `otour_filter`).
    Old `C`-events are exactly the old events with time in `[a y, b y]` (`isC_iff_time`). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- index of `e` in a filtered list = number of kept elements before `e` -/
theorem idxOf_filter {α : Type _} [DecidableEq α] (p : α → Bool) (e : α) (he : p e = true) :
    ∀ (l : List α), e ∈ l → (l.filter p).idxOf e = (l.take (l.idxOf e)).countP p := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (by simp)
  | cons x l ih =>
    intro h
    by_cases hx : x = e
    · subst hx
      simp [he, List.idxOf_cons_self]
    · have hm : e ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      have h1 : (x :: l).idxOf e = l.idxOf e + 1 := by
        simp [List.idxOf_cons, hx]
      rw [h1, List.take_succ_cons, List.countP_cons]
      by_cases hp : p x = true
      · simp only [List.filter_cons, hp, if_true]
        rw [show (x :: List.filter p l).idxOf e = (List.filter p l).idxOf e + 1 by simp [List.idxOf_cons, hx]]
        rw [ih hm]
        try simp [hp]
      · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false]
        rw [ih hm]
        try simp [hp]

/-- an index splits into kept and dropped elements before it -/
theorem idxOf_split {α : Type _} [DecidableEq α] (p : α → Bool) (e : α) (l : List α) (h : e ∈ l) :
    l.idxOf e = (l.take (l.idxOf e)).countP p + (l.take (l.idxOf e)).countP (fun x => !p x) := by
  have hlt : l.idxOf e < l.length := List.idxOf_lt_length_of_mem h
  have hlen : (l.take (l.idxOf e)).length = l.idxOf e := by
    rw [List.length_take]; omega
  have := List.length_eq_countP_add_countP (l := l.take (l.idxOf e)) p
  rw [hlen] at this
  refine this.trans ?_
  congr 1

/-- old `C`-events are exactly the old events with time in `[a y, b y]` -/
theorem isC_iff_time (c : Cfg W) (I : WIn W) (H : WHyp c I) (e : W × Bool) :
    inCW I e.1 = true ↔ (I.a c.y ≤ timeOf I.a I.b e ∧ timeOf I.a I.b e ≤ I.b c.y) := by
  rw [inCW_iff c I H]
  have hab := H.old.ab e.1
  have hy := H.old.ab c.y
  unfold Desc timeOf
  constructor
  · intro hd
    cases e.2 <;> simp <;> omega
  · intro ht
    rcases H.old.lam e.1 c.y with h | h | h | h
    · -- e.1 contains y
      cases hb : e.2 <;> simp [hb] at ht
      · by_cases he : I.a e.1 = I.a c.y
        · have := H.old.ainj _ _ he; rw [this]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · omega
      · by_cases he : I.b e.1 = I.b c.y
        · have := H.old.binj _ _ he; rw [this]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · omega
    · exact ⟨h.1, h.2⟩
    · cases hb : e.2 <;> simp [hb] at ht <;> omega
    · cases hb : e.2 <;> simp [hb] at ht <;> omega

theorem rng_take : ∀ (n r i : Nat), i ≤ n → (List.range' r n).take i = List.range' r i := by
  intro n
  induction n with
  | zero => intro r i h; have : i = 0 := by omega
            subst this; rfl
  | succ n ih =>
    intro r i h
    cases i with
    | zero => rfl
    | succ i =>
      rw [rng_cons_eq, rng_cons_eq, List.take_succ_cons, ih (r + 1) i (by omega)]

/-- counting an interval inside a run of consecutive numbers -/
theorem countP_rng_below (r n s f : Nat) (h : r + n ≤ s) :
    (List.range' r n).countP (fun t => decide (s ≤ t ∧ t ≤ f)) = 0 := by
  rw [List.countP_eq_zero]
  intro t ht
  rw [List.mem_range'_1] at ht
  simp; omega

theorem countP_rng_all (r n s f : Nat) (h : s ≤ r) (h2 : r + n ≤ f + 1) :
    (List.range' r n).countP (fun t => decide (s ≤ t ∧ t ≤ f)) = n := by
  rw [List.countP_eq_length.mpr]
  · simp
  · intro t ht
    rw [List.mem_range'_1] at ht
    simp; omega

theorem countP_rng_cover (r n s f : Nat) (h1 : r ≤ s) (h2 : s ≤ f) (h3 : f < r + n) :
    (List.range' r n).countP (fun t => decide (s ≤ t ∧ t ≤ f)) = f - s + 1 := by
  have e1 : n = (s - r) + ((f - s + 1) + (r + n - (f + 1))) := by omega
  rw [e1, ← rng_app, ← rng_app, List.countP_append, List.countP_append,
    countP_rng_below r (s - r) s f (by omega),
    countP_rng_all (r + (s - r)) (f - s + 1) s f (by omega) (by omega)]
  · have : (List.range' (r + (s - r) + (f - s + 1)) (r + n - (f + 1))).countP
        (fun t => decide (s ≤ t ∧ t ≤ f)) = 0 := by
      rw [List.countP_eq_zero]
      intro t ht
      rw [List.mem_range'_1] at ht
      simp; omega
    omega

/-- the walk and the old tour have the same `P`-events in the same order -/
theorem walk_filter_eq (c : Cfg W) (I : WIn W) (H : WHyp c I) (N nb : Nat)
    (hroot : inCW I c.root = false) :
    (walkEv c I N nb).filter (notCEv I) = (otour c I.T0 N c.root).filter (notCEv I) := by
  unfold walkEv
  rw [walkW_proj_of c I H nb N c.root [] hroot, otour_filter c I H N c.root hroot]

/-- **Timing identity (W3).** For a `P`-event `e` of the old tour, its walk time plus the number of
    old `C`-events before it (`0`, or `2k = b y - a y + 1`) equals its old time plus the number of walk
    `C`-events before it. -/
theorem walk_TI (c : Cfg W) (I : WIn W) (H : WHyp c I) (hd : Dense c I.a I.b) (N nb : Nat)
    (hN : I.b c.root - I.a c.root < N) (hroot : inCW I c.root = false)
    (e : W × Bool) (he : e ∈ otour c I.T0 N c.root) (hP : inCW I e.1 = false) :
    wTime c I N nb e + (if timeOf I.a I.b e < I.a c.y then 0 else I.b c.y - I.a c.y + 1) =
      timeOf I.a I.b e +
        ((walkEv c I N nb).take ((walkEv c I N nb).idxOf e)).countP (fun e' => inCW I e'.1) := by
  have hPe : notCEv I e = true := by simp [notCEv, hP]
  have hF := walk_filter_eq c I H N nb hroot
  have heOTf : e ∈ (otour c I.T0 N c.root).filter (notCEv I) := List.mem_filter.mpr ⟨he, hPe⟩
  have heW : e ∈ walkEv c I N nb := by
    rw [← hF] at heOTf; exact (List.mem_filter.mp heOTf).1
  -- walk side
  have hA := idxOf_split (notCEv I) e (walkEv c I N nb) heW
  have hA2 := idxOf_filter (notCEv I) e hPe (walkEv c I N nb) heW
  have hnot : ∀ (l : List (W × Bool)), l.countP (fun x => !notCEv I x) = l.countP (fun x => inCW I x.1) := by
    intro l; apply List.countP_congr; intro x _; simp [notCEv]
  -- old side
  have hB := idxOf_split (notCEv I) e (otour c I.T0 N c.root) he
  have hB2 := idxOf_filter (notCEv I) e hPe (otour c I.T0 N c.root) he
  rw [hF] at hA2
  -- old index = old time - a root
  have hlt := List.idxOf_lt_length_of_mem he
  have hget : (otour c I.T0 N c.root)[(otour c I.T0 N c.root).idxOf e]? = some e := by
    rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf]
  have hT := otour_get c I.T0 I.a I.b H.old hd N c.root hN _ e hget
  -- old C-count before e
  have hcnt : ((otour c I.T0 N c.root).take ((otour c I.T0 N c.root).idxOf e)).countP
      (fun x => !notCEv I x) =
      (List.range' (I.a c.root) ((otour c I.T0 N c.root).idxOf e)).countP
        (fun t => decide (I.a c.y ≤ t ∧ t ≤ I.b c.y)) := by
    rw [hnot]
    have hm : ((otour c I.T0 N c.root).take ((otour c I.T0 N c.root).idxOf e)).map (timeOf I.a I.b) =
        List.range' (I.a c.root) ((otour c I.T0 N c.root).idxOf e) := by
      rw [List.map_take, otour_times c I.T0 I.a I.b H.old hd N c.root hN]
      apply rng_take
      have := otour_times c I.T0 I.a I.b H.old hd N c.root hN
      have hl := congrArg List.length this
      simp at hl
      omega
    rw [← hm, List.countP_map]
    apply List.countP_congr
    intro x _
    simpa using isC_iff_time c I H x
  have hroot_le := (H.old.rootAll c.y).1
  have hPt : ¬ (I.a c.y ≤ timeOf I.a I.b e ∧ timeOf I.a I.b e ≤ I.b c.y) := by
    intro h
    have := (isC_iff_time c I H e).mpr h
    rw [hP] at this
    exact absurd this (by simp)
  unfold wTime
  by_cases hlow : timeOf I.a I.b e < I.a c.y
  · rw [if_pos hlow]
    have h0 := countP_rng_below (I.a c.root) ((otour c I.T0 N c.root).idxOf e) (I.a c.y) (I.b c.y)
      (by omega)
    rw [hnot] at hA hB
    rw [hnot] at hcnt
    omega
  · rw [if_neg hlow]
    have hhigh : I.b c.y < timeOf I.a I.b e := by
      have := Nat.le_of_not_lt hlow
      exact Nat.lt_of_not_le (fun h => hPt ⟨this, h⟩)
    have h0 := countP_rng_cover (I.a c.root) ((otour c I.T0 N c.root).idxOf e) (I.a c.y) (I.b c.y)
      hroot_le (Nat.le_of_lt (H.old.ab c.y)) (by omega)
    rw [hnot] at hA hB
    rw [hnot] at hcnt
    omega

end LNF.Reducible.DfsDel
