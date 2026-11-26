module

public import Dom.Basic.Graph

/-! Dominance, the dominator chain and the immediate dominator (round D01).

`Dom G r d v` : `v` is reachable from the root `r` and every walk from `r` to `v` passes through `d`
(equivalently `¬ AvReach G r d v`, no walk avoids `d`).  The proofs use only the length-indexed walks of
`Graph.lean`:

* `dom_trans`, `dom_antisymm` (`Dom` is a partial order on the reachable vertices),
* `dom_total` : the dominators of a vertex form a chain,
* `idom_unique`, `idom_exists` : every reachable vertex other than the root has exactly one immediate
  dominator, the deepest strict dominator. -/

namespace Dom

public section

variable {n : Nat}

/-- `v` is reachable from `r`. -/
@[expose] def Reach (G : Graph n) (r v : Fin n) : Prop := ∃ k, PthL G (fun _ => True) r v k

/-- `v` is reachable from `r` by a walk avoiding `a`. -/
@[expose] def AvReach (G : Graph n) (r a v : Fin n) : Prop := ∃ k, PthL G (fun x => x ≠ a) r v k

/-- `d` dominates `v`: `v` is reachable and every walk from the root to `v` passes through `d`. -/
@[expose] def Dom (G : Graph n) (r d v : Fin n) : Prop := Reach G r v ∧ ¬ AvReach G r d v

/-- `d` is the immediate dominator of `v`: the strict dominator dominated by all other strict
dominators. -/
@[expose] def IDom (G : Graph n) (r d v : Fin n) : Prop :=
  d ≠ v ∧ Dom G r d v ∧ ∀ e, e ≠ v → Dom G r e v → Dom G r e d

variable {G : Graph n} {r a b d e v : Fin n}

theorem AvReach.reach (h : AvReach G r a v) : Reach G r v :=
  h.elim fun _ p => ⟨_, p.mono fun _ _ => trivial⟩

theorem Dom.reach (h : Dom G r d v) : Reach G r v := h.1

theorem dom_self (h : Reach G r v) : Dom G r v v :=
  ⟨h, fun ⟨_, p⟩ => p.tgt rfl⟩

theorem dom_root (h : Reach G r v) : Dom G r r v :=
  ⟨h, fun ⟨_, p⟩ => p.src rfl⟩

/-- A walk to a dominated vertex passes through the dominator: it splits there. -/
theorem Dom.split (h : Dom G r d v) {k : Nat} (p : PthL G (fun _ => True) r v k) :
    ∃ k1 k2, k = k1 + k2 ∧ PthL G (fun _ => True) r d k1 ∧ PthL G (fun _ => True) d v k2 := by
  rcases p.avoid_or_split d with q | q
  · exact absurd ⟨_, q.mono fun _ hx => hx.2⟩ h.2
  · exact q

/-- The dominator is reachable. -/
theorem Dom.reach_left (h : Dom G r d v) : Reach G r d := by
  obtain ⟨k, p⟩ := h.1
  obtain ⟨k1, _, _, p1, _⟩ := h.split p
  exact ⟨k1, p1⟩

/-- A walk from a dominator to the dominated vertex exists. -/
theorem Dom.path (h : Dom G r d v) : ∃ k, PthL G (fun _ => True) d v k := by
  obtain ⟨k, p⟩ := h.1
  obtain ⟨_, k2, _, _, p2⟩ := h.split p
  exact ⟨k2, p2⟩

theorem dom_trans (h1 : Dom G r a b) (h2 : Dom G r b v) : Dom G r a v := by
  refine ⟨h2.1, fun ⟨k, p⟩ => ?_⟩
  rcases p.avoid_or_split b with q | ⟨k1, k2, _, p1, _⟩
  · exact h2.2 ⟨_, q.mono fun _ hx => hx.2⟩
  · exact h1.2 ⟨_, p1⟩

/-- A walk to `a` through a dominating `b ≠ a` passes `b` strictly earlier. -/
theorem shorter {k : Nat} (hd : Dom G r b a) (hne : b ≠ a) (p : PthL G (fun _ => True) r a k) :
    ∃ k1, k1 < k ∧ PthL G (fun _ => True) r b k1 := by
  obtain ⟨k1, k2, hk, p1, p2⟩ := hd.split p
  refine ⟨k1, ?_, p1⟩
  rcases Nat.eq_zero_or_pos k2 with h0 | h0
  · subst h0; exact absurd p2.zero hne
  · omega

theorem dom_antisymm (h1 : Dom G r a b) (h2 : Dom G r b a) : a = b := by
  by_cases hab : a = b
  · exact hab
  · exfalso
    have key : ∀ k, (¬ PthL G (fun _ => True) r a k) ∧ (¬ PthL G (fun _ => True) r b k) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        refine ⟨fun p => ?_, fun p => ?_⟩
        · obtain ⟨k1, hk1, p1⟩ := shorter h2 (Ne.symm hab) p
          exact (ih k1 hk1).2 p1
        · obtain ⟨k1, hk1, p1⟩ := shorter h1 hab p
          exact (ih k1 hk1).1 p1
    obtain ⟨k, p⟩ := h2.1
    exact (key k).1 p

/-- **The dominators of a vertex form a chain.** -/
theorem dom_total (ha : Dom G r a v) (hb : Dom G r b v) : Dom G r a b ∨ Dom G r b a := by
  by_cases hab : a = b
  · subst hab; exact Or.inl (dom_self ha.reach_left)
  apply Classical.byContradiction
  intro hcon
  have nab : ¬ Dom G r a b := fun h => hcon (Or.inl h)
  have nba : ¬ Dom G r b a := fun h => hcon (Or.inr h)
  have rb : Reach G r b := hb.reach_left
  have ra : Reach G r a := ha.reach_left
  have av_ab : AvReach G r a b :=
    Classical.byContradiction fun h => nab ⟨rb, h⟩
  have av_ba : AvReach G r b a :=
    Classical.byContradiction fun h => nba ⟨ra, h⟩
  -- every walk from `b` to `v` passes `a`, strictly shortening
  have down_b : ∀ j, PthL G (fun _ => True) b v j → ∃ j', j' < j ∧ PthL G (fun _ => True) a v j' := by
    intro j q
    obtain ⟨k0, p0⟩ := av_ab
    rcases q.avoid_or_split a with q' | ⟨j1, j2, hj, q1, q2⟩
    · exact absurd ⟨_, p0.append (q'.mono fun _ hx => hx.2)⟩ ha.2
    · refine ⟨j2, ?_, q2⟩
      rcases Nat.eq_zero_or_pos j1 with h0 | h0
      · subst h0; exact absurd q1.zero (Ne.symm hab)
      · omega
  have down_a : ∀ j, PthL G (fun _ => True) a v j → ∃ j', j' < j ∧ PthL G (fun _ => True) b v j' := by
    intro j q
    obtain ⟨k0, p0⟩ := av_ba
    rcases q.avoid_or_split b with q' | ⟨j1, j2, hj, q1, q2⟩
    · exact absurd ⟨_, p0.append (q'.mono fun _ hx => hx.2)⟩ hb.2
    · refine ⟨j2, ?_, q2⟩
      rcases Nat.eq_zero_or_pos j1 with h0 | h0
      · subst h0; exact absurd q1.zero hab
      · omega
  have key : ∀ j, (¬ PthL G (fun _ => True) b v j) ∧ (¬ PthL G (fun _ => True) a v j) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      refine ⟨fun q => ?_, fun q => ?_⟩
      · obtain ⟨j', hj', q'⟩ := down_b j q
        exact (ih j' hj').2 q'
      · obtain ⟨j', hj', q'⟩ := down_a j q
        exact (ih j' hj').1 q'
  obtain ⟨j, q⟩ := hb.path
  exact (key j).1 q

theorem idom_unique (h1 : IDom G r a v) (h2 : IDom G r b v) : a = b := by
  have hab : Dom G r a b := h2.2.2 a h1.1 h1.2.1
  have hba : Dom G r b a := h1.2.2 b h2.1 h2.2.1
  exact dom_antisymm hab hba

/-! ### Existence of the immediate dominator -/

open Classical in
/-- The number of strict dominators of `v`. -/
@[expose] noncomputable def sdomCnt (G : Graph n) (r v : Fin n) : Nat :=
  (List.finRange n).countP (fun d => decide (Dom G r d v ∧ d ≠ v))

open Classical in
theorem sdomCnt_le (G : Graph n) (r v : Fin n) : sdomCnt G r v ≤ n := by
  unfold sdomCnt
  have := List.countP_le_length (l := List.finRange n) (p := fun d => decide (Dom G r d v ∧ d ≠ v))
  simpa using this

theorem countP_lt_of_ssub (l : List (Fin n)) (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x → Q x) (x : Fin n) (hx : x ∈ l) (hq : Q x) (hp : ¬ P x) :
    l.countP (fun y => decide (P y)) < l.countP (fun y => decide (Q y)) := by
  have mono : ∀ l : List (Fin n), l.countP (fun y => decide (P y)) ≤ l.countP (fun y => decide (Q y)) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.countP_cons]
      by_cases hP : P a
      · have := h a hP; simp [hP, this]; omega
      · by_cases hQ : Q a <;> simp [hP, hQ] <;> omega
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have m := mono l
      simp [hq, hp]; omega
    · have := ih hx'
      by_cases hP : P a
      · have := h a hP; simp [hP, this]; omega
      · by_cases hQ : Q a <;> simp [hP, hQ] <;> omega

open Classical in
/-- A strict dominator that is itself dominated strictly has fewer strict dominators. -/
theorem sdomCnt_lt (hab : Dom G r a b) (hne : a ≠ b) : sdomCnt G r a < sdomCnt G r b := by
  unfold sdomCnt
  refine countP_lt_of_ssub (List.finRange n) (fun d => Dom G r d a ∧ d ≠ a)
    (fun d => Dom G r d b ∧ d ≠ b) ?_ a (List.mem_finRange a) ⟨hab, hne⟩ (fun h => h.2 rfl)
  intro d ⟨hd, hda⟩
  refine ⟨dom_trans hd hab, fun hdb => ?_⟩
  subst hdb
  exact hda (dom_antisymm hd hab)

/-- **Every reachable vertex other than the root has an immediate dominator.** -/
theorem idom_exists (hr : Reach G r v) (hv : v ≠ r) : ∃ d, IDom G r d v := by
  classical
  have start : Dom G r r v ∧ r ≠ v := ⟨dom_root hr, Ne.symm hv⟩
  have main : ∀ m, ∀ d, Dom G r d v ∧ d ≠ v → n - sdomCnt G r d = m → ∃ d, IDom G r d v := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro d ⟨hd, hdv⟩ hm
      by_cases hall : ∀ e, e ≠ v → Dom G r e v → Dom G r e d
      · exact ⟨d, hdv, hd, hall⟩
      · have ex : ∃ e, e ≠ v ∧ Dom G r e v ∧ ¬ Dom G r e d := by
          apply Classical.byContradiction
          intro hn
          apply hall
          intro e h1 h2
          apply Classical.byContradiction
          intro h3
          exact hn ⟨e, h1, h2, h3⟩
        obtain ⟨e, hev, hed, hnd⟩ := ex
        have hde : Dom G r d e := by
          rcases dom_total hd hed with h | h
          · exact h
          · exact absurd h hnd
        have hne : d ≠ e := fun h => by subst h; exact hnd (dom_self hed.reach_left)
        have lt := sdomCnt_lt hde hne
        have le := sdomCnt_le G r e
        exact ih (n - sdomCnt G r e) (by have := sdomCnt_le G r d; omega) e ⟨hed, hev⟩ rfl
  exact main _ r start rfl

end

end Dom
