module

/-! Ancestry in a parent-pointer forest (round D09, part 2).

`Anc f v d` : `d` is an ancestor-or-self of `v` when `f` is the parent function (`d = f^k v` for some `k`).
This is all the live-tree reasoning of the tree-iterative loops needs:

* `Anc.chain`: the ancestors of a vertex are totally ordered;
* `Rooted f r`: `r` is a fixed point of `f` and every vertex reaches it; then ancestry is antisymmetric
  (`Rooted.antisymm`) and every nonempty family of vertices has a *deepest common ancestor*
  (`Rooted.exists_deepest`, the `lca` of `dominators.py`);
* `hang f w u`: re-hang `w` under `u`.  The **rehang lemma** (`anc_hang_off`, `anc_hang_on`,
  `Rooted.hang`): for `¬ Anc f u w`, a vertex outside the subtree of `w` keeps its ancestors, and a vertex
  `v` inside it gets exactly the old ancestors between `v` and `w` together with the ancestors of `u`. -/

namespace Dom

public section

variable {n : Nat}

/-- `k` applications of `f`. -/
@[expose] def iter (f : Fin n → Fin n) : Nat → Fin n → Fin n
  | 0, v => v
  | k + 1, v => iter f k (f v)

/-- `d` is an ancestor-or-self of `v` in the forest of parent function `f`. -/
@[expose] def Anc (f : Fin n → Fin n) (v d : Fin n) : Prop := ∃ k, iter f k v = d

theorem iter_add (f : Fin n → Fin n) (j k : Nat) (v : Fin n) :
    iter f (j + k) v = iter f k (iter f j v) := by
  induction j generalizing v with
  | zero => simp [iter]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega]
    show iter f (j + k) (f v) = _
    rw [ih]
    rfl

section anc

variable {f : Fin n → Fin n} {a b c v d e : Fin n}

theorem Anc.refl (f : Fin n → Fin n) (v : Fin n) : Anc f v v := ⟨0, rfl⟩

theorem Anc.trans (h1 : Anc f a b) (h2 : Anc f b c) : Anc f a c := by
  obtain ⟨j, hj⟩ := h1
  obtain ⟨k, hk⟩ := h2
  exact ⟨j + k, by rw [iter_add, hj, hk]⟩

theorem Anc.par (f : Fin n → Fin n) (v : Fin n) : Anc f v (f v) := ⟨1, rfl⟩

theorem Anc.of_step (h : Anc f (f v) d) : Anc f v d := (Anc.par f v).trans h

theorem Anc.cases (h : Anc f v d) : d = v ∨ Anc f (f v) d := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact Or.inl hk.symm
  | succ k => exact Or.inr ⟨k, hk⟩

theorem anc_iff : Anc f v d ↔ d = v ∨ Anc f (f v) d :=
  ⟨Anc.cases, fun h => h.elim (fun h => h ▸ Anc.refl f v) Anc.of_step⟩

/-- The ancestors of a vertex are totally ordered. -/
theorem Anc.chain (h1 : Anc f v a) (h2 : Anc f v b) : Anc f a b ∨ Anc f b a := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  rcases Nat.le_total i j with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    left
    exact ⟨c, by rw [← hi, ← iter_add]; exact hj⟩
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    right
    exact ⟨c, by rw [← hj, ← iter_add]; exact hi⟩

/-- `r` is a fixed point of `f` and every vertex has `r` as an ancestor. -/
structure Rooted (f : Fin n → Fin n) (r : Fin n) : Prop where
  fix : f r = r
  reach : ∀ v, Anc f v r

variable {r : Fin n}

theorem iter_root (R : Rooted f r) (k : Nat) : iter f k r = r := by
  induction k with
  | zero => rfl
  | succ k ih => show iter f k (f r) = r; rw [R.fix]; exact ih

theorem Rooted.periodic (R : Rooted f r) {k : Nat} (hk : 0 < k) (h : iter f k v = v) : v = r := by
  have hm : ∀ m, iter f (m * k) v = v := by
    intro m
    induction m with
    | zero => rw [Nat.zero_mul]; rfl
    | succ m ih => rw [Nat.succ_mul, iter_add, ih, h]
  obtain ⟨j, hj⟩ := R.reach v
  have hjk : j ≤ j * k := Nat.le_mul_of_pos_right j hk
  have h1 := hm j
  rw [show j * k = j + (j * k - j) by omega, iter_add, hj, iter_root R] at h1
  exact h1.symm

/-- Ancestry in a rooted forest is antisymmetric (the forest has no cycle). -/
theorem Rooted.antisymm (R : Rooted f r) (h1 : Anc f a b) (h2 : Anc f b a) : a = b := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  by_cases hij : i + j = 0
  · have : i = 0 := by omega
    subst this
    exact hi
  · have hp : iter f (i + j) a = a := by rw [iter_add, hi, hj]
    have har : a = r := R.periodic (by omega) hp
    rw [← hi, har, iter_root R]

theorem Rooted.self_of_fix (R : Rooted f r) (h : f v = v) : v = r := by
  obtain ⟨k, hk⟩ := R.reach v
  have : ∀ k, iter f k v = v := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show iter f k (f v) = v; rw [h]; exact ih
  rw [this k] at hk
  exact hk

theorem exists_least (P : Nat → Prop) {m : Nat} (h : P m) : ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hj : ∃ j, j < m ∧ P j
    · obtain ⟨j, hjm, hPj⟩ := hj
      exact ih j hjm hPj
    · refine ⟨m, h, fun j hPj => ?_⟩
      by_cases hmj : m ≤ j
      · exact hmj
      · exact absurd ⟨j, by omega, hPj⟩ hj

/-- **Deepest common ancestor.**  A nonempty family of vertices of a rooted forest has a deepest common
ancestor: a common ancestor of the family that is below every other common ancestor. -/
theorem Rooted.exists_deepest (R : Rooted f r) (Q : Fin n → Prop) (hQ : ∃ q, Q q) :
    ∃ t, (∀ q, Q q → Anc f q t) ∧ ∀ e, (∀ q, Q q → Anc f q e) → Anc f t e := by
  obtain ⟨q0, hq0⟩ := hQ
  obtain ⟨k0, hk0⟩ := R.reach q0
  have hP : (fun k => ∀ q, Q q → Anc f q (iter f k q0)) k0 := by
    intro q _
    rw [hk0]
    exact R.reach q
  obtain ⟨k, hk, hmin⟩ := exists_least (fun k => ∀ q, Q q → Anc f q (iter f k q0)) hP
  refine ⟨iter f k q0, hk, fun e he => ?_⟩
  obtain ⟨j, hj⟩ := he q0 hq0
  have hPj : (fun k => ∀ q, Q q → Anc f q (iter f k q0)) j := by
    intro q hq
    rw [hj]
    exact he q hq
  have hkj := hmin j hPj
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkj
  exact ⟨c, by rw [← hj, iter_add]⟩

/-- `u` is the meet (nearest common ancestor) of `a` and `b`. -/
@[expose] def Meet (f : Fin n → Fin n) (a b u : Fin n) : Prop :=
  Anc f a u ∧ Anc f b u ∧ ∀ e, Anc f a e → Anc f b e → Anc f u e

theorem Rooted.exists_meet (R : Rooted f r) (a b : Fin n) : ∃ u, Meet f a b u := by
  obtain ⟨u, h1, h2⟩ := R.exists_deepest (fun q => q = a ∨ q = b) ⟨a, Or.inl rfl⟩
  exact ⟨u, h1 a (Or.inl rfl), h1 b (Or.inr rfl),
    fun e ha hb => h2 e fun q hq => hq.elim (fun h => h ▸ ha) (fun h => h ▸ hb)⟩

/-- Re-hang `w` under `u`. -/
@[expose] def hang (f : Fin n → Fin n) (w u : Fin n) : Fin n → Fin n :=
  fun v => if v = w then u else f v

theorem hang_w (f : Fin n → Fin n) (w u : Fin n) : hang f w u w = u := by simp [hang]

theorem hang_ne {f : Fin n → Fin n} {w v : Fin n} (u : Fin n) (h : v ≠ w) : hang f w u v = f v := by
  simp [hang, h]

/-- **Rehang, outside the subtree.**  A vertex that is not below `w` keeps every ancestor. -/
theorem iter_hang_off {w u : Fin n} (h : ¬ Anc f v w) (k : Nat) :
    iter (hang f w u) k v = iter f k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have hv : v ≠ w := fun e => h (e ▸ Anc.refl f v)
    have hn : ¬ Anc f (f v) w := fun h' => h (Anc.of_step h')
    show iter (hang f w u) k (hang f w u v) = iter f k (f v)
    rw [hang_ne u hv]
    exact ih hn

theorem anc_hang_off {w u : Fin n} (h : ¬ Anc f v w) : Anc (hang f w u) v d ↔ Anc f v d := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← iter_hang_off (u := u) h k]; exact hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [iter_hang_off (u := u) h k]; exact hk⟩

/-- The new ancestors of `w` itself. -/
theorem anc_hang_w {w u : Fin n} (hu : ¬ Anc f u w) : Anc (hang f w u) w d ↔ d = w ∨ Anc f u d := by
  rw [anc_iff, hang_w, anc_hang_off hu]

/-- **Rehang, inside the subtree.**  For `v` below `w` (and `u` not below `w`), the new ancestors of `v`
are the old ones between `v` and `w` together with the ancestors of `u`. -/
theorem anc_hang_on (R : Rooted f r) {w u : Fin n} (hu : ¬ Anc f u w) :
    ∀ v, Anc f v w → ∀ d, Anc (hang f w u) v d ↔ (Anc f v d ∧ Anc f d w) ∨ Anc f u d := by
  intro v hv d
  obtain ⟨k, hk⟩ := hv
  induction k generalizing v with
  | zero =>
    have hvw : v = w := hk
    subst hvw
    rw [anc_hang_w hu]
    constructor
    · rintro (rfl | h)
      · exact Or.inl ⟨Anc.refl f _, Anc.refl f _⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl (R.antisymm h2 h1)
      · exact Or.inr h
  | succ k ih =>
    by_cases hvw : v = w
    · subst hvw
      rw [anc_hang_w hu]
      constructor
      · rintro (rfl | h)
        · exact Or.inl ⟨Anc.refl f _, Anc.refl f _⟩
        · exact Or.inr h
      · rintro (⟨h1, h2⟩ | h)
        · exact Or.inl (R.antisymm h2 h1)
        · exact Or.inr h
    · have hk' : iter f k (f v) = w := hk
      rw [anc_iff, hang_ne u hvw, ih (f v) hk', anc_iff (f := f) (v := v)]
      constructor
      · rintro (rfl | ⟨h1, h2⟩ | h)
        · exact Or.inl ⟨Or.inl rfl, (⟨k + 1, hk⟩ : Anc f _ w)⟩
        · exact Or.inl ⟨Or.inr h1, h2⟩
        · exact Or.inr h
      · rintro (⟨h1 | h1, h2⟩ | h)
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h)

theorem Rooted.hang (R : Rooted f r) {w u : Fin n} (hw : w ≠ r) (hu : ¬ Anc f u w) :
    Rooted (hang f w u) r where
  fix := by rw [hang_ne u (Ne.symm hw)]; exact R.fix
  reach v := by
    by_cases hv : Anc f v w
    · rw [anc_hang_on R hu v hv]
      exact Or.inr (R.reach u)
    · exact (anc_hang_off hv).mpr (R.reach v)

end anc

end

end Dom
