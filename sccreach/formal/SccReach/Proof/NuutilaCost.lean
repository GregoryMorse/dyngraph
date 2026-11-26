module

public import SccReach.Proof.NuutilaMerge

/-! X15: the inner loop of the released `nuutila_reach_scc` is quadratic in the number of successor components.

In the released function the `for x in sorted(l, ...)` loop is *inside* the `while len(sc) != stackheight[v]` loop: after every
pop of the component stack `sc` the whole accumulated set `l` is sorted and tested again (`if not x in reach[v]`; the guarded
unions run at most once per member, so correctness and the number of set unions are unaffected). `mergeLoopC` is `mergeLoop`
counting those tests; `mergeLoopC_fst` shows it computes the same state, and `mergeLoopC_checks` that popping `r` distinct
components costs exactly `r (r + 1) / 2` tests (and as many sorts of lists of growing length), instead of `r` after the loop is
moved out of the `while`. The paper's complexity claims (COR-11, COR-12, COR-30) concern Nuutila's algorithm, whose set work is
`closureCost`; the released loop adds this quadratic overhead (audit/IMPLEMENTATION_DIVERGENCE.md, D-sort), which does not affect
any correctness theorem. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

/-- `mergeLoop` with the number of tests `x not in reach[v]` made by the inner `for` loop. -/
@[expose] noncomputable def mergeLoopC (v : Fin n) : Nat → List (Fin n) → NSt n → NSt n × Nat
  | 0, _, st => (st, 0)
  | k + 1, l, st =>
    match st.sc with
    | [] => (st, 0)
    | x :: t =>
      let l' := l.insert x
      let r := mergeLoopC v k l'
        (absorbAll v (l'.mergeSort (fun a b => decide (st.idx b ≤ st.idx a))) { st with sc := t })
      (r.1, l'.length + r.2)

theorem mergeLoopC_fst (v : Fin n) : ∀ (k : Nat) (l : List (Fin n)) (st : NSt n),
    (mergeLoopC v k l st).1 = mergeLoop v k l st := by
  intro k
  induction k with
  | zero => intro l st; rfl
  | succ k ih =>
    intro l st
    cases hsc : st.sc with
    | nil => simp [mergeLoopC, mergeLoop, hsc]
    | cons x t =>
      simp only [mergeLoopC, mergeLoop, hsc]
      exact ih _ _

theorem absorbAll_sc (v : Fin n) (ys : List (Fin n)) (st : NSt n) : (absorbAll v ys st).sc = st.sc := by
  obtain ⟨R, h, _⟩ := absorbAll_form v ys st
  rw [h]

/-- **Quadratic tests.** Popping `r` pairwise distinct entries of the component stack makes `r (r + 1) / 2` tests (with `l`
holding `j` entries before: `r (2 j + r + 1) / 2`). -/
theorem mergeLoopC_checks (v : Fin n) : ∀ (k : Nat) (l : List (Fin n)) (st : NSt n), k ≤ st.sc.length →
    (st.sc.take k).Nodup → (∀ x, x ∈ st.sc.take k → x ∉ l) →
    2 * (mergeLoopC v k l st).2 = k * (2 * l.length + k + 1) := by
  intro k
  induction k with
  | zero => intro l st _ _ _; simp [mergeLoopC]
  | succ k ih =>
    intro l st hk hnd hdis
    cases hsc : st.sc with
    | nil => rw [hsc] at hk; simp at hk
    | cons x t =>
      rw [hsc] at hk hnd hdis
      have hk' : k ≤ t.length := by simpa using hk
      have hnd' : (x :: t.take k).Nodup := by simpa using hnd
      have hx : x ∉ l := hdis x (by simp)
      have hxt : x ∉ t.take k := (List.nodup_cons.1 hnd').1
      have hnd2 : (t.take k).Nodup := (List.nodup_cons.1 hnd').2
      have hins : l.insert x = x :: l := by simp [List.insert, hx]
      simp only [mergeLoopC, hsc, hins]
      have hsc2 : (absorbAll v ((x :: l).mergeSort (fun a b => decide (st.idx b ≤ st.idx a))) { st with sc := t }).sc = t :=
        absorbAll_sc _ _ _
      have := ih (x :: l) (absorbAll v ((x :: l).mergeSort (fun a b => decide (st.idx b ≤ st.idx a))) { st with sc := t })
        (by rw [hsc2]; exact hk') (by rw [hsc2]; exact hnd2)
        (by
          rw [hsc2]
          intro y hy
          intro hyl
          rcases List.mem_cons.1 hyl with h | h
          · exact hxt (h ▸ hy)
          · exact hdis y (by simp [hy]) h)
      simp only [List.length_cons] at this ⊢
      have e1 : (k + 1) * (2 * l.length + (k + 1) + 1) = 2 * l.length + 2 + k * (2 * (l.length + 1) + k + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm 2 l.length]
        omega
      omega

/-- With an empty accumulator: `r` distinct entries give `r (r + 1) / 2` tests. -/
theorem mergeLoopC_quadratic (v : Fin n) (st : NSt n) (r : Nat) (hr : r ≤ st.sc.length) (hnd : (st.sc.take r).Nodup) :
    2 * (mergeLoopC v r [] st).2 = r * (r + 1) := by
  have := mergeLoopC_checks v r [] st hr hnd (fun _ _ h => absurd h (by simp))
  simpa using this

/-- `reach[v]` is pinned down by the invariant of the merging loop. -/
theorem MInv.rch_iff {st2 st : NSt n} {v : Fin n} {rv0 L : Fin n → Prop} (h : MInv st2 v rv0 L st) (t : Fin n) :
    st.rch v t = true ↔ rv0 t ∨ ∃ e, L e ∧ Tset st2 e t :=
  ⟨h.b t, fun hh => by
    rcases hh with h0 | ⟨e, hLe, hT⟩
    · exact h.mono t h0
    · exact h.a e hLe t hT⟩

/-- **E29: the repair does not change the result.** In the situation of the root branch of `finalize` the loop of the tag
(`mergeLoop`) and the repaired loop (`mergeFix`) produce the same state. -/
theorem mergeLoop_eq_mergeFix {st2 : NSt n} {v : Fin n} {rv0 E : Fin n → Prop} (hne : ∀ e, E e → e ≠ v)
    (hcl : ∀ e, E e → ∀ e', E e' → Tset st2 e e' → ∀ t, Tset st2 e' t → Tset st2 e t)
    (hroot : ∀ e, E e → rv0 e → False) (Y base : List (Fin n)) (st : NSt n) (hsc : st.sc = Y ++ base)
    (hY : ∀ e ∈ Y, E e) (h : MInv st2 v rv0 (fun e => e ∈ ([] : List (Fin n))) st) :
    mergeLoop v Y.length [] st = mergeFix v Y.length st := by
  obtain ⟨R, hR, fR, hM⟩ := mergeLoop_spec hne hcl hroot Y base [] st hsc hY (fun e he => by simp at he) h
  obtain ⟨R', hR', fR', hM'⟩ := mergeFix_spec hne hcl hroot Y base st hsc hY h
  rw [hR, hR']
  have : R = R' := by
    funext u
    by_cases hu : u = v
    · subst hu
      funext t
      have a := hM.rch_iff t
      have b := hM'.rch_iff t
      simp only [] at a b
      exact Bool.eq_iff_iff.2 (a.trans b.symm)
    · rw [fR u hu, fR' u hu]
  rw [this]


end Nuutila

end

end SccReach
