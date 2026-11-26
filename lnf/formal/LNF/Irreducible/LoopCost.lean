module

import LNF.Irreducible.Worklist

public section

/-! Cost of the guarded closure loop (`irred:lem:kappa`, `irred:prop:worst`, single-visit charging).

Every pop costs one unit; a claim costs a further `c v` (the work of its calls).  In a terminal run
every seed and every emitted key is popped exactly once, so the total is
`|seeds| + Σ_{v claimed} (|emit v| + c v)`: each vertex is charged once.  With the claims distinct
and inside a universe `U`, a uniform per-claim bound `C` and fan-out bound `D` give
`|seeds| + |U|·(D + C)`. -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- The loop with step costs: a skip costs 1, a claim of `v` costs `1 + c v`. -/
inductive RunC (emit : Nat → List Nat) (c : Nat → Nat) :
    List Nat × List Nat → List Nat × List Nat → Nat → Prop
  | refl (s : List Nat × List Nat) : RunC emit c s s 0
  | skip {v : Nat} {ws cl t : List Nat} {k : Nat} {tt : List Nat × List Nat} :
      v ∈ cl → RunC emit c (ws, cl) tt k → RunC emit c (v :: ws, cl) tt (k + 1)
  | claim {v : Nat} {ws cl : List Nat} {tt : List Nat × List Nat} {k : Nat} :
      v ∉ cl → RunC emit c (emit v ++ ws, v :: cl) tt k →
      RunC emit c (v :: ws, cl) tt (k + 1 + c v)

theorem nodup_length_le (L : List Nat) : ∀ (U : List Nat), L.Nodup → (∀ v ∈ L, v ∈ U) →
    L.length ≤ U.length := by
  induction L with
  | nil => intro U _ _; simp
  | cons a L ih =>
    intro U nd sub
    have ha : a ∈ U := sub a (List.mem_cons_self)
    have nd' := List.nodup_cons.mp nd
    have sub' : ∀ v ∈ L, v ∈ U.erase a := fun v hv =>
      (List.mem_erase_of_ne (fun e => nd'.1 (by rw [← e]; exact hv))).mpr (sub v (List.mem_cons_of_mem _ hv))
    have := ih (U.erase a) nd'.2 sub'
    rw [List.length_erase_of_mem ha] at this
    have : 0 < U.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

section
variable {emit : Nat → List Nat} {c : Nat → Nat}

/-- **Single-visit accounting.**  A terminal run from `(ws, cl)` claims a list `new` of vertices and
costs `|ws|` plus, for each claim, its fan-out and its own cost. -/
theorem runC_cost {s : List Nat × List Nat} {cl' : List Nat} {k : Nat}
    (r : RunC emit c s ([], cl') k) :
    ∃ new, cl' = new ++ s.2 ∧
      k = s.1.length + (new.map fun v => (emit v).length + c v).sum := by
  generalize ht : (([] : List Nat), cl') = t at r
  induction r with
  | refl s =>
    cases ht
    exact ⟨[], rfl, by simp⟩
  | @skip v ws cl t k tt hv r ih =>
    obtain ⟨new, e1, e2⟩ := ih ht
    exact ⟨new, e1, by simp [e2]; omega⟩
  | @claim v ws cl tt k hv r ih =>
    obtain ⟨new, e1, e2⟩ := ih ht
    refine ⟨new ++ [v], by simp [e1], ?_⟩
    simp [e2]
    omega

theorem runC_nodup {s : List Nat × List Nat} {t : List Nat × List Nat} {k : Nat}
    (r : RunC emit c s t k) (nd : s.2.Nodup) : t.2.Nodup := by
  induction r with
  | refl s => exact nd
  | skip hv r ih => exact ih nd
  | claim hv r ih => exact ih (List.nodup_cons.mpr ⟨hv, nd⟩)

/-- **A uniform bound.**  If every claim is inside the finite universe `U`, claims are distinct, and
each claim has fan-out at most `D` and cost at most `C`, a terminal run from `(seeds, [])` costs at
most `|seeds| + |U|·(D + C)`. -/
theorem runC_bound {seeds cl' U : List Nat} {k D C : Nat}
    (r : RunC emit c (seeds, []) ([], cl') k) (inU : ∀ v ∈ cl', v ∈ U)
    (hD : ∀ v, (emit v).length ≤ D) (hC : ∀ v, c v ≤ C) :
    k ≤ seeds.length + U.length * (D + C) := by
  obtain ⟨new, e1, e2⟩ := runC_cost r
  have nd : cl'.Nodup := runC_nodup r List.nodup_nil
  have e1' : cl' = new := by simpa using e1
  subst e1'
  have len : cl'.length ≤ U.length := nodup_length_le cl' U nd inU
  have sum : ∀ L : List Nat, (L.map fun v => (emit v).length + c v).sum ≤ L.length * (D + C) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := hD a; have := hC a; omega
  have s1 := sum cl'
  have := Nat.mul_le_mul_right (D + C) len
  simp only [e2]
  omega

end

end LNF.Irreducible
