module

public import LNF.Irreducible.SglConvO

public section

/-! The Steensgaard-to-SGL converter (round M04, part 13): **`reach_under_total_cost`**.

Claim: `irred:inline:sgl_conversion` (cost half), FIXES I19: the converter's region work is `O(m·depth)`, in
addition to the `O(n)` memoized sweep of `SglConvN`.

* `climbN_depth`: every `findLoopParent` climb follows at most `2n + 1` parent links (the rank of the Steensgaard
  forest), so the symbolic depth `D` of the bound can always be instantiated with `2n + 1`;
* `reach_run_cost`: for the converter's loop at the vertex `x`, every instrumented run costs exactly the sum of
  the pop costs of `SpecPar x` (its body, `conv_body_iff`); `reach_run_exists`: such a run exists;
* `reach_under_total_cost`: summed over the sweep, the seed scans and reach-under runs cost at most
  `n + 3·((D + 1)·m)`: the bodies of distinct headers are disjoint (P2e), a vertex is popped once overall, and
  `Σ_y rdeg y ≤ 2m` (`rdeg_sum`). -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable {g : SglCtx} {par0 : Nat → Option Nat}

theorem climbN_rank (hP : ∀ z p, g.SteenPar z p → par0 z = p) {i z r s : Nat} (h : g.ClimbN par0 i z r s) :
    s ≤ g.rk z := by
  induction h with
  | stop _ => exact Nat.zero_le _
  | @step z p r s e _ _ ih =>
    obtain ⟨p', hp'⟩ := steenPar_exists (g := g) z
    have e2 := hP z p' hp'
    rw [e] at e2
    have : p' = some p := e2.symm
    subst this
    have := steen_rank hp'
    omega

/-- **Every `findLoopParent` climb has at most `2n + 1` links.** -/
theorem climbN_depth (hP : ∀ z p, g.SteenPar z p → par0 z = p) :
    ∀ i z r s, g.ClimbN par0 i z r s → s ≤ 2 * g.verts.length + 1 :=
  fun _ z _ _ h => Nat.le_trans (climbN_rank hP h) (rk_le z)

theorem body_mem (hP : ∀ z p, g.SteenPar z p → par0 z = p) {x : Nat} (hx : x ∈ g.verts) :
    ∀ v, RUIn.Body (g.RConv par0 (g.lv x)) x (g.cSeeds par0 x) v → v ∈ g.verts := by
  intro v h
  exact nl_mem hx ((conv_body_iff par0 hP hx v).1 h).1

/-- **The cost of one reach-under run is the sum of the pop costs of its body `SpecPar x`.** -/
theorem reach_run_cost (hP : ∀ z p, g.SteenPar z p → par0 z = p) {x : Nat} (hx : x ∈ g.verts)
    {B : Nat → Prop} {c : Nat}
    (r : RUIn.RunC (g.RConv par0 (g.lv x)) x (g.popCost par0 (g.lv x)) (g.cSeeds par0 x)
      (fun _ => False) (fun _ => False) B c) :
    c = tsum (ind (g.SpecPar x) (g.popCost par0 (g.lv x))) g.verts := by
  have t := ru_runC_total _ _ _ g.verts g.nodup (body_mem hP hx) r
  have fin := ru_run_final _ _ (RUIn.runC_run r)
  rw [t]
  exact tsum_ind_congr _ _ (fun v => (fin v).trans (conv_body_iff par0 hP hx v))

/-- A costed run exists. -/
theorem reach_run_exists (hP : ∀ z p, g.SteenPar z p → par0 z = p) {x : Nat} (hx : x ∈ g.verts) :
    ∃ (B : Nat → Prop) (c : Nat), RUIn.RunC (g.RConv par0 (g.lv x)) x (g.popCost par0 (g.lv x))
      (g.cSeeds par0 x) (fun _ => False) (fun _ => False) B c := by
  obtain ⟨B, r, _⟩ := ru_program (g.RConv par0 (g.lv x)) x (g.cSeeds par0 x) g.verts (body_mem hP hx)
  obtain ⟨c, rc⟩ := RUIn.run_runC (g.popCost par0 (g.lv x)) r
  exact ⟨B, c, rc⟩

theorem sum_specPar_eq (f : Nat → Nat) :
    ∀ xs : List Nat, xs.Nodup →
      tsum (fun x => tsum (ind (g.SpecPar x) f) g.verts) xs =
        tsum (ind (fun y => ∃ x, x ∈ xs ∧ g.SpecPar x y) f) g.verts := by
  intro xs
  induction xs with
  | nil =>
    intro _
    have e : tsum (ind (fun y => ∃ x, x ∈ ([] : List Nat) ∧ g.SpecPar x y) f) g.verts =
        tsum (ind (fun _ => False) f) g.verts :=
      tsum_ind_congr f g.verts (by
        intro a
        constructor
        · intro h
          obtain ⟨x, m, _⟩ := h
          cases m
        · intro h
          exact h.elim)
    rw [e, tsum_ind_false]
    rfl
  | cons x0 xs ih =>
    intro nd
    have nd' := List.nodup_cons.1 nd
    have e : tsum (ind (fun y => ∃ x, x ∈ x0 :: xs ∧ g.SpecPar x y) f) g.verts =
        tsum (ind (fun y => g.SpecPar x0 y ∨ ∃ x, x ∈ xs ∧ g.SpecPar x y) f) g.verts :=
      tsum_ind_congr f g.verts (by
        intro a
        constructor
        · intro h
          obtain ⟨x, m, sp⟩ := h
          rcases List.mem_cons.mp m with e | e
          · exact Or.inl (e ▸ sp)
          · exact Or.inr ⟨x, e, sp⟩
        · intro h
          rcases h with sp | h
          · exact ⟨x0, List.mem_cons_self, sp⟩
          · obtain ⟨x, m, sp⟩ := h
            exact ⟨x, List.mem_cons_of_mem _ m, sp⟩)
    have dis : ∀ a ∈ g.verts, g.SpecPar x0 a → (∃ x, x ∈ xs ∧ g.SpecPar x a) → False := by
      intro a ha sp h
      obtain ⟨x, m, sp'⟩ := h
      have e := specPar_unique ha sp sp'
      exact nd'.1 (e ▸ m)
    rw [e, tsum_ind_or f g.verts dis]
    show tsum (ind (g.SpecPar x0) f) g.verts + tsum (fun x => tsum (ind (g.SpecPar x) f) g.verts) xs = _
    rw [ih nd'.2]

/-- **`reach_under_total_cost`.** The seed scans and reach-under runs of the whole sweep cost at most
`n + 3·((D+1)·m)` when every climb has at most `D` links. -/
theorem reach_under_total_cost (hP : ∀ z p, g.SteenPar z p → par0 z = p) {D : Nat}
    (hD : ∀ i z r s, g.ClimbN par0 i z r s → s ≤ D) {ord : List Nat} (hnd : ord.Nodup)
    (hcov : ∀ v, v ∈ ord ↔ v ∈ g.verts) :
    tsum (fun x => g.seedCost par0 x + tsum (ind (g.SpecPar x) (g.popCost par0 (g.lv x))) g.verts) ord ≤
      g.verts.length + 3 * ((D + 1) * g.edgeCount) := by
  rw [tsum_add]
  have perm : ord.Perm g.verts := (List.perm_ext_iff_of_nodup hnd g.nodup).2 hcov
  -- seeds
  have seeds : tsum (g.seedCost par0) ord ≤ (D + 1) * g.edgeCount := by
    have a : tsum (g.seedCost par0) ord ≤ tsum (fun x => (D + 1) * g.indeg x) ord :=
      tsum_mono ord (fun x _ => scan_le hD (g.lv x) x)
    have a1 : tsum (fun x => (D + 1) * g.indeg x) ord = (D + 1) * g.edgeCount := by
      rw [tsum_mul]
      unfold edgeCount
      rw [tsum_perm perm]
    omega
  -- pops
  let pb : Nat → Nat := fun y => 1 + (D + 1) * g.rdeg y
  have b1 : tsum (fun x => tsum (ind (g.SpecPar x) (g.popCost par0 (g.lv x))) g.verts) ord ≤
      tsum (fun x => tsum (ind (g.SpecPar x) pb) g.verts) ord := by
    refine tsum_mono ord (fun x _ => tsum_mono g.verts (fun y _ => ?_))
    unfold ind
    by_cases p : g.SpecPar x y
    · simp only [p, ite_true]
      exact pop_le hD (g.lv x) y
    · simp only [p, ite_false]
      exact Nat.le_refl _
  rw [sum_specPar_eq pb ord hnd] at b1
  have b2 : tsum (ind (fun y => ∃ x, x ∈ ord ∧ g.SpecPar x y) pb) g.verts ≤ tsum pb g.verts :=
    tsum_mono g.verts (fun y _ => by
      unfold ind
      by_cases p : ∃ x, x ∈ ord ∧ g.SpecPar x y
      · simp only [p, ite_true]; exact Nat.le_refl _
      · simp only [p, ite_false]; exact Nat.zero_le _)
  have b3 : tsum pb g.verts = g.verts.length + (D + 1) * tsum g.rdeg g.verts := by
    have : tsum pb g.verts = tsum (fun _ => 1) g.verts + tsum (fun y => (D + 1) * g.rdeg y) g.verts :=
      tsum_add g.verts
    rw [this, tsum_one, tsum_mul]
  have b4 := Nat.mul_le_mul_left (D + 1) (rdeg_sum (g := g))
  have b5 := Nat.mul_left_comm (D + 1) 2 g.edgeCount
  omega

/-- The total cost with the unconditional depth `D = 2n + 1`. -/
theorem reach_under_total_cost_depth (hP : ∀ z p, g.SteenPar z p → par0 z = p) {ord : List Nat}
    (hnd : ord.Nodup) (hcov : ∀ v, v ∈ ord ↔ v ∈ g.verts) :
    tsum (fun x => g.seedCost par0 x + tsum (ind (g.SpecPar x) (g.popCost par0 (g.lv x))) g.verts) ord ≤
      g.verts.length + 3 * ((2 * g.verts.length + 2) * g.edgeCount) :=
  reach_under_total_cost hP (D := 2 * g.verts.length + 1) (climbN_depth hP) hnd hcov

end SglCtx

end LNF.Irreducible
