module

public import LNF.Irreducible.SglConvP

public section

/-! The Steensgaard-to-SGL converter (round M04, part 14): **the removal walks and the combined cost**.

Claim: `irred:inline:sgl_conversion` (cost half), FIXES I19.  Besides the memoized sweep (`memo_sweep_cost`) and the
reach-under runs (`reach_under_total_cost`), reparenting a body element `z` walks up its Steensgaard ancestor chain
to remove it from the cluster list that contains it (`ConvWalk`).  `ConvWalkN` counts the links of that walk; each
link is a Steensgaard parent link, so the walk has at most `rk + 1 ≤ 2n + 2` steps (`convWalkN_le`).  A vertex is
reparented at most once (P2e), so all removal walks of the sweep cost at most `n·W` (`removal_total_cost`).

`converter_cost` bundles the three charges of the converter, in the pseudo-code model of `ROUND_PLAN.md`:

* the memoized `checkx` table: exactly `n` steps (and every entry correct);
* seed scans and reach-under runs: at most `n + 3·((D+1)·m)`;
* removal walks: at most `n·W`.

The phase-B writes and cluster appends are one table operation per vertex, absorbed in the sweep's `n` steps. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The removal walk with its length (links followed). -/
inductive ConvWalkN (par0 : Nat → Option Nat) (c : CS) (w : Nat) : Nat → Nat → Nat → Prop
  | here {zp P : Nat} : par0 zp = some P → c.key P → c.cl P w → ConvWalkN par0 c w zp P 1
  | up {zp P P' s : Nat} : par0 zp = some P' → ¬ (c.key P' ∧ c.cl P' w) → ConvWalkN par0 c w P' P s →
      ConvWalkN par0 c w zp P (s + 1)

theorem convWalkN_iff {par0 : Nat → Option Nat} {c : CS} {w zp P : Nat} :
    ConvWalk par0 c w zp P ↔ ∃ s, ConvWalkN par0 c w zp P s := by
  constructor
  · intro h
    induction h with
    | here e k l => exact ⟨1, ConvWalkN.here e k l⟩
    | up e n _ ih =>
      obtain ⟨s, c⟩ := ih
      exact ⟨s + 1, ConvWalkN.up e n c⟩
  · rintro ⟨s, h⟩
    induction h with
    | here e k l => exact ConvWalk.here e k l
    | up e n _ ih => exact ConvWalk.up e n ih

namespace SglCtx
variable {g : SglCtx} {par0 : Nat → Option Nat}

/-- A removal walk follows Steensgaard parent links, so it has at most `rk + 1` steps. -/
theorem convWalkN_le (hP : ∀ z p, g.SteenPar z p → par0 z = p) {c : CS} {w zp P s : Nat}
    (h : ConvWalkN par0 c w zp P s) : s ≤ g.rk zp + 1 := by
  induction h with
  | here _ _ _ => omega
  | @up zp P P' s e _ _ ih =>
    obtain ⟨p', hp'⟩ := steenPar_exists (g := g) zp
    have e2 := hP zp p' hp'
    rw [e] at e2
    have : p' = some P' := e2.symm
    subst this
    have := steen_rank hp'
    omega

theorem convWalkN_depth (hP : ∀ z p, g.SteenPar z p → par0 z = p) {c : CS} {w zp P s : Nat}
    (h : ConvWalkN par0 c w zp P s) : s ≤ 2 * g.verts.length + 2 :=
  Nat.le_trans (convWalkN_le hP h) (by have := rk_le (g := g) zp; omega)

/-- **All removal walks of the sweep cost at most `n·W`**: a vertex is reparented once (P2e), and each walk has at
most `W` steps. -/
theorem removal_total_cost {W : Nat} {ord : List Nat} (hnd : ord.Nodup) :
    tsum (fun x => tsum (ind (g.SpecPar x) (fun _ => W)) g.verts) ord ≤ W * g.verts.length := by
  rw [sum_specPar_eq (fun _ => W) ord hnd]
  have b : tsum (ind (fun y => ∃ x, x ∈ ord ∧ g.SpecPar x y) (fun _ => W)) g.verts ≤ tsum (fun _ => W) g.verts :=
    tsum_mono g.verts (fun y _ => by
      unfold ind
      by_cases p : ∃ x, x ∈ ord ∧ g.SpecPar x y
      · simp only [p, ite_true]; exact Nat.le_refl _
      · simp only [p, ite_false]; exact Nat.zero_le _)
  have e : tsum (fun _ => W) g.verts = W * g.verts.length := by
    rw [← tsum_one, ← tsum_mul]
    exact tsum_congr _ (fun a _ => (Nat.mul_one W).symm)
  omega

/-- **The cost of the converter, itemized** (pseudo-code model).  With every `findLoopParent` climb at most `D`
links and every removal walk at most `W` steps (both `2n + 2` unconditionally, `climbN_depth`, `convWalkN_depth`):
the memoized table takes `n` steps and is correct, the seed scans and reach-under runs cost at most
`n + 3·((D+1)·m)`, and the removal walks at most `n·W`. -/
theorem converter_cost (hP : ∀ z p, g.SteenPar z p → par0 z = p) {D W : Nat}
    (hD : ∀ i z r s, g.ClimbN par0 i z r s → s ≤ D)
    (hW : ∀ (c : CS) w zp P s, ConvWalkN par0 c w zp P s → s ≤ W) {ord : List Nat} (hnd : ord.Nodup)
    (hcov : ∀ v, v ∈ ord ↔ v ∈ g.verts) {styp : Nat → Nat} :
    (∃ (t : List Nat) (tab : Nat → Nat) (n : Nat), (∀ v, v ∈ t ↔ v ∈ g.verts) ∧
      MemoRun (g.cIs par0 styp) (fun _ => 0) t tab n ∧ n = g.verts.length ∧
      ∀ d ∈ g.verts, ∃ s, ClimbTo (g.cIs par0 styp) d (tab d) s) ∧
    tsum (fun x => g.seedCost par0 x + tsum (ind (g.SpecPar x) (g.popCost par0 (g.lv x))) g.verts) ord ≤
      g.verts.length + 3 * ((D + 1) * g.edgeCount) ∧
    tsum (fun x => tsum (ind (g.SpecPar x) (fun _ => W)) g.verts) ord ≤ W * g.verts.length := by
  refine ⟨?_, reach_under_total_cost hP hD hnd hcov, removal_total_cost hnd⟩
  obtain ⟨t, mem, _, tab, n, run, hn, cl⟩ := memo_sweep_cost (g := g) (par0 := par0) (styp := styp) hP
  exact ⟨t, tab, n, mem, run, hn, cl⟩

/-- The converter cost with the unconditional depths `2n + 1` and `2n + 2`. -/
theorem converter_cost_depth (hP : ∀ z p, g.SteenPar z p → par0 z = p) {ord : List Nat} (hnd : ord.Nodup)
    (hcov : ∀ v, v ∈ ord ↔ v ∈ g.verts) {styp : Nat → Nat} :
    (∃ (t : List Nat) (tab : Nat → Nat) (n : Nat), (∀ v, v ∈ t ↔ v ∈ g.verts) ∧
      MemoRun (g.cIs par0 styp) (fun _ => 0) t tab n ∧ n = g.verts.length ∧
      ∀ d ∈ g.verts, ∃ s, ClimbTo (g.cIs par0 styp) d (tab d) s) ∧
    tsum (fun x => g.seedCost par0 x + tsum (ind (g.SpecPar x) (g.popCost par0 (g.lv x))) g.verts) ord ≤
      g.verts.length + 3 * ((2 * g.verts.length + 2) * g.edgeCount) ∧
    tsum (fun x => tsum (ind (g.SpecPar x) (fun _ => 2 * g.verts.length + 2)) g.verts) ord ≤
      (2 * g.verts.length + 2) * g.verts.length :=
  converter_cost hP (D := 2 * g.verts.length + 1) (W := 2 * g.verts.length + 2) (climbN_depth hP)
    (fun _ _ _ _ _ h => convWalkN_depth hP h) hnd hcov

/-! ### The end-to-end statement -/

/-- A level-sorted order of the vertices (`treeByLevel` from the deepest level) exists. -/
theorem level_order_exists (g : SglCtx) :
    ∃ ord : List Nat, ord.Nodup ∧ ord.Pairwise (fun a b => g.lv b ≤ g.lv a) ∧ ∀ v, v ∈ ord ↔ v ∈ g.verts := by
  let le : Nat → Nat → Bool := fun a b => decide (g.lv b ≤ g.lv a)
  have sorted : (g.verts.mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le := le)
      (fun a b c h1 h2 => by
        simp only [le, decide_eq_true_eq] at h1 h2 ⊢
        exact Nat.le_trans h2 h1)
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        omega) g.verts
  exact ⟨g.verts.mergeSort le, (List.mergeSort_perm g.verts le).nodup_iff.2 g.nodup,
    sorted.imp (fun h => by simpa [le] using h), fun v => List.mem_mergeSort⟩

/-- **`sgl_conversion_main`.** On every rooted graph (vertex `0` reserved for "no parent"), the Steensgaard arrays
exist, a level-sorted order exists, and the converter run over it exists and outputs exactly the specification
(parent `SpecPar`, cluster sets `SpecCl`, type); by `sgl_conversion_eq_direct` this is the direct SGL output. -/
theorem sgl_conversion_main (g : SglCtx) (h0 : 0 ∉ g.verts) :
    ∃ (par0 : Nat → Option Nat) (styp : Nat → Nat) (ord : List Nat),
      (∀ z p, g.SteenPar z p → par0 z = p) ∧ (∀ v t, g.StTyp v t → styp v = t) ∧
      ord.Nodup ∧ ord.Pairwise (fun a b => g.lv b ≤ g.lv a) ∧ (∀ v, v ∈ ord ↔ v ∈ g.verts) ∧
      ∃ c : CS, g.ConvRun par0 styp ord (cInit par0 styp) c ∧
        (∀ x ∈ g.verts, ∀ n', c.par x = some n' ↔ g.SpecPar n' x) ∧ (∀ h u, c.cl h u ↔ g.SpecCl h u) ∧
        (∀ v ∈ g.verts, c.typ v = if g.IrrMem 0 v then 3 else g.BaseT v) := by
  obtain ⟨par0, styp, hP, hT⟩ := steen_arrays_exist g
  obtain ⟨ord, nd, sorted, cov⟩ := level_order_exists g
  obtain ⟨c, run⟩ := conv_run_exists (par0 := par0) (styp := styp) hP hT ord (fun x hx => (cov x).1 hx) (cInit par0 styp)
  obtain ⟨p1, p2, p3⟩ := sgl_conversion_correct h0 hP hT nd sorted cov run
  exact ⟨par0, styp, ord, hP, hT, nd, sorted, cov, c, run, p1, p2, p3⟩

end SglCtx


end LNF.Irreducible
