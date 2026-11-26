module

public import Dom.Decremental.Cover
public import Dom.Dataflow.Cost

/-! `SGL-ORIG` and `SGL-MON`: the weighted cost (round D07/D08, closing obligation 3).

The unit-cost model of PLAN.md: inspecting one predecessor costs `1`, a set operation (intersection, union,
comparison) costs `n + 1`.  A pop of `w` intersects the terms of its `indeg'(w)` reachable predecessors and
compares: `κ(w) = (indeg'(w) + 1)(n + 1)`.  A move of `w` re-adds dependents: `SGL-ORIG` scans every affected
vertex (`μ = |Aff|`), `SGL-MON` tests the monitored vertices with a set difference each
(`μ(w) = |monitor w|·(n+1)`).

With the proved pop bound `m(n+1)(m+1)+m` and the move bound `m(n+1)` (every move lowers the total rank, which
starts at `m(n+1)`), a run of either variant costs at most

  `(m(n+1)(m+1)+m)·(Δ+1)(n+1) + m(n+1)·M`,   `M = m` (ORIG), `m(n+1)` (MON),

with `Δ` the maximal in-degree of an affected vertex: polynomial, `O(m²·n²·Δ)` (`O(m²n³)` for `Δ ≤ n`).  It is
**not** `O(mn)` (ERRATA 4); the bound is an upper bound, not shown tight. -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

namespace Ctx

variable (C : Ctx n)

/-- The number of reachable predecessors of `w` after the deletion. -/
@[expose] noncomputable def indeg (w : Fin n) : Nat :=
  WL.cntP (List.finRange n) (fun q => C.Pred w q)

/-- The cost of a pop of `w`: one inspection and one set operation per predecessor, plus the comparison. -/
@[expose] noncomputable def popCost (w : Fin n) : Nat := (C.indeg w + 1) * (n + 1)

/-- The cost of the monitor scan after a move of `w` in `SGL-MON`. -/
@[expose] noncomputable def monCost (idx : List (Fin n)) (w : Fin n) : Nat :=
  WL.cntP idx (fun u => C.Mon w u) * (n + 1)

theorem popCost_le {w : Fin n} {Δ : Nat} (h : C.indeg w ≤ Δ) : C.popCost w ≤ (Δ + 1) * (n + 1) :=
  Nat.mul_le_mul_right _ (Nat.succ_le_succ h)

/-- **`SGL-ORIG` weighted cost.** -/
theorem orig_cost (idx : List (Fin n)) (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup) {Δ : Nat}
    (hΔ : ∀ w ∈ idx, C.indeg w ≤ Δ) {p c : Nat} {s' : WL.St (Fin n) (Option (Fin n → Prop))}
    (r : WL.Run Le C.Fo idx (origRd idx) (initSt idx) p c s') :
    ∃ k, WL.CRun Le C.Fo idx (origRd idx) C.popCost (fun _ => idx.length) (initSt idx) p c k s' ∧
      k ≤ (idx.length * (n + 1) * (idx.length + 1) + idx.length) * ((Δ + 1) * (n + 1)) +
        idx.length * (n + 1) * idx.length := by
  have := WL.run_cost (κ := C.popCost) (μ := fun _ => idx.length) (orig_sys C idx hidx hnd)
    (K := (Δ + 1) * (n + 1)) (M := idx.length) (fun w hw => C.popCost_le (hΔ w hw))
    (fun _ _ => Nat.le_refl _) (init_good C idx) r
  rw [pot_init, phi_init] at this
  exact this

/-- **`SGL-MON` weighted cost.** -/
theorem mon_cost (idx : List (Fin n)) (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup) {Δ : Nat}
    (hΔ : ∀ w ∈ idx, C.indeg w ≤ Δ) {p c : Nat} {s' : WL.St (Fin n) (Option (Fin n → Prop))}
    (r : WL.Run Le C.Fo idx (C.monRd idx) (initSt idx) p c s') :
    ∃ k, WL.CRun Le C.Fo idx (C.monRd idx) C.popCost (C.monCost idx) (initSt idx) p c k s' ∧
      k ≤ (idx.length * (n + 1) * (idx.length + 1) + idx.length) * ((Δ + 1) * (n + 1)) +
        idx.length * (n + 1) * (idx.length * (n + 1)) := by
  have := WL.run_cost (κ := C.popCost) (μ := C.monCost idx) (mon_sys C idx hidx hnd)
    (K := (Δ + 1) * (n + 1)) (M := idx.length * (n + 1)) (fun w hw => C.popCost_le (hΔ w hw))
    (fun w _ => Nat.mul_le_mul_right _ (WL.cntP_le _ idx)) (init_good C idx) r
  rw [pot_init, phi_init] at this
  exact this

end Ctx

end

end Dec

public section

variable {n : Nat} {G : Graph n} {r y z : Fin n}

/-- **`SGL-ORIG` for the deletion algorithm: every run has an accounting with the weighted cost bounded.** -/
theorem sgl_orig_cost (x : Fin n) (hy : IDom G r z y) (hy' : Reach (G.del x y) r y) {Δ : Nat}
    (hΔ : ∀ w ∈ affList G r y, (Dec.Ctx.ofDel x hy hy').indeg w ≤ Δ)
    {p c : Nat} {s' : WL.St (Fin n) (Option (Fin n → Prop))}
    (rn : WL.Run Dec.Le (Dec.Ctx.ofDel x hy hy').Fo (affList G r y) (Dec.origRd (affList G r y))
      (Dec.initSt (affList G r y)) p c s') :
    ∃ k, WL.CRun Dec.Le (Dec.Ctx.ofDel x hy hy').Fo (affList G r y) (Dec.origRd (affList G r y))
        (Dec.Ctx.ofDel x hy hy').popCost (fun _ => (affList G r y).length)
        (Dec.initSt (affList G r y)) p c k s' ∧
      k ≤ ((affList G r y).length * (n + 1) * ((affList G r y).length + 1) + (affList G r y).length) *
            ((Δ + 1) * (n + 1)) + (affList G r y).length * (n + 1) * (affList G r y).length := by
  have hidx : ∀ c, c ∈ affList G r y ↔ (Dec.Ctx.ofDel x hy hy').Aff c := fun c => mem_affList
  exact Dec.Ctx.orig_cost (Dec.Ctx.ofDel x hy hy') _ hidx affList_nodup hΔ rn

/-- **`SGL-MON` for the deletion algorithm: the weighted cost is bounded.** -/
theorem sgl_mon_cost (x : Fin n) (hy : IDom G r z y) (hy' : Reach (G.del x y) r y) {Δ : Nat}
    (hΔ : ∀ w ∈ affList G r y, (Dec.Ctx.ofDel x hy hy').indeg w ≤ Δ)
    {p c : Nat} {s' : WL.St (Fin n) (Option (Fin n → Prop))}
    (rn : WL.Run Dec.Le (Dec.Ctx.ofDel x hy hy').Fo (affList G r y)
      ((Dec.Ctx.ofDel x hy hy').monRd (affList G r y)) (Dec.initSt (affList G r y)) p c s') :
    ∃ k, WL.CRun Dec.Le (Dec.Ctx.ofDel x hy hy').Fo (affList G r y)
        ((Dec.Ctx.ofDel x hy hy').monRd (affList G r y))
        (Dec.Ctx.ofDel x hy hy').popCost ((Dec.Ctx.ofDel x hy hy').monCost (affList G r y))
        (Dec.initSt (affList G r y)) p c k s' ∧
      k ≤ ((affList G r y).length * (n + 1) * ((affList G r y).length + 1) + (affList G r y).length) *
            ((Δ + 1) * (n + 1)) +
          (affList G r y).length * (n + 1) * ((affList G r y).length * (n + 1)) := by
  have hidx : ∀ c, c ∈ affList G r y ↔ (Dec.Ctx.ofDel x hy hy').Aff c := fun c => mem_affList
  exact Dec.Ctx.mon_cost (Dec.Ctx.ofDel x hy hy') _ hidx affList_nodup hΔ rn

end

end Dom
