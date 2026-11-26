module

public import LNF.Irreducible.FallbackCost
import LNF.Irreducible.RecordSize
import LNF.Irreducible.CompleteUpdate
public import LNF.Irreducible.FallbackState

public section

/-! The certified recomputation fallback, assembled (`irred:thm:fallback`).

The theorem says: the variant that runs the proved non-adopting routines on DFS-preserving updates and
recomputes the maintained state from Definition `def:collapse` on every tree-restructuring update maintains
I1--I4 unconditionally, at per-update worst case `O(n(n + m + R_after)) ⊆ O(n(n+m) + n²m)` for the
recomputation.

* the recomputation: `recompute C verts O` represents the configuration (`rep_recompute`), so I1, I3, I4 hold
  with no repair-pass theorem (`fallback_invariants`; I2 is its first conjunct);
* `fallback_variant`: a costed worklist execution of the recomputation exists, and every one costs at most
  `n(n + 2(m + R))`, which is at most `n(n + 2m) + 2n²m` since `R ≤ n m` (`recSize_le`);
* the non-recomputing branch: the driver run from an `Exact` state ends `Exact` (`inc_exact`, `dec_exact`)
  and a run exists (`inc_total`, `dec_total`); on DFS-preserving updates it is the proved routine
  (`C'.jungle = C.jungle`, the `IncBackend`/`DecBackend` shapes).
The bound is stated in the paper's parameters `n = |V|`, `m` the edge count and `R` the stored-record total;
no cost assumption is used. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The recomputation fallback: representation, costed existence, and the polynomial bound. -/
theorem fallback_variant (C : NConf Nat) (verts O : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (hperm : O.Perm verts) (vnd : verts.Nodup) :
    Rep C verts O (recompute C verts O) ∧
    (∃ K, CollapseCost (Flow.ofConfiguration C verts) CState.init O K) ∧
    ∀ K, CollapseCost (Flow.ofConfiguration C verts) CState.init O K →
      K ≤ verts.length * (verts.length + 2 * (edgeCount C verts +
        recSize (KK C verts O) verts O)) ∧
      recSize (KK C verts O) verts O ≤ verts.length * edgeCount C verts ∧
      K ≤ verts.length * (verts.length + 2 * edgeCount C verts) +
        2 * (verts.length * (verts.length * edgeCount C verts)) := by
  classical
  have good := ofConfiguration_good C verts edgeIn parentIn
  have hl : O.length = verts.length := hperm.length_eq
  refine ⟨rep_recompute C verts O, ?_, fun K c => ?_⟩
  · obtain ⟨K, c⟩ := collapseCost_exists (Flow.ofConfiguration C verts) good memO sort O [] rfl
    exact ⟨K, c⟩
  · have main := fallback_cost C verts O edgeIn parentIn memO sort hperm vnd c
    have rs := recSize_le (C := C) (verts := verts) (O := O) edgeIn parentIn memO sort
    rw [hl] at main rs
    refine ⟨main, rs, ?_⟩
    have step : verts.length * (verts.length + 2 * (edgeCount C verts +
        recSize (KK C verts O) verts O)) ≤
        verts.length * (verts.length + 2 * (edgeCount C verts + verts.length * edgeCount C verts)) :=
      Nat.mul_le_mul_left _ (by omega)
    have eq : verts.length * (verts.length + 2 * (edgeCount C verts +
        verts.length * edgeCount C verts)) =
        verts.length * (verts.length + 2 * edgeCount C verts) +
        2 * (verts.length * (verts.length * edgeCount C verts)) := by
      generalize verts.length = n
      generalize edgeCount C verts = m
      have h1 : n + 2 * (m + n * m) = (n + 2 * m) + 2 * (n * m) := by omega
      rw [h1, Nat.mul_add, Nat.mul_left_comm n 2]
    omega

end LNF.Irreducible
