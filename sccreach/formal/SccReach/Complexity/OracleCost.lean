module

public import SccReach.Complexity.UfTime
public import SccReach.Complexity.AllSources
public import SccReach.Proof.NuutilaWork

/-! X18: the oracle cost (E29).  The SCC subroutine of Algorithm 2 is the repaired `nuutila_reach_scc` on the sub-graph
`G.subGraph S` with `subg = S`.  Its counted work (`Nuutila.nuutilaC`, `NuutilaWork.lean`) is at most `3 n + (3 n + 2) m`
(`m` the edges of `G`), so the cost that the model charged for the oracle (`closureCost`, at most `n + (n + 1) m`, see
`closureCost_le`) is not a stipulation: a real machine stays within the same order, `O(n m)`.  `removeEdgeFix_cost_machine`
replaces the stipulated charge by the machine's work in the deletion bound of Section 4. -/

namespace SccReach

public section

open Classical

namespace Complexity

variable {n : Nat}

theorem sumF_mul_left (K : Nat) (f : Fin n → Nat) : Amort.sumF (fun u => K * f u) = K * Amort.sumF f := by
  unfold Amort.sumF
  generalize List.finRange n = U
  induction U with
  | nil => simp
  | cons a U ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- The work of the repaired Nuutila algorithm on the sub-graph `H` restricted to `S`. -/
@[expose] noncomputable def nuutilaOn (H : Digraph n) (S : VSet n) : Nat :=
  (Nuutila.nuutilaC (succL H) (fun v => decide (v ∈ S))).2

/-- **The oracle cost is `O(n m)`.** -/
theorem nuutilaOn_work_le (G : Digraph n) (S : VSet n) : nuutilaOn (G.subGraph S) S ≤ 3 * n + (3 * n + 2) * G.edgeCount := by
  have h := Nuutila.nuutila_work_le (succL (G.subGraph S)) (fun v => decide (v ∈ S))
  have hsub : ∀ w, ((G.subGraph S).succ w).card ≤ (G.succ w).card := by
    intro w
    apply VSet.card_mono
    intro z hz
    have h1 : Digraph.Edge (G.subGraph S) w z := hz
    exact ((Digraph.edge_subGraph G S w z).1 h1).1
  have h2 : Amort.sumF (fun u => if decide (u ∈ S) = true then 3 + (3 * n + 2) * (succL (G.subGraph S) u).length else 0) ≤
      Amort.sumF (fun u => 3 + (3 * n + 2) * (G.succ u).card) := by
    apply Amort.sumF_le
    intro u
    rw [length_succL]
    by_cases hu : u ∈ S
    · simp only [hu, decide_true, if_true]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hsub u)) _
    · simp [hu]
  have h3 : Amort.sumF (fun u : Fin n => 3 + (3 * n + 2) * (G.succ u).card) = 3 * n + (3 * n + 2) * G.edgeCount := by
    rw [Amort.sumF_add, sumF_mul_left]
    have : Amort.sumF (fun _ : Fin n => 3) = n * 3 := by
      unfold Amort.sumF
      rw [Digraph.sum_const, List.length_finRange]
    have h4 : Amort.sumF (fun a => (G.succ a).card) = G.edgeCount := rfl
    rw [this, h4]
    omega
  unfold nuutilaOn
  omega

theorem Cost.closure_le_total (c : Cost) : c.closure ≤ c.total := by
  unfold Cost.total
  omega

/-- **Section 4, deletion, with the oracle's real work.** The charge `closure` of the model is replaced by the work of the
repaired Nuutila machine on the sub-graph of the old component: the total is still `O(n m + n^2)`. -/
theorem removeEdgeFix_cost_machine {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n} {x y : Fin n}
    {c : Cost} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)
    (h : RemoveRunFix G O x y st st2 c) :
    (c.total - c.closure) + nuutilaOn (G.subGraph (sccOfX st x)) (sccOfX st x) ≤
      16 * (n * G.edgeCount + n * n + n) + (3 * n + (3 * n + 2) * G.edgeCount) := by
  have h1 := (removeEdgeFix_cost_le hO hI hG hE h).1
  have h2 := nuutilaOn_work_le G (sccOfX st x)
  omega

end Complexity

end

end SccReach
