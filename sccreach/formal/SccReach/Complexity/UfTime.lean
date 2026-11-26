module

public import SccReach.Complexity.DeleteUpper
public import SccReach.Complexity.DeleteLower
public import SccReach.Complexity.InsertUpper
public import SccReach.Proof.Dynamic
public import SccReach.Proof.AmortUF

/-! X12: the true time of the union-find in the dynamic algorithm.

In the cost model of `doc/COST_MODEL.md` one `lp.find` costs one unit and `lp.union`, `lp.unmerge` cost nothing besides the set
elements they touch. The union-find is the repaired structure of X05 (`UnionFind.RUF`: union by rank, path compression), whose
amortized cost is settled by `UnionFind.RUF.Run.total_cost` (X11): `m` finds and unions visit at most `(3 alpha n + 5) m`
nodes. This file connects the two:

* the counters `Cost.ufu` (number of `lp.union` calls) and `Cost.unm` (entries reset by `lp.unmerge`) are bounded by `n` per
  update (`AddRun.uf_le`, `RemoveRun.uf_le`);
* `dynamic_uf_time`: for every dynamic run of `u` updates from the empty graph, the algorithm's cost (all units except the
  union-find nodes) plus the nodes visited by the repaired union-find when it executes the `lp.find` and `lp.union` calls of the
  run is at most `u * B + (3 alpha n + 5) * u * (B + n) + u * n` with `B = 16 (n^3 + n^2 + n)`.

So the unit-cost treatment of `lp.find` in the model is justified up to the factor `3 alpha(n) + 5` (a constant for every `n`
below `A_4(1)`, see `Ack.alpha_of_le_2047`), and no update is more than a polynomial factor away from its model cost. -/

namespace SccReach

public section

open Classical

namespace Complexity

variable {n : Nat}

theorem Cost.add_ufu (c d : Cost) : (c + d).ufu = c.ufu + d.ufu := rfl
theorem Cost.add_unm (c d : Cost) : (c + d).unm = c.unm + d.unm := rfl

theorem PropRun.uf_zero {var : Variant} {G : Digraph n} {R : VSet n} {st st2 : State n} {P V : VSet n} {c : Cost}
    (h : PropRun var G R st P V st2 c) : c.ufu = 0 ∧ c.unm = 0 := by
  induction h with
  | done _ => exact ⟨rfl, rfl⟩
  | step _ _ ih =>
    rw [Cost.add_ufu, Cost.add_unm]
    exact ⟨by simp [ih.1], by simp [ih.2]⟩

theorem SubRun.uf_zero {rv : RVariant} {G : Digraph n} {R : VSet n} {st st2 : State n} {P V : VSet n} {c : Cost}
    (h : SubRun rv G R st P V st2 c) : c.ufu = 0 ∧ c.unm = 0 := by
  induction h with
  | done _ => exact ⟨rfl, rfl⟩
  | step _ _ _ ih =>
    rw [Cost.add_ufu, Cost.add_unm]
    exact ⟨by simp [ih.1], by simp [ih.2]⟩

/-- The `lp.union` calls of the rebuild loop are at most the sizes of the pending components. -/
theorem RebuildRun.ufu_le {rv : RVariant} (hrv : rv ≠ RVariant.literal) {G : Digraph n} {sub : SubResult n}
    {s s2 : State n} {S Q : VSet n} {c : Cost} (h : RebuildRun rv G sub s S Q s2 c) :
    c.ufu ≤ sumOver Q (fun v => (sub.comp v).card) ∧ c.unm = 0 := by
  induction h with
  | done _ => exact ⟨Nat.zero_le _, rfl⟩
  | @step s' s2' S' Q' v c' hc _ ih =>
    obtain ⟨hv, _⟩ := rebuildCand_spec hrv hc
    have r1 := sumOver_remove Q' v hv (fun v => (sub.comp v).card)
    have hle : (VSet.ofPred fun w => w ∈ sub.comp v ∧ w ≠ v).card ≤ (sub.comp v).card := by
      apply VSet.card_mono
      intro w hw
      have hw' : w ∈ VSet.ofPred (fun w => w ∈ sub.comp v ∧ w ≠ v) := hw
      exact (VSet.mem_ofPred.1 hw').1
    rw [Cost.add_ufu, Cost.add_unm]
    refine ⟨?_, by simp [ih.2]⟩
    show c'.ufu + (VSet.ofPred fun w => w ∈ sub.comp v ∧ w ≠ v).card ≤ _
    omega

theorem card_eq_sumOver (A : VSet n) : A.card = sumOver A (fun _ => 1) := by
  unfold sumOver
  exact Digraph.card_eq_sum A

theorem rebuild_uf_le {rv : RVariant} (hrv : rv ≠ RVariant.literal) {G : Digraph n} {S0 : VSet n} {sub : SubResult n}
    (ok : SubOK G S0 sub) {s s2 : State n} {S : VSet n} {c : Cost} (h : RebuildRun rv G sub s S sub.roots s2 c) :
    c.ufu ≤ n ∧ c.unm = 0 := by
  obtain ⟨i1, i2⟩ := RebuildRun.ufu_le hrv h
  refine ⟨Nat.le_trans i1 ?_, i2⟩
  have e : sumOver sub.roots (fun v => (sub.comp v).card) = sumOver sub.roots (fun v => sumOver (sub.comp v) (fun _ => 1)) := by
    congr 1
    funext v
    exact card_eq_sumOver _
  rw [e]
  have := sumOver_disjoint sub.roots sub.comp (fun _ => 1) (fun v v' w hv hv' hw hw' => ok.comp_unique hv hv' hw hw')
  have hs : ((List.finRange n).map fun _ => 1).sum = n := by
    rw [Digraph.sum_const, List.length_finRange, Nat.mul_one]
  omega

theorem mergeCount_le (st : State n) (xc yc : Fin n) : mergeCount st xc yc ≤ n := VSet.card_le _

/-- **Insertion**: at most `n` calls of `lp.union` and none of `lp.unmerge`. -/
theorem AddRun.uf_le {var : Variant} {G : Digraph n} {x y : Fin n} {st st2 : State n} {c : Cost}
    (h : AddRun var G x y st st2 c) : c.ufu ≤ n ∧ c.unm = 0 := by
  cases h with
  | loopNoRoot _ _ => exact ⟨Nat.zero_le _, rfl⟩
  | loopRoot _ _ => exact ⟨Nat.zero_le _, rfl⟩
  | same _ _ => exact ⟨Nat.zero_le _, rfl⟩
  | noMerge _ _ _ hp =>
    have := PropRun.uf_zero hp
    rw [Cost.add_ufu, Cost.add_unm]
    exact ⟨by simp [this.1], by simp [this.2]⟩
  | merge _ _ _ hp =>
    have := PropRun.uf_zero hp
    rw [Cost.add_ufu, Cost.add_unm]
    refine ⟨?_, by simp [this.2]⟩
    simp only [this.1, Nat.zero_add]
    exact mergeCount_le _ _ _

/-- **Deletion**: at most `n` calls of `lp.union` and one `lp.unmerge` of at most `n` entries. -/
theorem RemoveRun.uf_le {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n} {x y : Fin n} {c : Cost}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) (h : RemoveRunFix G O x y st st2 c) :
    c.ufu ≤ n ∧ c.unm ≤ n := by
  cases h with
  | loopTrivial _ _ _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | loopOther _ _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | intact _ _ _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | split hne hf hcard hreb hsub =>
    have E := RebuildEnv.of_split hO hI hG hE
    obtain ⟨a1, a2⟩ := rebuild_uf_le RVariant.fixed_ne_literal E.ok hreb
    obtain ⟨b1, b2⟩ := SubRun.uf_zero hsub
    have hs : (seedCost RVariant.fixed G (sccOfX st x)).ufu = 0 ∧ (seedCost RVariant.fixed G (sccOfX st x)).unm = 0 :=
      ⟨rfl, rfl⟩
    have hr := VSet.card_le (sccOfX st x)
    simp only [Cost.add_ufu, Cost.add_unm]
    refine ⟨?_, ?_⟩
    · show _ + _ + (seedCost RVariant.fixed G (sccOfX st x)).ufu + 0 ≤ n
      omega
    · show _ + _ + (seedCost RVariant.fixed G (sccOfX st x)).unm + (sccOfX st x).card ≤ n
      omega
  | nosplit _ _ hsub =>
    have := SubRun.uf_zero hsub
    rw [Cost.add_ufu, Cost.add_unm]
    exact ⟨by simp [this.1], by simp [this.2]⟩

/-- The per-update bound `B n = 16 (n^3 + n^2 + n)`. -/
@[expose] def updBound (n : Nat) : Nat := 16 * (n * (n * n) + n * n + n)

theorem ins_bound {G : Digraph n} {x y : Fin n} {st st2 : State n} {c : Cost} (hI : Inv G st)
    (hrun : AddRun Variant.fixed (G.insertEdge x y) x y st st2 c) : c.total ≤ updBound n ∧ c.ufu ≤ n ∧ c.unm ≤ n := by
  have hn : 1 ≤ n := by have := x.isLt; omega
  have hnn : n * n ≤ n * (n * n) := Nat.le_mul_of_pos_left _ hn
  have hn2 : n ≤ n * n := Nat.le_mul_of_pos_left _ hn
  have h1 := addEdgeFix_cost_le hI hrun
  have h2 := Layered.edgeCount_le_sq (G.insertEdge x y)
  have h3 := AddRun.uf_le hrun
  unfold updBound
  refine ⟨by omega, h3.1, by omega⟩

theorem del_bound {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {x y : Fin n} {st st2 : State n} {c : Cost}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) (hrun : RemoveRunFix G O x y st st2 c) :
    c.total ≤ updBound n ∧ c.ufu ≤ n ∧ c.unm ≤ n := by
  have hn : 1 ≤ n := by have := x.isLt; omega
  have hnn : n * n ≤ n * (n * n) := Nat.le_mul_of_pos_left _ hn
  have hn2 : n ≤ n * n := Nat.le_mul_of_pos_left _ hn
  have h1 := removeEdgeFix_cost_le hO hI hG hE hrun
  have h2 := Layered.edgeCount_le_sq G
  have h3 := RemoveRun.uf_le hO hI hG hE hrun
  have h4 : n * G.edgeCount ≤ n * (n * n) := Nat.mul_le_mul_left _ h2
  unfold updBound
  refine ⟨by omega, h3.1, h3.2⟩

theorem StepRun.uf_bound {O : Oracle n} (hO : O.Good) {G : Digraph n} {st st2 : State n} {u : Dynamic.Upd n} {c : Cost}
    (hI : Inv G st) (h : Dynamic.StepRun Variant.fixed O G st u st2 c) :
    c.total ≤ updBound n ∧ c.ufu ≤ n ∧ c.unm ≤ n := by
  cases h with
  | ins hrun => exact ins_bound hI hrun
  | del hE hrun => exact del_bound hO hI rfl hE hrun
  | delMissing _ => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- **Per-run bounds for the corrected dynamic algorithm**: `u` updates cost at most `u * B n` units of the model, make at
most `u * (B n + n)` calls of `lp.find` or `lp.union` and reset at most `u * n` entries. -/
theorem DynRun.uf_bound {O : Oracle n} (hO : O.Good) {G G2 : Digraph n} {st st2 : State n} {us : List (Dynamic.Upd n)}
    {c : Cost} (hI : Inv G st) (h : Dynamic.DynRun Variant.fixed O G st us G2 st2 c) :
    c.total ≤ us.length * updBound n ∧ c.finds + c.ufu ≤ us.length * (updBound n + n) ∧ c.unm ≤ us.length * n := by
  induction h with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | @cons G' G2' st' st1 st2' u us' c1 c2 hs hr ih =>
    obtain ⟨a1, a2, a3⟩ := StepRun.uf_bound hO hI hs
    obtain ⟨b1, b2, b3⟩ := ih (hs.inv hO hI)
    have t1 : (c1 + c2).total = c1.total + c2.total := by
      simp only [Cost.total, Cost.add_scan, Cost.add_finds, Cost.add_union, Cost.add_diff, Cost.add_closure]
      omega
    have t2 : (c1 + c2).finds + (c1 + c2).ufu = (c1.finds + c1.ufu) + (c2.finds + c2.ufu) := by
      rw [Cost.add_finds, Cost.add_ufu]; omega
    have t3 : (c1 + c2).unm = c1.unm + c2.unm := rfl
    have f1 : c1.finds ≤ c1.total := by unfold Cost.total; omega
    have e1 : (us'.length + 1) * updBound n = us'.length * updBound n + updBound n := by rw [Nat.add_mul, Nat.one_mul]
    have e2 : (us'.length + 1) * (updBound n + n) = us'.length * (updBound n + n) + (updBound n + n) := by
      rw [Nat.add_mul, Nat.one_mul]
    have e3 : (us'.length + 1) * n = us'.length * n + n := by rw [Nat.add_mul, Nat.one_mul]
    rw [List.length_cons, t1, t2, t3, e1, e2, e3]
    refine ⟨by omega, by omega, by omega⟩

/-- **The dynamic algorithm with the true union-find cost.** From the empty graph, a run of `u` updates of the corrected
algorithms costs, in the units of the model, at most `u * B n`; and every execution of its `lp.find` and `lp.union` calls on the
repaired union-find (`UnionFind.RUF.Run`) visits at most `(3 alpha n + 5) * u * (B n + n)` nodes. In total
`c.total + visited + c.unm <= u * B + (3 alpha n + 5) * (u * (B + n)) + u * n`. -/
theorem dynamic_uf_time {O : Oracle n} (hO : O.Good) {G2 : Digraph n} {st2 : State n} {us : List (Dynamic.Upd n)} {c : Cost}
    (h : Dynamic.DynRun Variant.fixed O Digraph.empty (State.initial n) us G2 st2 c)
    {w : UnionFind.RUF n} {visited r : Nat}
    (hR : UnionFind.RUF.Run (UnionFind.RUF.init n) w visited (c.finds + c.ufu) r) :
    c.total + visited + c.unm ≤
      us.length * updBound n + (3 * Ack.alpha n + 5) * (us.length * (updBound n + n)) + us.length * n := by
  obtain ⟨a1, a2, a3⟩ := DynRun.uf_bound hO (initial_inv n) h
  have b1 := UnionFind.RUF.Run.total_cost hR
  have b2 : (3 * Ack.alpha n + 5) * (c.finds + c.ufu) ≤ (3 * Ack.alpha n + 5) * (us.length * (updBound n + n)) :=
    Nat.mul_le_mul_left _ a2
  omega

/-- **The dynamic algorithm in a set implementation with per-element cost `tau`** (COR-24, COR-17): with hash tables or arrays
`tau = 1`, with balanced trees `tau = log2 n + 1`. The set work (`scan`, `union`, `diff`, `closure`: elements touched) is charged
`tau` per element, the `lp.find`/`lp.union` calls are executed by the repaired union-find (their true cost, `visited` nodes) and
the unmerged entries cost one unit each. -/
theorem dynamic_time_tau {O : Oracle n} (hO : O.Good) {G2 : Digraph n} {st2 : State n} {us : List (Dynamic.Upd n)} {c : Cost}
    (h : Dynamic.DynRun Variant.fixed O Digraph.empty (State.initial n) us G2 st2 c) (tau : Nat)
    {w : UnionFind.RUF n} {visited r : Nat}
    (hR : UnionFind.RUF.Run (UnionFind.RUF.init n) w visited (c.finds + c.ufu) r) :
    tau * (c.scan + c.union + c.diff + c.closure) + visited + c.unm ≤
      tau * (us.length * updBound n) + (3 * Ack.alpha n + 5) * (us.length * (updBound n + n)) + us.length * n := by
  obtain ⟨a1, a2, a3⟩ := DynRun.uf_bound hO (initial_inv n) h
  have b1 := UnionFind.RUF.Run.total_cost hR
  have b2 : (3 * Ack.alpha n + 5) * (c.finds + c.ufu) ≤ (3 * Ack.alpha n + 5) * (us.length * (updBound n + n)) :=
    Nat.mul_le_mul_left _ a2
  have b3 : c.scan + c.union + c.diff + c.closure ≤ us.length * updBound n := by
    unfold Cost.total at a1
    omega
  have b4 : tau * (c.scan + c.union + c.diff + c.closure) ≤ tau * (us.length * updBound n) := Nat.mul_le_mul_left _ b3
  omega

end Complexity

end

end SccReach
