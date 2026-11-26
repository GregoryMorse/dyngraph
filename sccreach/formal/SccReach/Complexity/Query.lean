module

public import SccReach.Defs
public import SccReach.Spec.Offline
public import SccReach.Proof.UnionFind

/-! Constant-time cases and query cost (R33; COR-2, INT-15, the query part of INT-11, ALG-17, COR-8, E07).

* A self-loop update costs at most one unit and visits no component, in both algorithms (COR-2).
* A query is two `find`s and one hash lookup; with a root array (`find` is an array read) its cost is the constant 2,
  independent of `n` (INT-15, ABS-1).
* With the union-find of the paper (linking by argument order, no ranks) one `find` can follow `n - 1` parent pointers: the
  forest built by the unions `union(1,0), union(2,1), ..., union(n-1,n-2)` (each links the old root under the new vertex, the
  argument order of line 10 of Algorithm 1) has the vertex `0` at depth `n - 1`. Path compression repairs the vertex that was
  found, not the first query (COR-8, E07). That the printed Algorithm 1 never builds such a chain (its line 8 finds every
  merged vertex first, so the forest stays at depth 2) is the computational part of E07 (`evidence/R05`). -/

namespace SccReach

public section

open Classical

namespace Complexity

variable {n : Nat}

/-- **COR-2 (Algorithm 1).** The self-loop branches cost at most one unit and visit nothing. -/
theorem addRun_selfLoop_cost {var : Variant} {G : Digraph n} {x : Fin n} {st st2 : State n} {c : Cost}
    (h : AddRun var G x x st st2 c) : c.visits = 0 ∧ c.total ≤ 1 := by
  cases h with
  | loopNoRoot _ _ => exact ⟨rfl, by decide⟩
  | loopRoot _ _ => exact ⟨rfl, by decide⟩
  | same hne _ => exact absurd rfl hne
  | noMerge hne _ _ _ => exact absurd rfl hne
  | merge hne _ _ _ => exact absurd rfl hne

/-- **COR-2 (Algorithm 2, every variant).** The self-loop branches cost at most one unit and visit nothing. -/
theorem removeRun_selfLoop_cost {rv : RVariant} {G : Digraph n} {O : Oracle n} {x : Fin n} {st st2 : State n}
    {c : Cost} (h : RemoveRun rv G O x x st st2 c) : c.visits = 0 ∧ c.total ≤ 1 := by
  cases h with
  | loopTrivial _ _ _ => exact ⟨rfl, by decide⟩
  | loopOther _ _ => exact ⟨rfl, by decide⟩
  | intact hne _ _ => exact absurd rfl hne
  | split hne _ _ _ _ => exact absurd rfl hne
  | nosplit hne _ _ => exact absurd rfl hne

/-- **COR-2.** Self-loop handling is O(1) for insertions and deletions. -/
theorem selfLoop_cost_const :
    (∀ {var : Variant} {G : Digraph n} {x : Fin n} {st st2 : State n} {c : Cost},
        AddRun var G x x st st2 c → c.visits = 0 ∧ c.total ≤ 1) ∧
    (∀ {rv : RVariant} {G : Digraph n} {O : Oracle n} {x : Fin n} {st st2 : State n} {c : Cost},
        RemoveRun rv G O x x st st2 c → c.visits = 0 ∧ c.total ≤ 1) :=
  ⟨addRun_selfLoop_cost, removeRun_selfLoop_cost⟩

/-- Cost of the query `x ~> y` (`find y ∈ reach[find x]`): the two `find`s (`fc`: the cost of one `find`); the hash lookup is
free in the cost model (`doc/COST_MODEL.md`). -/
@[expose] def queryCost (fc : Fin n → Nat) (x y : Fin n) : Nat := fc x + fc y

/-- **INT-15 / ABS-1 (query part), root array.** The query is correct and, when `find` is an array read, costs 2, whatever
`n` is. -/
theorem query_cost_rootArray {G : Digraph n} {st : State n} (h : Inv G st) (x y : Fin n) :
    (st.query x y ↔ G.Reaches x y) ∧ queryCost (fun _ => 1) x y = 2 :=
  ⟨h.query_correct x y, rfl⟩

/-- **ALG-17.** The component of `v` and the vertices reachable from `v` are available as sets (their enumeration costs the
size of the answer): `scc[find v]` and `reach[find v]`. -/
theorem enumerate_correct {G : Digraph n} {st : State n} (h : Inv G st) (v : Fin n) :
    st.scc (st.find v) = G.sccOf v ∧ ∀ w, w ∈ st.reach (st.find v) ↔ ∃ u, st.find u = st.find v ∧ G.Reaches u w :=
  ⟨h.scc_correct v, fun w => by
    rw [h.reach_eq _ (h.find_mem_dom v)]⟩

end Complexity

namespace UnionFind

variable {n : Nat}

/-- `v` reaches its root after exactly `k` parent steps, and not before: the cost of `find v` without compression is `k`. -/
@[expose] def Depth (p : Fin n → Fin n) (v : Fin n) (k : Nat) : Prop :=
  iter p k v = root p v ∧ ∀ j, j < k → iter p j v ≠ root p v

theorem iter_succ' (p : Fin n → Fin n) (k : Nat) (v : Fin n) : iter p (k + 1) v = p (iter p k v) := by
  rw [iter_add p k 1 v]
  rfl

/-- The forest after the unions `union(1,0), union(2,1), ..., union(k,k-1)` starting from singletons (`union(a,b)` links the
root of `b` under the root of `a`, as `lp.union(x_c, v)` does at line 10 of Algorithm 1). -/
@[expose] noncomputable def chainUnions (n : Nat) : Nat → Fin n → Fin n
  | 0 => id
  | k + 1 => if h : k + 1 < n then link (chainUnions n k) ⟨k + 1, h⟩ ⟨k, by omega⟩ else chainUnions n k

theorem chain_wf (n : Nat) : ∀ k, WF (chainUnions n k) := by
  intro k
  induction k with
  | zero => exact fun v => ⟨v, Reach.refl _ v, rfl⟩
  | succ k ih =>
    by_cases hk : k + 1 < n
    · have e : chainUnions n (k + 1) = link (chainUnions n k) ⟨k + 1, hk⟩ ⟨k, by omega⟩ := by
        simp only [chainUnions, dif_pos hk]
      rw [e]
      exact (link_spec ih _ _).1
    · have e : chainUnions n (k + 1) = chainUnions n k := by
        simp only [chainUnions, dif_neg hk]
      rw [e]
      exact ih

theorem chain_val (n : Nat) : ∀ k, k < n → ∀ w : Fin n,
    (chainUnions n k w).val = if w.val < k then w.val + 1 else w.val := by
  intro k
  induction k with
  | zero =>
    intro _ w
    simp [chainUnions]
  | succ k ih =>
    intro hk w
    have ih' := ih (by omega)
    have e : chainUnions n (k + 1) = link (chainUnions n k) ⟨k + 1, hk⟩ ⟨k, by omega⟩ := by
      simp only [chainUnions, dif_pos hk]
    have hfk : chainUnions n k ⟨k, by omega⟩ = ⟨k, by omega⟩ := Fin.ext (by rw [ih']; simp)
    have hfk1 : chainUnions n k ⟨k + 1, hk⟩ = ⟨k + 1, hk⟩ := Fin.ext (by rw [ih']; simp)
    have hrk : root (chainUnions n k) ⟨k, by omega⟩ = ⟨k, by omega⟩ := root_eq (Reach.refl _ _) hfk
    have hrk1 : root (chainUnions n k) ⟨k + 1, hk⟩ = ⟨k + 1, hk⟩ := root_eq (Reach.refl _ _) hfk1
    rw [e]
    unfold link
    rw [hrk, hrk1]
    by_cases hwk : w.val = k
    · have : w = ⟨k, by omega⟩ := Fin.ext hwk
      rw [if_pos this]
      simp [hwk]
    · have : ¬ (w = ⟨k, by omega⟩) := fun h => hwk (congrArg Fin.val h)
      rw [if_neg this, ih' w]
      by_cases h1 : w.val < k
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

theorem chain_iter (n k : Nat) (hk : k < n) (z : Fin n) (hz : z.val = 0) :
    ∀ j, j ≤ k → (iter (chainUnions n k) j z).val = j := by
  intro j
  induction j with
  | zero =>
    intro _
    exact hz
  | succ j ih =>
    intro hj
    rw [iter_succ', chain_val n k hk, ih (by omega), if_pos (by omega)]

/-- **Worst-case find without ranks (COR-8, E07).** After the `n - 1` unions of the chain, the vertex `0` is at depth `n - 1`:
one `find` (a query) follows `n - 1` parent pointers. -/
theorem chain_depth (n : Nat) (hn : 1 ≤ n) :
    WF (chainUnions n (n - 1)) ∧ Depth (chainUnions n (n - 1)) ⟨0, hn⟩ (n - 1) := by
  have hk : n - 1 < n := by omega
  have hit := chain_iter n (n - 1) hk ⟨0, hn⟩ rfl
  have hfix : chainUnions n (n - 1) ⟨n - 1, hk⟩ = ⟨n - 1, hk⟩ :=
    Fin.ext (by rw [chain_val n _ hk]; simp)
  have hat : iter (chainUnions n (n - 1)) (n - 1) ⟨0, hn⟩ = ⟨n - 1, hk⟩ := Fin.ext (hit _ (Nat.le_refl _))
  have hroot : root (chainUnions n (n - 1)) ⟨0, hn⟩ = ⟨n - 1, hk⟩ := root_eq ⟨n - 1, hat⟩ hfix
  refine ⟨chain_wf n _, hat.trans hroot.symm, fun j hj heq => ?_⟩
  have h1 := hit j (by omega)
  rw [hroot] at heq
  have : (iter (chainUnions n (n - 1)) j ⟨0, hn⟩).val = n - 1 := by rw [heq]
  omega

/-- **COR-8 / E07 (Lean part).** For every `n ≥ 2` there is a forest reachable by `n - 1` unions in the argument order of
Algorithm 1, in which a single `find` takes `n - 1` steps: the worst case of one find is linear, not constant. -/
theorem unionFind_find_worst_linear (n : Nat) (hn : 2 ≤ n) :
    ∃ p : Fin n → Fin n, WF p ∧ ∃ z : Fin n, Depth p z (n - 1) ∧ n - 1 ≥ 1 :=
  ⟨chainUnions n (n - 1), (chain_depth n (by omega)).1, ⟨0, by omega⟩, (chain_depth n (by omega)).2, by omega⟩

/-- Path compression helps only the vertex that was found: afterwards `v` is at depth at most 1. -/
theorem compress_depth_le_one {p : Fin n → Fin n} (hwf : WF p) (v : Fin n) {k : Nat}
    (h : Depth (compress p v) v k) : k ≤ 1 := by
  obtain ⟨_, hroot⟩ := compress_spec hwf v
  have h1 : iter (compress p v) 1 v = root (compress p v) v := by
    rw [hroot v]
    show compress p v v = root p v
    unfold compress
    rw [if_pos (Reach.refl p v)]
  exact Nat.le_of_not_lt fun hk => h.2 1 hk h1

end UnionFind

end

end SccReach
