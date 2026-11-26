module

public import Dom.Decremental.Cover
public import Dom.Decremental.TreeBound
public import Dom.Decremental.TreePair

/-! `SGL-TREE-MEET` is correct, terminating and bounded, unconditionally (round D09, part 8).

`tree_dec` (for any deletion context) and `sgl_tree_dec` (for the context of `do_dec_dom_sreedhar_gao_lee`:
`z = idom y`, `y` still reachable, affected set `{y} ∪ IDF(y)` at the level of `y`) state, for the repaired
loop of ERRATA 9:

* **termination** -- a run that empties the worklist exists, for every pop order;
* **bounds** -- every run has at most `|Aff|·n` acts and at most `|Aff| + acts·(|Aff|+1)` pops, with **no
  hypothesis**;
* **correctness** -- every run that empties the worklist leaves `par c` the immediate dominator of `c` in the
  graph after the deletion, for every affected `c`.

`tree_cost` is the unit-cost accounting of PLAN.md: a pop costs `(Δ+2)(n+1)` (a predecessor inspection costs 1,
the `lca` fold and the meet cost `n+1` each) and an act costs `(|Aff|+m_A)(n+1)` (the monitor scan of lines
238-247), with `Δ` the maximal in-degree and `m_A` the number of edges entering affected vertices. -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

namespace Ctx

variable {C : Ctx n}

/-- **Every run is bounded.** -/
theorem tree_bounds {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup)
    {s' : TS n} {p a : Nat} (r : TRun C (tinit C) p a s') :
    a ≤ idx.length * n ∧ p ≤ idx.length + a * (idx.length + 1) ∧
      p ≤ idx.length + idx.length * n * (idx.length + 1) := by
  have ha := trun_acts hidx r
  have hp := trun_pops hidx hnd tinv_init r
  have hc : WL.cntP idx (tinit C).wl = idx.length :=
    cntP_all (fun i hi => (hidx i).mp hi)
  rw [hc] at hp
  have h1 : p ≤ idx.length + a * (idx.length + 1) := by omega
  refine ⟨ha, h1, ?_⟩
  have := Nat.mul_le_mul_right (idx.length + 1) ha
  omega

/-- **The `SGL-TREE` pop bound is below the proved `SGL-ORIG`/`SGL-MON` pop bound `m (n+1)(m+1) + m`.**  The
repaired loop does at most `m + m·n·(m+1)` pops; the extra factor of `ORIG` is the `+1` per affected vertex. -/
theorem tree_pops_le_orig {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup)
    {s' : TS n} {p a : Nat} (r : TRun C (tinit C) p a s') :
    p ≤ idx.length * (n + 1) * (idx.length + 1) + idx.length := by
  have h := (tree_bounds hidx hnd r).2.2
  have : idx.length * n * (idx.length + 1) ≤ idx.length * (n + 1) * (idx.length + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ n))
  omega

/-- **Termination for every pop order:** some run empties the worklist. -/
theorem tree_total {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup) :
    ∃ p a s', TRun C (tinit C) p a s' ∧ ∀ i, ¬ s'.wl i := by
  have main : ∀ k, ∀ p a s, TRun C (tinit C) p a s →
      idx.length + idx.length * n * (idx.length + 1) - p = k → ∃ p a s', TRun C (tinit C) p a s' ∧
        ∀ i, ¬ s'.wl i := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro p a s r hk
      by_cases hw : ∃ i, s.wl i
      · obtain ⟨i, hi⟩ := hw
        obtain ⟨s', b, st⟩ := tprogress (trun_inv tinv_init r) hi
        have r' := TRun.snoc r st
        have hb := (tree_bounds hidx hnd r').2.2
        exact ih _ (by omega) _ _ _ r' rfl
      · exact ⟨p, a, s, r, fun i hi => hw ⟨i, hi⟩⟩
  exact main _ 0 0 _ (TRun.nil _) rfl

/-- **The tree-iterative loop with the repaired rule is correct, terminating and bounded.** -/
theorem tree_dec {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup) :
    (∃ p a s', TRun C (tinit C) p a s' ∧ ∀ i, ¬ s'.wl i) ∧
    (∀ p a s', TRun C (tinit C) p a s' →
      a ≤ idx.length * n ∧ p ≤ idx.length + a * (idx.length + 1) ∧
        p ≤ idx.length + idx.length * n * (idx.length + 1)) ∧
    (∀ p a s', TRun C (tinit C) p a s' → (∀ i, ¬ s'.wl i) →
      ∀ c, C.Aff c → IDom C.G' C.r (s'.par c) c) :=
  ⟨tree_total hidx hnd, fun _ _ _ r => tree_bounds hidx hnd r,
    fun _ _ _ r he c hc => (tree_final (trun_inv tinv_init r) he).2.2 c hc⟩

/-- The unit-cost model: the cost of a run of `p` pops and `a` acts, with `κ` per pop and `μ` per act. -/
@[expose] def treeCost (κ μ p a : Nat) : Nat := p * κ + a * μ

/-- **Cost.**  With the per-pop cost `κ = (Δ+2)(n+1)` and the per-act cost `μ = (m+m_A)(n+1)` of the unit-cost
model, every run costs at most `(m + m·n·(m+1))·κ + m·n·μ`, i.e. `O(m_A·n·...)` per update in the dense case
and a factor `|Aff|` below the proved bound of `SGL-ORIG` where `m_A` is small. -/
theorem tree_cost {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup) (Δ mA : Nat)
    {s' : TS n} {p a : Nat} (r : TRun C (tinit C) p a s') :
    treeCost ((Δ + 2) * (n + 1)) ((idx.length + mA) * (n + 1)) p a ≤
      treeCost ((Δ + 2) * (n + 1)) ((idx.length + mA) * (n + 1))
        (idx.length + idx.length * n * (idx.length + 1)) (idx.length * n) := by
  obtain ⟨ha, _, hp⟩ := tree_bounds hidx hnd r
  unfold treeCost
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ ha)

/-- **The sharper bounds of `SGL-TREE-MEET`, with no hypothesis:** every run has at most `|Aff|·n` acts and at most
`|Aff| + m_A·(n+1)` pops, where `m_A` is the number of reachable edges entering affected vertices. -/
theorem tree_bounds_pair {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup)
    {s' : TS n} {p a : Nat} (r : TRun C (tinit C) p a s') :
    a ≤ idx.length * n ∧ p ≤ idx.length + C.edgesA idx * (n + 1) :=
  ⟨trun_acts hidx r, tree_pops_pair hidx hnd r⟩

/-- **Cost with the sharper pop bound** (`O(m_A·n·Δ·n + |Aff|·n·(|Aff|+m_A)·n)`, i.e. `O(m n³)`), against the
proved `SGL-ORIG` bound `O(m² n³)`. -/
theorem tree_cost_pair {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup) (Δ mA : Nat)
    {s' : TS n} {p a : Nat} (r : TRun C (tinit C) p a s') :
    treeCost ((Δ + 2) * (n + 1)) ((idx.length + mA) * (n + 1)) p a ≤
      treeCost ((Δ + 2) * (n + 1)) ((idx.length + mA) * (n + 1))
        (idx.length + C.edgesA idx * (n + 1)) (idx.length * n) := by
  obtain ⟨ha, hp⟩ := tree_bounds_pair hidx hnd r
  unfold treeCost
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ ha)

end Ctx

end

end Dec

/-! ### The deletion algorithm -/

public section

variable {n : Nat} {G : Graph n} {r y z : Fin n}

/-- **`SGL-TREE` (repaired rule TREE-MEET, ERRATA 9) is correct, terminating and bounded,
unconditionally.**  After deleting `(x, y)` with `z = idom y` and `y` still reachable: some run of the
tree-iterative loop empties the worklist, every run has at most `|Aff|·n` acts and `|Aff| + acts·(|Aff|+1)`
pops, and every run that empties the worklist leaves every affected vertex `c` (`{y} ∪ IDF(y)` at the level of
`y`) with live parent `par c` the immediate dominator of `c` in the graph after the deletion. -/
theorem sgl_tree_dec (x : Fin n) (hy : IDom G r z y) (hy' : Reach (G.del x y) r y) :
    (∃ (p a : Nat) (s' : Dec.TS n), Dec.TRun (Dec.Ctx.ofDel x hy hy') (Dec.tinit (Dec.Ctx.ofDel x hy hy')) p a s' ∧
      ∀ i, ¬ s'.wl i) ∧
    (∀ (p a : Nat) (s' : Dec.TS n), Dec.TRun (Dec.Ctx.ofDel x hy hy') (Dec.tinit (Dec.Ctx.ofDel x hy hy')) p a s' →
      a ≤ (affList G r y).length * n ∧
        p ≤ (affList G r y).length + a * ((affList G r y).length + 1) ∧
        p ≤ (affList G r y).length +
          (affList G r y).length * n * ((affList G r y).length + 1)) ∧
    (∀ (p a : Nat) (s' : Dec.TS n), Dec.TRun (Dec.Ctx.ofDel x hy hy') (Dec.tinit (Dec.Ctx.ofDel x hy hy')) p a s' →
      (∀ i, ¬ s'.wl i) → ∀ c, (Idf G r y c ∧ sdomCnt G r c = sdomCnt G r y) →
        IDom (G.del x y) r (s'.par c) c) := by
  have hidx : ∀ c, c ∈ affList G r y ↔ (Dec.Ctx.ofDel x hy hy').Aff c := fun c => mem_affList
  exact Dec.Ctx.tree_dec (C := Dec.Ctx.ofDel x hy hy') hidx affList_nodup

/-- **`SGL-TREE-MEET`, the sharper pop bound, for the deletion algorithm:** every run has at most `|Aff|·n` acts
and at most `|Aff| + m_A·(n+1)` pops, with `m_A` the number of reachable edges entering the affected set. -/
theorem sgl_tree_pairs (x : Fin n) (hy : IDom G r z y) (hy' : Reach (G.del x y) r y)
    (p a : Nat) (s' : Dec.TS n)
    (run : Dec.TRun (Dec.Ctx.ofDel x hy hy') (Dec.tinit (Dec.Ctx.ofDel x hy hy')) p a s') :
    a ≤ (affList G r y).length * n ∧
      p ≤ (affList G r y).length +
        (Dec.Ctx.ofDel x hy hy').edgesA (affList G r y) * (n + 1) := by
  have hidx : ∀ c, c ∈ affList G r y ↔ (Dec.Ctx.ofDel x hy hy').Aff c := fun c => mem_affList
  exact Dec.Ctx.tree_bounds_pair (C := Dec.Ctx.ofDel x hy hy') hidx affList_nodup run

end

end Dom
