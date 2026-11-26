module

public import Dom.Decremental.Cover
public import Dom.Decremental.TreeDec
public import Dom.Decremental.Final
public import Dom.Inc.Update

/-! Discovery of the affected set for a deletion, and the dissertation capstone (round D09, closing).

`do_dec_dom_sreedhar_gao_lee` first removes `(x, y)` from `jsucc` and then runs `compute_idf` on the *old*
dominator tree and the remaining J-edges, starting from `y`; the affected set is the part of the result at the
level of `y` (`Dec.Ctx.ofDel` uses `Idf G r y` at that level).

* `dec_discovery` -- the piggy-bank run over the J-edges *without* `(x, y)` terminates in at most `3 n` steps with
  work at most `Σ_t 2 (1 + wt t)` (linear in the DJ graph) and its result is exactly `{y} ∪ IDF(y)`: the removed
  edge only enters `y`, which is in the closure anyway (`idfA_minus`);
* `sgl_dec_main` -- **the decremental update of the dissertation, in one statement**: discovery (above), the
  repaired tree-iterative loop (termination, act/pop bounds, final parents are the new immediate dominators for
  every run) and the exact tree/J-edge update. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r x y z w : Fin n}

/-- The J-edge relation without the deleted edge `(x, y)`. -/
@[expose] def JMinus (J : Fin n → Fin n → Prop) (x y : Fin n) : Fin n → Fin n → Prop :=
  fun p w => J p w ∧ ¬ (p = x ∧ w = y)

/-- Removing a J-edge into the start vertex `y` is harmless: `y` is in the closure anyway. -/
theorem idfA_minus (J : Fin n → Fin n → Prop) (lv : Fin n → Nat) :
    PB.IdfA (IDom G r) (JMinus J x y) lv y w ↔ PB.IdfA (IDom G r) J lv y w := by
  constructor
  · intro h
    induction h with
    | base => exact PB.IdfA.base
    | @step a w0 hIa hdf ih =>
      obtain ⟨t, hsub, hj, hl⟩ := hdf
      exact PB.IdfA.step ih ⟨t, hsub, hj.1, hl⟩
  · intro h
    induction h with
    | base => exact PB.IdfA.base
    | @step a w0 hIa hdf ih =>
      obtain ⟨t, hsub, hj, hl⟩ := hdf
      by_cases hxy : t = x ∧ w0 = y
      · rw [hxy.2]; exact PB.IdfA.base
      · exact PB.IdfA.step ih ⟨t, hsub, ⟨hj, hxy⟩, hl⟩

/-- **`compute_idf` for a deletion.**  Some run from the initial state terminates in at most `3 n` steps, its
result is `{y} ∪ IDF(y)` of the old graph, and its work is at most `Σ_t 2 (1 + wt t)`. -/
theorem dec_discovery (x : Fin n) (hy : Reach G r y) (wt : Fin n → Nat) :
    ∃ k s, PB.Run (IDom G r) (JMinus (JEdge G r) x y) (sdomCnt G r) y (PB.init (sdomCnt G r y) y) s k ∧
      k ≤ 3 * n ∧ (∀ w, Idf G r y w ↔ (w = y ∨ s.idf w)) ∧ PB.work wt s ≤ PB.workBound wt := by
  obtain ⟨k, s, rn, hk, _, hfin, hw⟩ :=
    PB.compute_idf_spec (Ch := IDom G r) (Jx := JMinus (JEdge G r) x y) (lv := sdomCnt G r) (y := y) wt
  refine ⟨k, s, rn, hk, fun w => ?_, hw⟩
  rw [← hfin w, idfA_minus, idfA_iff_idf hy]

/-- **The decremental update of the dissertation (`SGL-TREE-MEET`), in one statement.**  Deleting `(x, y)` with
`z = idom y` and `y` still reachable:

1. discovery: `compute_idf` on the old tree minus `(x, y)` terminates in `≤ 3n` steps with linear work, and its
   result at the level of `y` is the affected predicate `Aff` of the loop;
2. loop: some run empties the worklist; every run has at most `|Aff|·n` moving steps and at most
   `|Aff| + m_A·(n+1)` pops (also `≤ |Aff| + |Aff|·n·(|Aff|+1)`); every run that empties the worklist leaves
   `par c =` the new immediate dominator of every affected `c`;
3. update: for every such run the new immediate dominators and J-edges of all reachable non-root vertices are
   those of the updated structure (`lp` = live parent). -/
theorem sgl_dec_main (x : Fin n) (hy : IDom G r z y) (hy' : Reach (G.del x y) r y) (wt : Fin n → Nat) :
    (∃ k s, PB.Run (IDom G r) (JMinus (JEdge G r) x y) (sdomCnt G r) y (PB.init (sdomCnt G r y) y) s k ∧
      k ≤ 3 * n ∧ PB.work wt s ≤ PB.workBound wt ∧
      ∀ w, (Dec.Ctx.ofDel x hy hy').Aff w ↔ ((w = y ∨ s.idf w) ∧ sdomCnt G r w = sdomCnt G r y)) ∧
    (∃ (p a : Nat) (s' : Dec.TS n), Dec.TRun (Dec.Ctx.ofDel x hy hy') (Dec.tinit (Dec.Ctx.ofDel x hy hy')) p a s' ∧
      ∀ i, ¬ s'.wl i) ∧
    (∀ (p a : Nat) (s' : Dec.TS n),
      Dec.TRun (Dec.Ctx.ofDel x hy hy') (Dec.tinit (Dec.Ctx.ofDel x hy hy')) p a s' →
      a ≤ (affList G r y).length * n ∧
        p ≤ (affList G r y).length +
          (Dec.Ctx.ofDel x hy hy').edgesA (affList G r y) * (n + 1) ∧
        p ≤ (affList G r y).length + (affList G r y).length * n * ((affList G r y).length + 1) ∧
        ((∀ i, ¬ s'.wl i) → ∀ c, (Dec.Ctx.ofDel x hy hy').Aff c →
          IDom (G.del x y) r (s'.par c) c) ∧
        ((∀ i, ¬ s'.wl i) → ∀ {q w : Fin n}, Reach G r w → w ≠ r →
          (IDom (G.del x y) r q w ↔ q = (Dec.Ctx.ofDel x hy hy').lp s' w) ∧
          (JEdge (G.del x y) r q w ↔
            (JEdge G r q w ∧ (G.del x y) q w ∧ q ≠ (Dec.Ctx.ofDel x hy hy').lp s' w) ∨
            ((G.del x y) q w ∧ Reach G r q ∧ q = Dec.opar G r w ∧
              Dec.opar G r w ≠ (Dec.Ctx.ofDel x hy hy').lp s' w)))) := by
  have hyr : Reach G r y := hy.2.1.reach
  obtain ⟨k, s, rn, hk, hfin, hw⟩ := dec_discovery (x := x) hyr wt
  refine ⟨⟨k, s, rn, hk, hw, fun w => ?_⟩, (sgl_tree_dec x hy hy').1, fun p a s' run => ?_⟩
  · show (Idf G r y w ∧ sdomCnt G r w = sdomCnt G r y) ↔ _
    rw [hfin w]
  · obtain ⟨h1, h2, h3⟩ := (sgl_tree_dec x hy hy').2.1 p a s' run
    have hp := (sgl_tree_pairs x hy hy' p a s' run).2
    refine ⟨h1, hp, h3, fun he c hc => ?_, fun he q w hw hwr => ?_⟩
    · exact (sgl_tree_dec x hy hy').2.2 p a s' run he c hc
    · exact sgl_tree_final x hy hy' run he hw hwr
end

end Dom
