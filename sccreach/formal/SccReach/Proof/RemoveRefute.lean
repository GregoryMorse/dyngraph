module

public import SccReach.Defs
public import SccReach.Basic.Closure
public import SccReach.Proof.RefuteData

/-! Algorithm 2 as printed is wrong (R24): E01 (the rebuild loop is stuck), E02 (no propagation after a split) and E03
(seeding the propagation with the new sub-components) as Lean theorems about `RemoveRun`. The proofs avoid unfolding
the algorithm further than necessary: they use the invariant `Inv` of the final state to derive a contradiction. -/

namespace SccReach

public section

open Classical

/-! ### Frame lemmas -/

theorem unionComp_fields {n : Nat} (st : State n) (v : Fin n) (C : VSet n) :
    (unionComp st v C).dom = st.dom ∧ (unionComp st v C).reach = st.reach ∧ (unionComp st v C).scc = st.scc := by
  unfold unionComp
  generalize ((List.finRange n).filter fun w => decide (w ∈ C ∧ w ≠ v)) = l
  induction l generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons w l ih => exact ih (st.union v w)

theorem rebuildStep_dom {n : Nat} (G : Digraph n) (sub : SubResult n) (S : VSet n) (st : State n) (v u : Fin n) :
    u ∈ (rebuildStep G sub S st v).dom ↔ u ∈ st.dom ∨ u = v := by
  unfold rebuildStep
  obtain ⟨h1, _, _⟩ := unionComp_fields (st.setScc v (sub.comp v)) v (sub.comp v)
  show u ∈ (unionComp (st.setScc v (sub.comp v)) v (sub.comp v)).dom ↔ _
  rw [h1]
  exact Iff.rfl

theorem rebuildStep_reach {n : Nat} (G : Digraph n) (sub : SubResult n) (S : VSet n) (st : State n) {v p : Fin n}
    (hp : p ≠ v) : (rebuildStep G sub S st v).reach p = st.reach p := by
  unfold rebuildStep
  obtain ⟨_, h2, _⟩ := unionComp_fields (st.setScc v (sub.comp v)) v (sub.comp v)
  show (if p = v then _ else (unionComp (st.setScc v (sub.comp v)) v (sub.comp v)).reach p) = st.reach p
  rw [if_neg hp, h2]
  rfl

/-- The chosen sub-component of the rebuild loop is a root of the oracle's answer (E01 repaired versions only). -/
theorem rebuildCand_root {n : Nat} {rv : RVariant} {st : State n} {sub : SubResult n} {Q : VSet n} {v : Fin n}
    (hQ : ∀ q, q ∈ Q → q ∈ sub.roots) (hc : rebuildCand rv st sub Q v) : v ∈ sub.roots := by
  cases rv
  · obtain ⟨h1, _⟩ := hc
    exact (VSet.mem_empty.1 h1).elim
  all_goals
    obtain ⟨h1, _⟩ := hc
    exact hQ v h1

/-- The rebuild loop only ever adds keys, processes every sub-component of `Q`, and touches `reach` only at the roots. -/
theorem RebuildRun.frame {n : Nat} {rv : RVariant} {G : Digraph n} {sub : SubResult n} {st st2 : State n}
    {S Q : VSet n} {c : Cost} (h : RebuildRun rv G sub st S Q st2 c) (hQ : ∀ q, q ∈ Q → q ∈ sub.roots) :
    (∀ u, u ∈ st.dom → u ∈ st2.dom) ∧ (∀ q, q ∈ Q → q ∈ st2.dom) ∧
      (∀ p, p ∉ sub.roots → st2.reach p = st.reach p) := by
  induction h with
  | done hQ0 => exact ⟨fun u hu => hu, fun q hq => absurd hq (hQ0 q), fun p _ => rfl⟩
  | @step st' st2' S' Q' v c' hc _ ih =>
    have hv := rebuildCand_root hQ hc
    obtain ⟨i1, i2, i3⟩ := ih (fun q hq => hQ q hq.1)
    refine ⟨fun u hu => i1 u ((rebuildStep_dom G sub S' st' v u).2 (Or.inl hu)), fun q hq => ?_, fun p hp => ?_⟩
    · by_cases hqv : q = v
      · exact i1 q ((rebuildStep_dom G sub S' st' v q).2 (Or.inr hqv))
      · exact i2 q ⟨hq, hqv⟩
    · have hpv : p ≠ v := fun e => hp (e ▸ hv)
      rw [i3 p hp]
      exact rebuildStep_reach G sub S' st' hpv

/-- The propagation loop only changes `reach`. -/
theorem SubRun.frame {n : Nat} {rv : RVariant} {G : Digraph n} {R : VSet n} {st st2 : State n} {P V : VSet n}
    {c : Cost} (h : SubRun rv G R st P V st2 c) :
    st2.find = st.find ∧ st2.scc = st.scc ∧ st2.dom = st.dom := by
  induction h with
  | done _ => exact ⟨rfl, rfl, rfl⟩
  | step _ _ _ ih => exact ih

/-- With nothing pending the propagation loop does nothing. -/
theorem SubRun.of_empty {n : Nat} {rv : RVariant} {G : Digraph n} {R : VSet n} {st st2 : State n} {V : VSet n}
    {c : Cost} (h : SubRun rv G R st ∅ V st2 c) : st2 = st := by
  cases h with
  | done _ => rfl
  | step hv _ _ => exact (VSet.mem_empty.1 hv).elim

/-- Every final `reach` set is either untouched or the result of a subtraction step at some intermediate state. -/
theorem SubRun.final_reach {n : Nat} {rv : RVariant} {G : Digraph n} {R : VSet n} {st st2 : State n}
    {P V : VSet n} {c : Cost} (h : SubRun rv G R st P V st2 c) (v : Fin n) :
    st2.reach v = st.reach v ∨ ∃ s : State n, s.find = st.find ∧ s.scc = st.scc ∧
      st2.reach v = s.reach v \ (R \ succReach G s v) := by
  induction h with
  | done _ => exact Or.inl rfl
  | @step st' st2' P' V' v0 c' hv hsel _ ih =>
    rcases ih with h | ⟨s, hs1, hs2, hs3⟩
    · by_cases hvv : v = v0
      · subst hvv
        right
        refine ⟨st', rfl, rfl, ?_⟩
        rw [h]
        show (if v = v then _ else _) = _
        rw [if_pos rfl]
      · left
        rw [h]
        show (if v = v0 then _ else _) = _
        rw [if_neg hvv]
    · exact Or.inr ⟨s, hs1, hs2, hs3⟩

/-- A root that is pending at the start is subtracted from at least once, and the last subtraction determines `reach`. -/
theorem SubRun.visited_form {n : Nat} {rv : RVariant} {G : Digraph n} {R : VSet n} {st st2 : State n}
    {P V : VSet n} {c : Cost} (h : SubRun rv G R st P V st2 c) {v : Fin n} (hv : v ∈ P) :
    ∃ s : State n, s.find = st.find ∧ s.scc = st.scc ∧ st2.reach v = s.reach v \ (R \ succReach G s v) := by
  induction h with
  | done hP => exact absurd hv (hP v)
  | @step st' st2' P' V' v0 c' hv0 hsel htail ih =>
    by_cases hvv : v = v0
    · subst hvv
      rcases htail.final_reach v with h | ⟨s, hs1, hs2, hs3⟩
      · refine ⟨st', rfl, rfl, ?_⟩
        rw [h]
        show (if v = v then _ else _) = _
        rw [if_pos rfl]
      · exact ⟨s, hs1, hs2, hs3⟩
    · exact ih (Or.inl ⟨hv, hvv⟩)

/-! ### E01: stuck at line 13 -/

theorem RebuildRun.literal_empty {n : Nat} {G : Digraph n} {sub : SubResult n} {st st2 : State n} {S Q : VSet n}
    {c : Cost} (h : RebuildRun RVariant.literal G sub st S Q st2 c) : ∀ v, v ∉ Q := by
  cases h with
  | done hQ => exact hQ
  | step hc _ =>
    obtain ⟨h1, _⟩ := hc
    exact (VSet.mem_empty.1 h1).elim

/-- E01 (ALG-18 family): whenever the deletion splits the SCC (the oracle returns a nonempty answer with more than one
component), the algorithm as printed has no run: line 13 chooses from the empty set `P`. -/
theorem removeEdgeLit_stuck_of_split {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n} {st : State n}
    (hxy : x ≠ y) (hs : st.find x = st.find y) (hcard : (subRes O G st x).roots.card ≠ 1)
    (hne : ∃ v, v ∈ (subRes O G st x).roots) :
    ¬ ∃ (st2 : State n) (c : Cost), RemoveRun RVariant.literal G O x y st st2 c := by
  rintro ⟨st2, c, h⟩
  cases h with
  | loopTrivial hxy' _ _ => exact hxy hxy'
  | loopOther hxy' _ => exact hxy hxy'
  | intact _ _ h1 => exact hcard h1
  | split _ _ _ hr _ =>
    obtain ⟨v, hv⟩ := hne
    exact hr.literal_empty v hv
  | nosplit _ hne' _ => exact hne' hs

/-! ### E02: no propagation after a split -/

/-- E02: with line 13 repaired but nothing else, an external predecessor component keeps its stale reach set: if `p` is a
root outside the split SCC whose old reach set contains a vertex that `p` no longer reaches, the final state is not
valid. -/
theorem removeEdgeMin_not_inv {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n} {st st2 : State n} {c : Cost}
    (hrun : RemoveRun RVariant.min G O x y st st2 c) (hxy : x ≠ y) (hs : st.find x = st.find y)
    (hcard : (subRes O G st x).roots.card ≠ 1) {p t : Fin n} (hp : p ∈ st.dom) (hpx : p ≠ st.find x)
    (hpr : p ∉ (subRes O G st x).roots) (ht : t ∈ st.reach p) (hnt : ¬ G.Reaches p t) : ¬ Inv G st2 := by
  intro hInv
  cases hrun with
  | loopTrivial hxy' _ _ => exact hxy hxy'
  | loopOther hxy' _ => exact hxy hxy'
  | intact _ _ h1 => exact hcard h1
  | nosplit _ hne' _ => exact hne' hs
  | split _ _ _ hr hsr =>
    have hst2 := SubRun.of_empty hsr
    obtain ⟨d1, _, d3⟩ := hr.frame (fun q hq => hq)
    have hpd : p ∈ (unmerged st x).dom := ⟨hp, fun e => hpx e⟩
    have hdom : p ∈ st2.dom := by rw [hst2]; exact d1 p hpd
    have hreach : st2.reach p = st.reach p := by rw [hst2]; exact d3 p hpr
    have hfp : st2.find p = p := (hInv.dom_iff p).1 hdom
    have := (hInv.reach_correct p t).1 (by rw [hfp, hreach]; exact ht)
    exact hnt this

/-! ### E03: seeding with the new sub-components -/

/-- If the successors of the members of `scc[v]` all stay in `scc[v]`, the subtraction at `v` removes every element of `R`. -/
theorem SubRun.loses_own {n : Nat} {rv : RVariant} {G : Digraph n} {R : VSet n} {st st2 : State n}
    {P V : VSet n} {c : Cost} (h : SubRun rv G R st P V st2 c) {v : Fin n} (hv : v ∈ P)
    (hcl : ∀ w z, w ∈ st.scc v → G.Edge w z → st.find z = v) {t : Fin n} (htR : t ∈ R) : t ∉ st2.reach v := by
  obtain ⟨s, hs1, hs2, hs3⟩ := h.visited_form hv
  have hnone : ∀ u, u ∉ succReach G s v := by
    rintro u ⟨w, z, hw, e, hz, _⟩
    rw [hs2] at hw
    rw [hs1] at hz
    exact hz (hcl w z hw e)
  rw [hs3]
  intro hmem
  exact hmem.2 ⟨htR, hnone t⟩

/-- E03: seeding `P` with the new sub-component roots deletes the own vertices of a non-trivial new component that has no
successor component: if `v` is a root of the oracle's answer, lies in `R`, is on a cycle of `G`, and its strongly connected
component is closed under successors, the final state is not valid. -/
theorem removeEdgeSeedNew_not_inv {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n} {st st2 : State n} {c : Cost}
    (hrun : RemoveRun RVariant.seedNew G O x y st st2 c) (hxy : x ≠ y) (hs : st.find x = st.find y)
    (hcard : (subRes O G st x).roots.card ≠ 1) {v : Fin n} (hv : v ∈ (subRes O G st x).roots)
    (hvR : v ∈ st.reach (st.find x) ∪ {st.find x}) (hcyc : G.Reaches v v)
    (hcl : ∀ w z, G.SameSCC w v → G.Edge w z → G.SameSCC z v) : ¬ Inv G st2 := by
  intro hInv
  cases hrun with
  | loopTrivial hxy' _ _ => exact hxy hxy'
  | loopOther hxy' _ => exact hxy hxy'
  | intact _ _ h1 => exact hcard h1
  | nosplit _ hne' _ => exact hne' hs
  | @split st1 _ _ _ _ _ _ hr hsr =>
    obtain ⟨d1, d2, _⟩ := hr.frame (fun q hq => hq)
    obtain ⟨f1, f2, f3⟩ := hsr.frame
    have hvd : v ∈ st2.dom := by rw [f3]; exact d2 v hv
    have hfv : st2.find v = v := (hInv.dom_iff v).1 hvd
    have hcl' : ∀ w z, w ∈ st1.scc v → G.Edge w z → st1.find z = v := by
      intro w z hw e
      have hw2 : w ∈ st2.scc v := by rw [f2]; exact hw
      have hwf : st2.find w = v := (hInv.scc_eq v hvd w).1 hw2
      have hsw : G.SameSCC w v := (hInv.find_same w v).1 (hwf.trans hfv.symm)
      have hsz : G.SameSCC z v := hcl w z hsw e
      have := (hInv.find_same z v).2 hsz
      rw [hfv] at this
      rw [← f1]
      exact this
    have hlost := hsr.loses_own hv hcl' hvR
    have hmem := (hInv.reach_correct v v).2 hcyc
    rw [hfv] at hmem
    exact hlost hmem

/-! ### Concrete instances -/

namespace RefuteEx
open SccReach.RefuteEx

open Digraph

/-- E02 (confirmed in Lean): from any valid state for the example graph, and for any oracle that splits `{1, 2}` into two
components not containing `0`, every run of the algorithm with only line 13 repaired ends in an invalid state. -/
theorem removeEdgeMin_example {st st2 : State 3} {c : Cost} (O : Oracle 3) (hI : Inv (ofM e02Adj) st)
    (hrun : RemoveRun RVariant.min ((ofM e02Adj).deleteEdge 1 2) O 1 2 st st2 c)
    (hcard : (subRes O ((ofM e02Adj).deleteEdge 1 2) st 1).roots.card ≠ 1)
    (hpr : (0 : Fin 3) ∉ (subRes O ((ofM e02Adj).deleteEdge 1 2) st 1).roots) :
    ¬ Inv ((ofM e02Adj).deleteEdge 1 2) st2 := by
  have hf0 : st.find 0 = 0 := by
    rcases hI.find_sameSCC 0 with e | ⟨_, q⟩
    · exact e.symm
    · exact (e02_no_in _ q).elim
  have hs : st.find 1 = st.find 2 := (hI.find_same 1 2).2 (Or.inr ⟨e02_r12, e02_r21⟩)
  have hpx : (0 : Fin 3) ≠ st.find 1 := by
    intro e
    rcases hI.find_sameSCC 1 with e1 | ⟨q, _⟩
    · exact absurd (e1.trans e.symm) (by decide)
    · rw [← e] at q
      exact e02_no_in _ q
  have ht : (2 : Fin 3) ∈ st.reach 0 := by
    have := (hI.reach_correct 0 2).2 e02_r02
    rwa [hf0] at this
  exact removeEdgeMin_not_inv hrun (by decide) hs hcard (p := 0) (t := 2)
    ((hI.dom_iff 0).2 hf0) hpx hpr ht e02_not_r02

/-- E03 (confirmed in Lean): from any valid state for the example graph, for any oracle whose answer has more than one
component and a root `v` in the sink component `{2, 3}`, every run of the algorithm with the propagation seeded by the new
sub-components ends in an invalid state. -/
theorem removeEdgeSeedNew_example {st st2 : State 4} {c : Cost} (O : Oracle 4) (hI : Inv (ofM e03Adj) st)
    (hrun : RemoveRun RVariant.seedNew ((ofM e03Adj).deleteEdge 3 0) O 3 0 st st2 c)
    (hcard : (subRes O ((ofM e03Adj).deleteEdge 3 0) st 3).roots.card ≠ 1) {v : Fin 4}
    (hv : v ∈ (subRes O ((ofM e03Adj).deleteEdge 3 0) st 3).roots) (hv23 : v = 2 ∨ v = 3) :
    ¬ Inv ((ofM e03Adj).deleteEdge 3 0) st2 := by
  have hs : st.find 3 = st.find 0 := (hI.find_same 3 0).2 (Or.inr ⟨e03_all 3 0, e03_all 0 3⟩)
  have hvR : v ∈ st.reach (st.find 3) ∪ {st.find 3} := by
    by_cases hvf : v = st.find 3
    · exact Or.inr hvf
    · exact Or.inl ((hI.reach_correct 3 v).2 (e03_all 3 v))
  exact removeEdgeSeedNew_not_inv hrun (by decide) hs hcard hv hvR (e03_cyc v hv23) (e03_closed v hv23)

end RefuteEx

end

end SccReach
