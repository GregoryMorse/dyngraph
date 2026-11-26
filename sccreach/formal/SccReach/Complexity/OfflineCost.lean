module

public import SccReach.Complexity.IncBatchCost6

/-! X19: the offline reference. Recomputing the whole state from scratch with the repaired Nuutila algorithm, which is what the
paper compares the dynamic algorithms with (Appendix B, "an offline computation would achieve better performance").

`offlineOf sub` is the state read from an answer `sub` of the oracle on the whole graph: the roots are the keys of `subscc`,
`scc` the groups and `reach` the sets `subreach`. `offlineOf_inv`: for a good oracle the state is valid for `G`.
`offline_cost_le`: the machine does at most `3 n + (3 n + 2) m` units, and reading the state costs `n + 1` (the root array)
more; so the offline reference is `O(n m)` for every graph. The incremental batch (`IncRunBC.cost_le`,
`b (3 n + 7) + 8 n^2 + 10 n + 7 + (4 n + 10) m`) has the same dominant term `n m` and adds `O(n^2 + b n)`; the decremental
batch (`DecRunBC.cost_le`) likewise. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- The state that an answer of the oracle on the whole graph describes. -/
@[expose] noncomputable def offlineOf (sub : SubResult n) : State n where
  find := fun u => if h : ∃ v, v ∈ sub.roots ∧ u ∈ sub.comp v then Classical.choose h else u
  dom := sub.roots
  scc := sub.comp
  reach := sub.subreach

theorem reaches_subGraph_univ (G : Digraph n) (x y : Fin n) : (G.subGraph VSet.univ).Reaches x y ↔ G.Reaches x y := by
  constructor
  · intro p
    exact p.mono fun a b e => ((Digraph.edge_subGraph G _ a b).1 e).1
  · intro p
    exact p.mono fun a b e => (Digraph.edge_subGraph G _ a b).2 ⟨e, trivial, trivial⟩

theorem sameSCC_subGraph_univ (G : Digraph n) (x y : Fin n) : (G.subGraph VSet.univ).SameSCC x y ↔ G.SameSCC x y :=
  or_congr Iff.rfl (and_congr (reaches_subGraph_univ G x y) (reaches_subGraph_univ G y x))

/-- **The offline state is valid**: the answer of a good oracle on the whole graph describes the SCCs and the reachability. -/
theorem offlineOf_inv {O : Oracle n} (hO : O.Good) (G : Digraph n) :
    Inv G (offlineOf (O (G.subGraph VSet.univ) VSet.univ)) := by
  have hok := hO.subOK G VSet.univ
  generalize O (G.subGraph VSet.univ) VSet.univ = sub at hok ⊢
  have hf : ∀ u v, v ∈ sub.roots → u ∈ sub.comp v → (offlineOf sub).find u = v := by
    intro u v hv hu
    have hex : ∃ v', v' ∈ sub.roots ∧ u ∈ sub.comp v' := ⟨v, hv, hu⟩
    show (if h : ∃ v', v' ∈ sub.roots ∧ u ∈ sub.comp v' then Classical.choose h else u) = v
    rw [dif_pos hex]
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    exact hok.comp_unique h1 hv h2 hu
  have hm : ∀ u, (offlineOf sub).find u ∈ sub.roots ∧ u ∈ sub.comp ((offlineOf sub).find u) := by
    intro u
    obtain ⟨v, hv, hu⟩ := hok.cover u trivial
    rw [hf u v hv hu]
    exact ⟨hv, hu⟩
  have hdom : ∀ r, r ∈ (offlineOf sub).dom ↔ (offlineOf sub).find r = r := by
    intro r
    constructor
    · intro hr
      exact hf r r hr (hok.self_mem hr)
    · intro e
      have := (hm r).1
      rwa [e] at this
  have hsame : ∀ v a, a ∈ sub.roots → v ∈ sub.comp a → (G.SameSCC a v) := fun v a ha hv =>
    (sameSCC_subGraph_univ G a v).1 ((hok.comp_eq a ha v).1 hv).2
  refine ⟨fun u => hf _ _ (hm u).1 (hok.self_mem (hm u).1), hdom, ?_, ?_, ?_⟩
  · intro v w
    constructor
    · intro e
      have h1 := hsame v _ (hm v).1 (hm v).2
      have h2 := hsame w _ (hm w).1 (hm w).2
      rw [e] at h1
      exact Digraph.sameSCC_trans (Digraph.sameSCC_symm h1) h2
    · intro h
      have h1 := hsame v _ (hm v).1 (hm v).2
      symm
      apply hf w _ (hm v).1
      apply (hok.comp_eq _ (hm v).1 w).2
      refine ⟨trivial, (sameSCC_subGraph_univ G _ w).2 ?_⟩
      exact Digraph.sameSCC_trans h1 h
  · intro r hr w
    constructor
    · intro hw
      exact hf w r hr hw
    · intro e
      have := (hm w).2
      rwa [e] at this
  · intro r hr w
    change w ∈ sub.subreach r ↔ _
    rw [hok.subreach_eq r hr w]
    constructor
    · intro p
      exact ⟨r, hf r r hr (hok.self_mem hr), (reaches_subGraph_univ G r w).1 p⟩
    · rintro ⟨v, hv, p⟩
      have hvc : v ∈ sub.comp r := by
        have := (hm v).2
        rwa [hv] at this
      have h1 := (Digraph.sameSCC_iff_mutualRefl _ _ _).1 (hsame v r hr hvc)
      exact (reaches_subGraph_univ G r w).2 (h1.1.trans_reaches p)

/-- **The offline reference costs `O(n m)`**: the repaired Nuutila machine on the whole graph. -/
theorem offline_cost_le (G : Digraph n) :
    Complexity.nuutilaOn (G.subGraph VSet.univ) VSet.univ + (n + 1) ≤ 4 * n + 1 + (3 * n + 2) * G.edgeCount := by
  have := Complexity.nuutilaOn_work_le G VSet.univ
  omega

end

end SccReach
