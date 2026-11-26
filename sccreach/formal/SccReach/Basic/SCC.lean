module

public import SccReach.Basic.Paths

/-! Strongly connected components, triviality and the condensation (R13). -/

namespace SccReach

public section

namespace Digraph

variable {n : Nat}

/-- Same SCC: equal, or reachable from each other (paths of length `>= 1`). -/
@[expose] def SameSCC (G : Digraph n) (x y : Fin n) : Prop :=
  x = y ∨ (G.Reaches x y ∧ G.Reaches y x)

/-- Mutual reachability with paths of length `>= 0` (the paper's `x ->* y`). -/
@[expose] def MutualRefl (G : Digraph n) (x y : Fin n) : Prop :=
  G.ReachesRefl x y ∧ G.ReachesRefl y x

theorem sameSCC_iff_mutualRefl (G : Digraph n) (x y : Fin n) : G.SameSCC x y ↔ G.MutualRefl x y := by
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨.refl G _, .refl G _⟩
    · exact ⟨Or.inr h1, Or.inr h2⟩
  · rintro ⟨h1, h2⟩
    rcases h1 with rfl | h1
    · exact Or.inl rfl
    · rcases h2 with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, h2⟩

theorem sameSCC_refl (G : Digraph n) (x : Fin n) : G.SameSCC x x := Or.inl rfl

theorem sameSCC_symm {G : Digraph n} {x y : Fin n} (h : G.SameSCC x y) : G.SameSCC y x := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h2, h1⟩

theorem sameSCC_trans {G : Digraph n} {x y z : Fin n} (h1 : G.SameSCC x y) (h2 : G.SameSCC y z) :
    G.SameSCC x z := by
  rw [sameSCC_iff_mutualRefl] at *
  exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- `SameSCC` is an equivalence relation. -/
theorem sameSCC_equivalence (G : Digraph n) : Equivalence G.SameSCC :=
  ⟨sameSCC_refl G, sameSCC_symm, sameSCC_trans⟩

/-- The SCC of `v` as a vertex set. -/
@[expose] def sccOf (G : Digraph n) (v : Fin n) : VSet n := fun w => G.SameSCC v w

/-- A set in which every two vertices lie on a common cycle (or are equal). -/
@[expose] def StronglyConnectedSet (G : Digraph n) (S : VSet n) : Prop :=
  ∀ x, x ∈ S → ∀ y, y ∈ S → G.SameSCC x y

theorem stronglyConnected_sccOf (G : Digraph n) (v : Fin n) : G.StronglyConnectedSet (G.sccOf v) :=
  fun _ hx _ hy => sameSCC_trans (sameSCC_symm hx) hy

/-- Maximality: every strongly connected set containing `v` is inside `sccOf v`. -/
theorem sccOf_maximal (G : Digraph n) {S : VSet n} (hS : G.StronglyConnectedSet S) {v : Fin n}
    (hv : v ∈ S) : S ⊆ G.sccOf v :=
  fun w hw => hS v hv w hw

theorem mem_sccOf_self (G : Digraph n) (v : Fin n) : v ∈ G.sccOf v := sameSCC_refl G v

theorem sccOf_eq_of_sameSCC {G : Digraph n} {x y : Fin n} (h : G.SameSCC x y) : G.sccOf x = G.sccOf y :=
  VSet.ext fun _ => ⟨fun h' => sameSCC_trans (sameSCC_symm h) h', fun h' => sameSCC_trans h h'⟩

/-- A vertex is nontrivial when it lies on a cycle (closed walk of length `>= 1`). -/
@[expose] def Nontrivial (G : Digraph n) (v : Fin n) : Prop := G.Reaches v v

/-- The paper's literal definition of a trivial node: no self-loop and no `y` with `v ->* y ->* v`
(with reflexive reachability). -/
@[expose] def LiterallyTrivial (G : Digraph n) (x : Fin n) : Prop :=
  ¬ G.Edge x x ∧ ¬ ∃ y, G.ReachesRefl x y ∧ G.ReachesRefl y x

/-- E08: with reflexive reachability the literal trivial-node condition is never satisfied (take `y = x`). -/
theorem not_literallyTrivial (G : Digraph n) (x : Fin n) : ¬ G.LiterallyTrivial x :=
  fun h => h.2 ⟨x, .refl G x, .refl G x⟩

/-- The intended notion: a component is nontrivial iff it has two vertices or a self-loop. -/
theorem nontrivial_iff (G : Digraph n) (v : Fin n) :
    G.Nontrivial v ↔ (∃ w, w ≠ v ∧ w ∈ G.sccOf v) ∨ G.Edge v v := by
  constructor
  · intro h
    obtain ⟨y, e, r⟩ := reaches_iff_head.1 h
    by_cases hy : y = v
    · subst hy; exact Or.inr e
    · left
      refine ⟨y, hy, Or.inr ⟨Reaches.edge e, ?_⟩⟩
      rcases r with rfl | r
      · exact absurd rfl hy
      · exact r
  · rintro (⟨w, hw, h⟩ | e)
    · rcases h with rfl | ⟨h1, h2⟩
      · exact absurd rfl hw
      · exact h1.trans h2
    · exact Reaches.edge e

/-- A vertex is trivial iff its component is a singleton without a self-loop. -/
theorem not_nontrivial_iff (G : Digraph n) (v : Fin n) :
    ¬ G.Nontrivial v ↔ (∀ w, w ∈ G.sccOf v → w = v) ∧ ¬ G.Edge v v := by
  rw [nontrivial_iff]
  constructor
  · intro h
    refine ⟨fun w hw => ?_, fun e => h (Or.inr e)⟩
    by_cases hne : w = v
    · exact hne
    · exact absurd (Or.inl ⟨w, hne, hw⟩) h
  · rintro ⟨h1, h2⟩ (⟨w, hw, hmem⟩ | e)
    · exact hw (h1 w hmem)
    · exact h2 e

/-- Condensation edge between distinct components. -/
@[expose] def CEdge (G : Digraph n) (x y : Fin n) : Prop :=
  ¬ G.SameSCC x y ∧ ∃ x' y', G.SameSCC x x' ∧ G.SameSCC y y' ∧ G.Edge x' y'

theorem CEdge.reaches {G : Digraph n} {x y : Fin n} (h : G.CEdge x y) : G.Reaches x y := by
  obtain ⟨_, x', y', hx, hy, e⟩ := h
  rw [sameSCC_iff_mutualRefl] at hx hy
  exact (hx.1.tail e).trans_refl (hy.2)

/-- Paths of the condensation lift to paths of the graph, and never come back (INT-5, COR-3). -/
theorem cpath_reaches_not_back {G : Digraph n} {x y : Fin n} (h : Relation.TransGen G.CEdge x y) :
    G.Reaches x y ∧ ¬ G.SameSCC y x := by
  induction h with
  | single e => exact ⟨e.reaches, fun h => e.1 (sameSCC_symm h)⟩
  | tail _ e ih =>
    rename_i y z
    refine ⟨ih.1.trans e.reaches, fun hz => ih.2 ?_⟩
    rw [sameSCC_iff_mutualRefl] at hz ⊢
    exact ⟨Or.inr (e.reaches.trans_refl hz.1), Or.inr ih.1⟩

/-- Generic form: a relation whose steps are reachability steps between different components has no cycles. -/
theorem transGen_reaches_not_back {R : Fin n → Fin n → Prop} {G : Digraph n}
    (hR : ∀ x y, R x y → G.Reaches x y ∧ ¬ G.SameSCC x y) {x y : Fin n}
    (h : Relation.TransGen R x y) : G.Reaches x y ∧ ¬ G.SameSCC y x := by
  induction h with
  | single e => exact ⟨(hR _ _ e).1, fun h => (hR _ _ e).2 (sameSCC_symm h)⟩
  | tail _ e ih =>
    refine ⟨ih.1.trans (hR _ _ e).1, fun hz => ih.2 ?_⟩
    rw [sameSCC_iff_mutualRefl] at hz ⊢
    exact ⟨Or.inr ((hR _ _ e).1.trans_refl hz.1), Or.inr ih.1⟩

/-- The condensation relation is acyclic. -/
theorem condensation_acyclic (G : Digraph n) (x : Fin n) : ¬ Relation.TransGen G.CEdge x x :=
  fun h => (cpath_reaches_not_back h).2 (sameSCC_refl G x)

end Digraph

end

end SccReach
