module

public import LNF.Jungle

public section

/-! Consequences of the jungle specification, including actual finiteness and
the real/virtual edge boundary. No backend correctness is assumed here. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem ancestor_refl (J : Jungle V) (v : V) : J.Anc v v :=
  Reach.refl

theorem ancestor_trans {J : Jungle V} {a b c : V}
    (ab : J.Anc a b) (bc : J.Anc b c) : J.Anc a c :=
  reach_trans ab bc

theorem ancestor_antisymm {J : Jungle V} {a b : V}
    (ab : J.Anc a b) (ba : J.Anc b a) : a = b := by
  apply Option.some.inj
  apply J.pre_injective
  exact Nat.le_antisymm ((ancestor_iff_interval J a b).mp ab).1
    ((ancestor_iff_interval J b a).mp ba).1

theorem proper_ancestor_pre_lt {J : Jungle V} {a b : V}
    (ab : J.Anc a b) (different : a ≠ b) :
    J.pre (some a) < J.pre (some b) := by
  have weak := ((ancestor_iff_interval J a b).mp ab).1
  have unequal : J.pre (some a) ≠ J.pre (some b) := by
    intro same
    exact different (Option.some.inj (J.pre_injective _ _ same))
  exact Nat.lt_of_le_of_ne weak unequal

theorem real_tree_irreflexive (J : Jungle V) (v : V) :
    ¬ J.realTreeEdge v v := by
  intro edge
  have strict := J.parent_strict v
  rw [edge] at strict
  exact Nat.lt_irrefl _ strict

theorem augmented_real_iff (E : V → V → Prop) (J : Jungle V) (a b : V) :
    augmented E J (some a) (some b) ↔ E a b := by
  constructor
  · intro edge
    rcases edge with ⟨x, y, hx, hy, real⟩ | ⟨impossible, _⟩
    · cases hx
      cases hy
      exact real
    · cases impossible
  · intro edge
    exact Or.inl ⟨a, b, rfl, rfl, edge⟩

theorem augmented_virtual_iff (E : V → V → Prop) (J : Jungle V) (v : V) :
    augmented E J none (some v) ↔ J.parent v = none := by
  constructor
  · intro edge
    rcases edge with ⟨x, _, impossible, _, _⟩ | ⟨_, w, same, parent⟩
    · cases impossible
    · cases same
      exact parent
  · intro parent
    exact Or.inr ⟨rfl, v, rfl, parent⟩

theorem augmented_no_root_target (E : V → V → Prop) (J : Jungle V)
    (a : Option V) : ¬ augmented E J a none := by
  intro edge
  rcases edge with ⟨_, _, _, impossible, _⟩ | ⟨_, _, impossible, _⟩
  · cases impossible
  · cases impossible

theorem tree_edge_augmented (C : Configuration V) {a b : Option V}
    (edge : parentEdge C.jungle.parent a b) : augmented C.edge C.jungle a b := by
  rcases edge with ⟨v, rfl, parent⟩
  cases a with
  | none => exact (augmented_virtual_iff _ _ v).mpr parent
  | some p => exact (augmented_real_iff _ _ p v).mpr (C.real_tree_edges p v parent)

theorem augmented_spanning (C : Configuration V) (v : V) :
    Reach (augmented C.edge C.jungle) none (some v) :=
  reach_mono (fun _ _ edge => tree_edge_augmented C edge) (C.jungle.spans v)

/-- Every real vertex has an actual incoming arc in the augmented graph. -/
theorem augmented_has_predecessor (C : Configuration V) (v : V) :
    ∃ p, augmented C.edge C.jungle p (some v) :=
  ⟨C.jungle.parent v, tree_edge_augmented C ⟨v, rfl, rfl⟩⟩

/-- The jungle itself supplies a finite injective labeling. -/
def Jungle.finiteLabel (J : Jungle V) (v : V) : Fin (J.post none) :=
  ⟨J.pre (some v), Nat.lt_of_lt_of_le (J.interval_valid (some v))
    ((J.ancestry_intervals none (some v)).mp (J.spans v)).2⟩

theorem finiteLabel_injective (J : Jungle V) {a b : V}
    (same : J.finiteLabel a = J.finiteLabel b) : a = b := by
  apply Option.some.inj
  apply J.pre_injective
  exact congrArg Fin.val same

theorem real_predecessors_exclude_virtual (E : V → V → Prop) (J : Jungle V)
    (a b : V) : augmented E J (some a) (some b) ↔ E a b :=
  augmented_real_iff E J a b

/-- Real edges, chosen virtual arcs, spanning and the root boundary together. -/
theorem virtual_root_contract (C : Configuration V) :
    (∀ a b, augmented C.edge C.jungle (some a) (some b) ↔ C.edge a b) ∧
    (∀ v, augmented C.edge C.jungle none (some v) ↔ C.jungle.parent v = none) ∧
    (∀ v, Reach (augmented C.edge C.jungle) none (some v)) ∧
    (∀ a, ¬ augmented C.edge C.jungle a none) :=
  ⟨augmented_real_iff C.edge C.jungle, augmented_virtual_iff C.edge C.jungle,
    augmented_spanning C, augmented_no_root_target C.edge C.jungle⟩

end LNF
