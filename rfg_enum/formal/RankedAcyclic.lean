module
public import BiconnectedBlocks

@[expose] public section

namespace ReducibleFlow.Formal

universe u v
variable {A : Type u} {B : Type v}

theorem reach_rank_nonincreasing {E : A → A → Prop} (rank : A → Nat)
    (decreases : ∀ a b, E a b → rank b ≤ rank a) {a b : A}
    (path : Reach E a b) : rank b ≤ rank a := by
  induction path with
  | refl => exact Nat.le_refl _
  | tail _ edge ih => exact Nat.le_trans (decreases _ _ edge) ih

theorem equal_rank_reach_projection {E : A → A → Prop} {F : B → B → Prop}
    (rank : A → Nat) (map : A → B)
    (decreases : ∀ a b, E a b → rank b ≤ rank a)
    (equalStep : ∀ a b, E a b → rank b = rank a → F (map a) (map b))
    {a b : A} (path : Reach E a b) (equalRank : rank b = rank a) :
    Reach F (map a) (map b) := by
  induction path with
  | refl => exact .refl
  | @tail p q before edge ih =>
      have first := reach_rank_nonincreasing rank decreases before
      have last := decreases p q edge
      have sameBefore : rank p = rank a := by omega
      have sameEdge : rank q = rank p := by omega
      exact .tail (ih sameBefore) (equalStep p q edge sameEdge)

theorem ranked_projection_acyclic {E : A → A → Prop} {F : B → B → Prop}
    (rank : A → Nat) (map : A → B)
    (decreases : ∀ a b, E a b → rank b ≤ rank a)
    (equalStep : ∀ a b, E a b → rank b = rank a → F (map a) (map b))
    (acyclic : Acyclic F) : Acyclic E := by
  intro a b edge back
  have forwardRank := decreases a b edge
  have backRank := reach_rank_nonincreasing rank decreases back
  have same : rank b = rank a := by omega
  exact acyclic (map a) (map b) (equalStep a b edge same)
    (equal_rank_reach_projection rank map decreases equalStep back same.symm)

/-- A directed elimination scheme. A source has only its at-most-two
out-neighbours in the remaining support, and those neighbours form a
clique. Restricting to a smaller vertex set preserves these properties. -/
structure TwoEliminationScheme {V : Type u} (R : V → V → Prop) : Prop where
  acyclic : Acyclic R
  twoLater : ∀ a, ∃ p q, ∀ b, R a b → b = p ∨ b = q
  laterClique : ∀ a b c, R a b → R a c → b ≠ c → UndirectedSupport R b c

end ReducibleFlow.Formal

