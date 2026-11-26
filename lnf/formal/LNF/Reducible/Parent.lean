module

public import LNF.Reducible.Forest

public section

/-! Immediate parents are the closest containing transitive loop. This
recovers the functional header map from a loop family without assuming
agreement of a static algorithm or a dynamic update. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem transitive_members_has_direct_child (headers : V → Option V) {head v : V}
    (member : TransitiveMembers headers head v) : ∃ key, headers key = some head := by
  induction member with
  | direct link => exact ⟨_, link⟩
  | inner _ _ ih => exact ih

theorem transitive_members_has_parent (headers : V → Option V) {head v : V}
    (member : TransitiveMembers headers head v) : ∃ p, headers v = some p := by
  cases member with
  | direct link => exact ⟨head, link⟩
  | @inner p _ _ link => exact ⟨p, link⟩

theorem header_parent_max (J : Jungle V) (headers : V → Option V)
    (strict : ∀ p v, HeaderEdge headers p v → J.pre (some p) < J.pre (some v))
    {v p head : V} (link : headers v = some p) (member : TransitiveMembers headers head v) :
    J.pre (some head) ≤ J.pre (some p) := by
  cases member with
  | direct other =>
    have same := header_parent_unique headers p head v link other
    rw [same]
    exact Nat.le_refl _
  | @inner inner _ old other =>
    have same := header_parent_unique headers p inner v link other
    rw [same]
    exact Nat.le_of_lt (transitive_members_strict J headers strict old)

/-- The containing loop with greatest preorder is exactly the immediate parent. -/
theorem header_parent_iff_closest (J : Jungle V) (headers : V → Option V)
    (strict : ∀ p v, HeaderEdge headers p v → J.pre (some p) < J.pre (some v)) (v p : V) :
    headers v = some p ↔ TransitiveMembers headers p v ∧
      ∀ head, TransitiveMembers headers head v → J.pre (some head) ≤ J.pre (some p) := by
  constructor
  · intro link
    exact ⟨TransitiveMembers.direct link, fun _ member => header_parent_max J headers strict link member⟩
  · rintro ⟨member, closest⟩
    obtain ⟨other, link⟩ := transitive_members_has_parent headers member
    have left := header_parent_max J headers strict link member
    have right := closest other (TransitiveMembers.direct link)
    have same : other = p := Option.some.inj (J.pre_injective _ _ (Nat.le_antisymm right left))
    exact link.trans (congrArg some same)

/-- Equal transitive member families force equal immediate-parent maps. -/
theorem header_family_ext (J : Jungle V) (left right : V → Option V)
    (leftStrict : ∀ p v, HeaderEdge left p v → J.pre (some p) < J.pre (some v))
    (rightStrict : ∀ p v, HeaderEdge right p v → J.pre (some p) < J.pre (some v))
    (same : ∀ h v, TransitiveMembers left h v ↔ TransitiveMembers right h v) : left = right := by
  funext v
  cases current : left v with
  | none =>
    cases other : right v with
    | none => rfl
    | some p =>
      have member := (same p v).mpr (TransitiveMembers.direct other)
      obtain ⟨q, assigned⟩ := transitive_members_has_parent left member
      rw [current] at assigned
      contradiction
  | some p =>
    have parent := (header_parent_iff_closest J left leftStrict v p).mp current
    have next : right v = some p := (header_parent_iff_closest J right rightStrict v p).mpr
      ⟨(same p v).mp parent.1, fun head member => parent.2 head ((same head v).mpr member)⟩
    exact next.symm

theorem transitive_members_parent_cases (headers : V → Option V) {v parent head : V}
    (link : headers v = some parent) (member : TransitiveMembers headers head v) :
    head = parent ∨ TransitiveMembers headers head parent := by
  cases member with
  | direct other => exact Or.inl (header_parent_unique headers head parent v other link)
  | @inner inner _ previous other =>
    have same := header_parent_unique headers inner parent v other link
    exact Or.inr (same ▸ previous)

/-- The loop family determines parents even when two forests use different DFS orders. -/
theorem header_family_ext_any_order (J : Jungle V) (left right : V → Option V)
    (strict : ∀ p v, HeaderEdge left p v → J.pre (some p) < J.pre (some v))
    (same : ∀ h v, TransitiveMembers left h v ↔ TransitiveMembers right h v) : left = right := by
  classical
  funext v
  cases current : left v with
  | none =>
    cases other : right v with
    | none => rfl
    | some p =>
      obtain ⟨q, assigned⟩ := transitive_members_has_parent left
        ((same p v).mpr (TransitiveMembers.direct other))
      rw [current] at assigned
      contradiction
  | some p =>
    cases other : right v with
    | none =>
      obtain ⟨q, assigned⟩ := transitive_members_has_parent right
        ((same p v).mp (TransitiveMembers.direct current))
      rw [other] at assigned
      contradiction
    | some q =>
      have equal : p = q := by
        rcases transitive_members_parent_cases left current
            ((same q v).mpr (TransitiveMembers.direct other)) with equal | contains
        · exact equal.symm
        · rcases transitive_members_parent_cases right other
            ((same p v).mp (TransitiveMembers.direct current)) with equal | reverseContains
          · exact equal
          · have forwardLt := transitive_members_strict J left strict contains
            have reverseLt := transitive_members_strict J left strict ((same p q).mpr reverseContains)
            exact False.elim (Nat.lt_asymm forwardLt reverseLt)
      exact congrArg some equal

end LNF.Reducible
