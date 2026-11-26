module

public import LNF.Reducible.Stages

public section

/-! Direct header links and their transitive member sets. The successful
collapse establishes strict links, so its functional header relation is a
finite forest and its member family is laminar. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

@[expose] def HeaderEdge (headers : V → Option V) (h v : V) : Prop := headers v = some h

@[expose] def HeaderMembers (headers : V → Option V) (h v : V) : Prop :=
  h ≠ v ∧ Reach (HeaderEdge headers) h v

inductive TransitiveMembers (headers : V → Option V) (h : V) : V → Prop where
  | direct {v : V} : HeaderEdge headers h v → TransitiveMembers headers h v
  | inner {u v : V} : TransitiveMembers headers h u → HeaderEdge headers u v →
      TransitiveMembers headers h v

@[expose] def ProperSubset (left right : V → Prop) : Prop :=
  (∀ v, left v → right v) ∧ ∃ v, right v ∧ ¬ left v

@[expose] def Disjoint (left right : V → Prop) : Prop := ∀ v, left v → ¬ right v

theorem header_parent_unique (headers : V → Option V) (a b v : V)
    (left : HeaderEdge headers a v) (right : HeaderEdge headers b v) : a = b :=
  Option.some.inj (left.symm.trans right)

theorem header_ancestors_comparable {headers : V → Option V} {a b v : V}
    (left : Reach (HeaderEdge headers) a v) (right : Reach (HeaderEdge headers) b v) :
    Reach (HeaderEdge headers) a b ∨ Reach (HeaderEdge headers) b a := by
  induction left with
  | refl => exact Or.inr right
  | @tail u v history edge ih =>
    cases right with
    | refl => exact Or.inl (Reach.tail history edge)
    | @tail w _ before other =>
      have same := header_parent_unique headers u w v edge other
      subst w
      exact ih before

theorem header_reach_pre (J : Jungle V) (headers : V → Option V)
    (strict : ∀ p v, HeaderEdge headers p v → J.pre (some p) < J.pre (some v))
    {a b : V} (walk : Reach (HeaderEdge headers) a b) : J.pre (some a) ≤ J.pre (some b) := by
  induction walk with
  | refl => exact Nat.le_refl _
  | @tail u v _ edge ih => exact Nat.le_trans ih (Nat.le_of_lt (strict u v edge))

theorem header_reach_antisymm (J : Jungle V) (headers : V → Option V)
    (strict : ∀ p v, HeaderEdge headers p v → J.pre (some p) < J.pre (some v))
    {a b : V} (left : Reach (HeaderEdge headers) a b) (right : Reach (HeaderEdge headers) b a) :
    a = b := by
  exact Option.some.inj (J.pre_injective _ _
    (Nat.le_antisymm (header_reach_pre J headers strict left) (header_reach_pre J headers strict right)))

theorem transitive_members_strict (J : Jungle V) (headers : V → Option V)
    (strict : ∀ p v, HeaderEdge headers p v → J.pre (some p) < J.pre (some v))
    {h v : V} (member : TransitiveMembers headers h v) : J.pre (some h) < J.pre (some v) := by
  induction member with
  | direct edge => exact strict _ _ edge
  | inner _ edge ih => exact Nat.lt_trans ih (strict _ _ edge)

theorem transitive_members_reach {headers : V → Option V} {h v : V}
    (member : TransitiveMembers headers h v) : Reach (HeaderEdge headers) h v := by
  induction member with
  | direct edge => exact reach_edge edge
  | inner _ edge ih => exact Reach.tail ih edge

theorem header_members_iff_transitive (J : Jungle V) (headers : V → Option V)
    (strict : ∀ p v, HeaderEdge headers p v → J.pre (some p) < J.pre (some v)) (h v : V) :
    HeaderMembers headers h v ↔ TransitiveMembers headers h v := by
  constructor
  · rintro ⟨different, walk⟩
    induction walk with
    | refl => exact False.elim (different rfl)
    | @tail u v history edge ih =>
      by_cases same : h = u
      · subst u
        exact TransitiveMembers.direct edge
      · exact TransitiveMembers.inner (ih same) edge
  · intro member
    refine ⟨?_, transitive_members_reach member⟩
    intro same
    have order := transitive_members_strict J headers strict member
    rw [same] at order
    exact Nat.lt_irrefl _ order

theorem header_nested_members (J : Jungle V) (headers : V → Option V)
    (strict : ∀ p v, HeaderEdge headers p v → J.pre (some p) < J.pre (some v))
    {h k : V} (different : h ≠ k) (nested : Reach (HeaderEdge headers) h k) :
    ProperSubset (HeaderMembers headers k) (HeaderMembers headers h) := by
  refine ⟨?_, k, ⟨different, nested⟩, ?_⟩
  · intro v member
    refine ⟨?_, reach_trans nested member.2⟩
    intro same
    have backwards : Reach (HeaderEdge headers) k h := same.symm ▸ member.2
    exact different (header_reach_antisymm J headers strict nested backwards)
  · intro member
    exact member.1 rfl

theorem header_members_laminar (J : Jungle V) (headers : V → Option V)
    (strict : ∀ p v, HeaderEdge headers p v → J.pre (some p) < J.pre (some v))
    (h k : V) (different : h ≠ k) :
    ProperSubset (HeaderMembers headers h) (HeaderMembers headers k) ∨
    ProperSubset (HeaderMembers headers k) (HeaderMembers headers h) ∨
    Disjoint (HeaderMembers headers h) (HeaderMembers headers k) := by
  classical
  by_cases overlaps : ∃ v, HeaderMembers headers h v ∧ HeaderMembers headers k v
  · obtain ⟨v, left, right⟩ := overlaps
    rcases header_ancestors_comparable left.2 right.2 with hk | kh
    · exact Or.inr (Or.inl (header_nested_members J headers strict different hk))
    · exact Or.inl (header_nested_members J headers strict (Ne.symm different) kh)
  · apply Or.inr
    apply Or.inr
    intro v left right
    exact overlaps ⟨v, left, right⟩

variable [DecidableEq V]

theorem collapse_header_strict (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state)
    (p v : V) (edge : HeaderEdge state.headers p v) :
    I.jungle.pre (some p) < I.jungle.pre (some v) := by
  have invariant := collapse_stage_invariant I registered unique success
  have ancestor := invariant.links v p edge
  exact proper_ancestor_pre_lt ancestor.1 ancestor.2

theorem collapse_header_forest (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) :
    (∀ a b v, HeaderEdge state.headers a v → HeaderEdge state.headers b v → a = b) ∧
    (∀ p v, HeaderEdge state.headers p v → ¬ Reach (HeaderEdge state.headers) v p) := by
  refine ⟨header_parent_unique state.headers, ?_⟩
  intro p v edge cycle
  have strict := collapse_header_strict I registered unique success
  have decrease := strict p v edge
  have backwards := header_reach_pre I.jungle state.headers strict cycle
  omega

/-- The manuscript's transitive member sets are the proper descendants of
its final header map, and distinct loops are disjoint or strictly nested. -/
theorem collapse_laminar (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state)
    (h k : V) (different : h ≠ k) :
    ProperSubset (TransitiveMembers state.headers h) (TransitiveMembers state.headers k) ∨
    ProperSubset (TransitiveMembers state.headers k) (TransitiveMembers state.headers h) ∨
    Disjoint (TransitiveMembers state.headers h) (TransitiveMembers state.headers k) := by
  have strict := collapse_header_strict I registered unique success
  have laminar := header_members_laminar I.jungle state.headers strict h k different
  have left := header_members_iff_transitive I.jungle state.headers strict h
  have right := header_members_iff_transitive I.jungle state.headers strict k
  simpa only [ProperSubset, Disjoint, left, right] using laminar

end LNF.Reducible