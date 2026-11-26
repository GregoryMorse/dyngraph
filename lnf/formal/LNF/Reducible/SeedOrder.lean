module

import LNF.Reducible.QueryOrder
public import LNF.Reducible.OrderPermutation

public section

/-! Seed stability after captures at earlier-preorder headers.
Frozen-query fixed points prevent such a capture from rewriting a key that
is directly headed by the prospective header. Combining that fact with the
query frame transports the exact live seed scan. This covers intervening
ancestor captures without assuming a rebuilt oracle forest. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

/-- An earlier capture preserves precisely the direct-header exclusion test. -/
theorem dynamic_collect_earlier_head_test (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head other : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper other) = some body)
    (earlier : I.jungle.pre (some other) < I.jungle.pre (some head)) (key : V) :
    effectiveHeaders headers overlay.heads key = some head ↔
      effectiveHeaders headers (writeBody overlay other body).heads key = some head := by
  by_cases included : key ∈ body
  · have oldNotHead : effectiveHeaders headers overlay.heads key ≠ some head := by
      intro atHead
      have fixed := dynamic_collect_fixed I registered headers overlay proper other collected key included
      have stopped := (overlay_findLoopHead_correct I.jungle headers overlay.heads
        (properEffective_strict I.jungle headers overlay proper) key other).1
      rw [fixed] at stopped
      apply climb_stop_disjoint stopped atHead
      intro contains
      have weak := contains.1
      omega
    have different : other ≠ head := by
      intro same
      subst other
      omega
    have newNotHead : effectiveHeaders headers (writeBody overlay other body).heads key ≠ some head := by
      rw [effectiveHeaders, body_write_member overlay other body key included]
      intro equal
      exact different (Option.some.inj equal)
    exact ⟨fun equal => False.elim (oldNotHead equal), fun equal => False.elim (newNotHead equal)⟩
  · simp only [effectiveHeaders, body_write_frame overlay other body key included]

/-- Exact seed function equality, including all raw-source admission guards. -/
theorem dynamic_collect_earlier_seeds_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head other : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper other) = some body)
    (earlier : I.jungle.pre (some other) < I.jungle.pre (some head)) :
    repairSeeds I headers overlay proper head = repairSeeds I headers (writeBody overlay other body)
      (dynamic_collect_preserves_proper I registered headers overlay proper other collected) head := by
  funext key
  apply Bool.eq_iff_iff.mpr
  rw [repairSeeds_iff, repairSeeds_iff]
  have headTest := dynamic_collect_earlier_head_test I registered headers overlay proper head other collected earlier key
  constructor
  · rintro ⟨z, inRegistry, edge, back, oldQuery, different, unabsorbed⟩
    have frame := dynamic_collect_later_query_frame I registered headers overlay proper head other collected
      (Nat.le_of_lt earlier) z ((staticBack_iff I z head).mp back).2
    exact ⟨z, inRegistry, edge, back, frame.trans oldQuery, different,
      fun equal => unabsorbed (headTest.mpr equal)⟩
  · rintro ⟨z, inRegistry, edge, back, newQuery, different, unabsorbed⟩
    have frame := dynamic_collect_later_query_frame I registered headers overlay proper head other collected
      (Nat.le_of_lt earlier) z ((staticBack_iff I z head).mp back).2
    exact ⟨z, inRegistry, edge, back, frame.symm.trans newQuery, different,
      fun equal => unabsorbed (headTest.mp equal)⟩

/-- Same-header, earlier-header and disjoint writes cannot revive empty seeds. -/
theorem dynamic_collect_preserves_empty_seeds (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head other : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper other) = some body)
    (compatible : I.jungle.pre (some other) ≤ I.jungle.pre (some head) ∨ DisjointSubtrees I.jungle head other)
    (empty : I.vertices.any (repairSeeds I headers overlay proper head) = false) :
    I.vertices.any (repairSeeds I headers (writeBody overlay other body)
      (dynamic_collect_preserves_proper I registered headers overlay proper other collected) head) = false := by
  rcases compatible with noLater | disjoint
  · by_cases earlier : I.jungle.pre (some other) < I.jungle.pre (some head)
    · rw [← dynamic_collect_earlier_seeds_frame I registered headers overlay proper head other collected earlier]
      exact empty
    · have samePre : I.jungle.pre (some other) = I.jungle.pre (some head) := by omega
      have same : other = head := Option.some.inj (I.jungle.pre_injective _ _ samePre)
      subst other
      exact dynamic_collect_seeds_empty I registered headers overlay proper head collected
  · rw [← disjoint_collect_seeds I registered headers overlay proper head other disjoint collected]
    exact empty

/-- Intervening ancestors and disjoint candidates preserve an empty header scan. -/
theorem repairStages_earlier_history_seedless (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (head : V) (history rest : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (compatible : ∀ other, other ∈ history →
      I.jungle.pre (some other) ≤ I.jungle.pre (some head) ∨ DisjointSubtrees I.jungle head other)
    (empty : I.vertices.any (repairSeeds I headers overlay proper head) = false) :
    repairStages I registered headers (history ++ head :: rest) overlay proper =
      repairStages I registered headers (history ++ rest) overlay proper := by
  induction history generalizing overlay with
  | nil => exact repairStages_seedless I registered headers head rest overlay proper empty
  | cons other history ih =>
    change repairStages I registered headers (other :: (history ++ head :: rest)) overlay proper =
      repairStages I registered headers (other :: (history ++ rest)) overlay proper
    have later : ∀ vertex, vertex ∈ history →
        I.jungle.pre (some vertex) ≤ I.jungle.pre (some head) ∨ DisjointSubtrees I.jungle head vertex :=
      fun vertex included => compatible vertex (List.mem_cons_of_mem other included)
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper other) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper other) with
      | none =>
        rw [repairStages_rejected I registered headers other (history ++ head :: rest) overlay proper seeded collected,
          repairStages_rejected I registered headers other (history ++ rest) overlay proper seeded collected]
      | some body =>
        rw [repairStages_collected I registered headers other (history ++ head :: rest) overlay proper seeded body collected,
          repairStages_collected I registered headers other (history ++ rest) overlay proper seeded body collected]
        exact ih _ _ later (dynamic_collect_preserves_empty_seeds I registered headers overlay proper head other
          collected (compatible other List.mem_cons_self) empty)
    · have otherEmpty := Bool.eq_false_iff.mpr seeded
      rw [repairStages_seedless I registered headers other (history ++ head :: rest) overlay proper otherEmpty,
        repairStages_seedless I registered headers other (history ++ rest) overlay proper otherEmpty]
      exact ih overlay proper later empty

/-- A completed header is not run again after such a mixed intervening history. -/
theorem repairStages_earlier_duplicate (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (head : V) (history rest : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (compatible : ∀ other, other ∈ history →
      I.jungle.pre (some other) ≤ I.jungle.pre (some head) ∨ DisjointSubtrees I.jungle head other) :
    repairStages I registered headers (head :: (history ++ head :: rest)) overlay proper =
      repairStages I registered headers (head :: (history ++ rest)) overlay proper := by
  by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
  · cases collected : collectValidate (repairCollection I headers overlay proper head) with
    | none =>
      rw [repairStages_rejected I registered headers head (history ++ head :: rest) overlay proper seeded collected,
        repairStages_rejected I registered headers head (history ++ rest) overlay proper seeded collected]
    | some body =>
      rw [repairStages_collected I registered headers head (history ++ head :: rest) overlay proper seeded body collected,
        repairStages_collected I registered headers head (history ++ rest) overlay proper seeded body collected]
      exact repairStages_earlier_history_seedless I registered headers head history rest _ _ compatible
        (dynamic_collect_seeds_empty I registered headers overlay proper head collected)
  · have empty := Bool.eq_false_iff.mpr seeded
    rw [repairStages_seedless I registered headers head (history ++ head :: rest) overlay proper empty,
      repairStages_seedless I registered headers head (history ++ rest) overlay proper empty]
    exact repairStages_earlier_history_seedless I registered headers head history rest overlay proper compatible empty

omit [DecidableEq V] in
/-- Every header outside the proper descendants is covered by the seed frame. -/
theorem earlier_or_disjoint_of_not_descendant (J : Jungle V) (head other : V)
    (notDescendant : ¬ (J.Anc head other ∧ head ≠ other)) :
    J.pre (some other) ≤ J.pre (some head) ∨ DisjointSubtrees J head other := by
  by_cases contains : J.Anc other head
  · exact Or.inl ((ancestor_iff_interval J other head).mp contains).1
  · have different : head ≠ other := by
      intro same
      subst other
      exact contains (ancestor_refl J head)
    exact Or.inr (disjointSubtrees_of_incomparable J head other
      (fun below => notDescendant ⟨below, different⟩) contains)

/-- Only proper-descendant intervening captures need the additional forest argument. -/
theorem repairStages_no_descendant_duplicate (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (head : V) (history rest : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (noDescendant : ∀ other, other ∈ history → ¬ (I.jungle.Anc head other ∧ head ≠ other)) :
    repairStages I registered headers (head :: (history ++ head :: rest)) overlay proper =
      repairStages I registered headers (head :: (history ++ rest)) overlay proper :=
  repairStages_earlier_duplicate I registered headers head history rest overlay proper
    (fun other included => earlier_or_disjoint_of_not_descendant I.jungle head other (noDescendant other included))

end LNF.Reducible
