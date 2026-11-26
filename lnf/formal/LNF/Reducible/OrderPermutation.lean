module

public import LNF.Reducible.DisjointCandidates
public import LNF.Reducible.Repair

public section

/-! Permutation of candidate antichains in the actual repair program.
This isolates the disjoint case; nested candidates require an additional
late-descendant theorem and are not covered by the antichain premise. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u}

theorem overlayPermutation_trans {first second third : Overlay V}
    (left : OverlayPermutation first second) (right : OverlayPermutation second third) :
    OverlayPermutation first third := ⟨left.1.trans right.1, left.2.trans right.2⟩

theorem repairResultPermutation_trans {first second third : Option (Overlay V)}
    (left : RepairResultPermutation first second) (right : RepairResultPermutation second third) :
    RepairResultPermutation first third := by
  cases first <;> cases second <;> cases third
  all_goals first
    | exact False.elim left
    | exact False.elim right
    | exact overlayPermutation_trans left right
    | trivial

/-- Repeated entries are permitted; distinct headers have disjoint subtrees. -/
def CandidateAntichain (J : Jungle V) (candidates : List V) : Prop :=
  ∀ left, left ∈ candidates → ∀ right, right ∈ candidates → left ≠ right → DisjointSubtrees J left right

theorem candidateAntichain_perm {J : Jungle V} {first second : List V}
    (permutation : first.Perm second) (apart : CandidateAntichain J first) : CandidateAntichain J second := by
  intro left inLeft right inRight different
  exact apart left (permutation.mem_iff.mpr inLeft) right (permutation.mem_iff.mpr inRight) different

variable [DecidableEq V]

/-- A common already-scheduled prefix may be placed before two equivalent tails. -/
theorem repairStages_prefix_congruence (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (history first second : List V)
    (tails : ∀ overlay : Overlay V, ∀ proper : ProperEffective I.jungle headers overlay,
      RepairResultPermutation (repairStages I registered headers first overlay proper)
        (repairStages I registered headers second overlay proper))
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    RepairResultPermutation (repairStages I registered headers (history ++ first) overlay proper)
      (repairStages I registered headers (history ++ second) overlay proper) := by
  induction history generalizing overlay with
  | nil => exact tails overlay proper
  | cons head rest ih =>
    change RepairResultPermutation (repairStages I registered headers (head :: (rest ++ first)) overlay proper)
      (repairStages I registered headers (head :: (rest ++ second)) overlay proper)
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head (rest ++ first) overlay proper seeded collected,
          repairStages_rejected I registered headers head (rest ++ second) overlay proper seeded collected]
        trivial
      | some body =>
        rw [repairStages_collected I registered headers head (rest ++ first) overlay proper seeded body collected,
          repairStages_collected I registered headers head (rest ++ second) overlay proper seeded body collected]
        exact ih _ _
    · have empty := Bool.eq_false_iff.mpr seeded
      rw [repairStages_seedless I registered headers head (rest ++ first) overlay proper empty,
        repairStages_seedless I registered headers head (rest ++ second) overlay proper empty]
      exact ih overlay proper

/-- Arbitrary permutation is sound when all distinct candidate subtrees are disjoint.
The result covers complete programs, not a pair of assumed successful writes. -/
theorem repairStages_antichain_permutation (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) {first second : List V} (permutation : first.Perm second)
    (apart : CandidateAntichain I.jungle first) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    RepairResultPermutation (repairStages I registered headers first overlay proper)
      (repairStages I registered headers second overlay proper) := by
  induction permutation generalizing overlay with
  | nil => exact repairResultPermutation_refl _
  | cons head permutation ih =>
    apply repairStages_prefix_congruence I registered headers [head]
    intro next nextProper
    apply ih
    intro left inLeft right inRight different
    exact apart left (List.mem_cons_of_mem head inLeft) right (List.mem_cons_of_mem head inRight) different
  | swap left right rest =>
    by_cases same : left = right
    · subst right
      exact repairResultPermutation_refl _
    · apply repairStages_disjoint_pair
      exact apart right (by simp) left (by simp) (Ne.symm same)
  | trans first second ihFirst ihSecond =>
    exact repairResultPermutation_trans (ihFirst apart overlay proper)
      (ihSecond (candidateAntichain_perm first apart) overlay proper)

/-- No disjoint intervening capture can revive a seedless candidate. -/
theorem repairStages_disjoint_history_seedless (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (head : V) (history rest : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (apart : ∀ other, other ∈ history → DisjointSubtrees I.jungle head other)
    (empty : I.vertices.any (repairSeeds I headers overlay proper head) = false) :
    repairStages I registered headers (history ++ head :: rest) overlay proper =
      repairStages I registered headers (history ++ rest) overlay proper := by
  induction history generalizing overlay with
  | nil => exact repairStages_seedless I registered headers head rest overlay proper empty
  | cons other history ih =>
    change repairStages I registered headers (other :: (history ++ head :: rest)) overlay proper =
      repairStages I registered headers (other :: (history ++ rest)) overlay proper
    have later : ∀ vertex, vertex ∈ history → DisjointSubtrees I.jungle head vertex :=
      fun vertex included => apart vertex (List.mem_cons_of_mem other included)
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper other) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper other) with
      | none =>
        rw [repairStages_rejected I registered headers other (history ++ head :: rest) overlay proper seeded collected,
          repairStages_rejected I registered headers other (history ++ rest) overlay proper seeded collected]
      | some body =>
        rw [repairStages_collected I registered headers other (history ++ head :: rest) overlay proper seeded body collected,
          repairStages_collected I registered headers other (history ++ rest) overlay proper seeded body collected]
        apply ih _ _ later
        rw [← disjoint_collect_seeds I registered headers overlay proper head other
          (apart other List.mem_cons_self) collected]
        exact empty
    · have otherEmpty := Bool.eq_false_iff.mpr seeded
      rw [repairStages_seedless I registered headers other (history ++ head :: rest) overlay proper otherEmpty,
        repairStages_seedless I registered headers other (history ++ rest) overlay proper otherEmpty]
      exact ih overlay proper later empty

/-- A repeated header can be removed after any sequence of disjoint captures.
This is exact program equality, including the chronological record list. -/
theorem repairStages_disjoint_duplicate (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (head : V) (history rest : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (apart : ∀ other, other ∈ history → DisjointSubtrees I.jungle head other) :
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
      exact repairStages_disjoint_history_seedless I registered headers head history rest _ _ apart
        (dynamic_collect_seeds_empty I registered headers overlay proper head collected)
  · have empty := Bool.eq_false_iff.mpr seeded
    rw [repairStages_seedless I registered headers head (history ++ head :: rest) overlay proper empty,
      repairStages_seedless I registered headers head (history ++ rest) overlay proper empty]
    exact repairStages_disjoint_history_seedless I registered headers head history rest overlay proper apart empty

/-- Promotions and demotions depend on recorded headers, not chronological order. -/
theorem recordedHeader_permutation {left right : Overlay V} (same : OverlayPermutation left right) (head : V) :
    recordedHeader left head = recordedHeader right head := by
  apply Bool.eq_iff_iff.mpr
  rw [recordedHeader_iff, recordedHeader_iff]
  constructor
  · rintro ⟨body, included⟩
    exact ⟨body, same.2.mem_iff.mp included⟩
  · rintro ⟨body, included⟩
    exact ⟨body, same.2.mem_iff.mpr included⟩

theorem demotedHeaders_permutation (affected : List V) (types : V → LoopType)
    {left right : Overlay V} (same : OverlayPermutation left right) :
    demotedHeaders affected types left = demotedHeaders affected types right := by
  apply List.filter_congr
  intro head _
  rw [recordedHeader_permutation same head]

end LNF.Reducible
