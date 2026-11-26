module

public import LNF.Reducible.LocalCollection
public import LNF.Reducible.Replay

public section

/-! Actual disjoint-candidate frames. The required read agreement is derived
from validated subtree writes and jungle ancestor comparability. Exact
collector bodies, seed scans and abort verdicts are therefore unchanged. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u}

abbrev DisjointSubtrees (J : Jungle V) (left right : V) : Prop :=
  ∀ v, J.Anc left v → ¬ J.Anc right v

theorem disjointSubtrees_symm (J : Jungle V) (left right : V) (apart : DisjointSubtrees J left right) :
    DisjointSubtrees J right left := fun v belowRight belowLeft => apart v belowLeft belowRight

theorem disjointSubtrees_of_incomparable (J : Jungle V) (left right : V)
    (notLeft : ¬ J.Anc left right) (notRight : ¬ J.Anc right left) : DisjointSubtrees J left right := by
  intro v belowLeft belowRight
  rcases ancestor_comparable J belowLeft belowRight with leftAncestor | rightAncestor
  · exact notLeft leftAncestor
  · exact notRight rightAncestor

variable [DecidableEq V]

/-- Every primitive read inside h is unchanged by the completed write at b. -/
theorem disjoint_collect_reads (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head other : V) (apart : DisjointSubtrees I.jungle head other) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper other) = some body) :
    SubtreeReads I headers overlay (writeBody overlay other body) proper
      (dynamic_collect_preserves_proper I registered headers overlay proper other collected) head := by
  apply subtreeReads_of_links
  intro v below
  have outside : v ∉ body := by
    intro included
    have allowed := collected_body_allowed _ registered collected included
    have inOther := (repair_allowed_key_iff I headers overlay proper other v).mp allowed
    exact apart v below inOther
  simp only [effectiveHeaders, body_write_frame overlay other body v outside]

theorem disjoint_collect_seeds (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head other : V) (apart : DisjointSubtrees I.jungle head other) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper other) = some body) :
    repairSeeds I headers overlay proper head = repairSeeds I headers (writeBody overlay other body)
      (dynamic_collect_preserves_proper I registered headers overlay proper other collected) head := by
  funext key
  exact repair_seeds_equal I headers overlay _ proper _ head
    (disjoint_collect_reads I registered headers overlay proper head other apart collected) key

/-- Both successful body lists and failures are preserved by an actual disjoint capture. -/
theorem disjoint_collect_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head other : V) (apart : DisjointSubtrees I.jungle head other) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper other) = some body) :
    collectValidate (repairCollection I headers overlay proper head) =
    collectValidate (repairCollection I headers (writeBody overlay other body)
      (dynamic_collect_preserves_proper I registered headers overlay proper other collected) head) :=
  repair_collection_equal I registered headers overlay _ proper _ head
    (disjoint_collect_reads I registered headers overlay proper head other apart collected)

theorem disjoint_collected_bodies (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (left right : V) (apart : DisjointSubtrees I.jungle left right) {leftBody rightBody : List V}
    (leftCollected : collectValidate (repairCollection I headers overlay proper left) = some leftBody)
    (rightCollected : collectValidate (repairCollection I headers overlay proper right) = some rightBody) :
    ∀ v, v ∈ leftBody → v ∉ rightBody := by
  intro v inLeft inRight
  have leftAllowed := collected_body_allowed _ registered leftCollected inLeft
  have rightAllowed := collected_body_allowed _ registered rightCollected inRight
  exact apart v ((repair_allowed_key_iff I headers overlay proper left v).mp leftAllowed)
    ((repair_allowed_key_iff I headers overlay proper right v).mp rightAllowed)

/-- Commuting disjoint writes retains record multiplicity and all record payloads. -/
@[expose] def OverlayPermutation (left right : Overlay V) : Prop :=
  left.heads = right.heads ∧ left.records.Perm right.records

theorem writeBody_disjoint_permutation (overlay : Overlay V) (left right : V) (leftBody rightBody : List V)
    (apart : ∀ v, v ∈ leftBody → v ∉ rightBody) :
    OverlayPermutation (writeBody (writeBody overlay left leftBody) right rightBody)
      (writeBody (writeBody overlay right rightBody) left leftBody) := by
  constructor
  · funext v
    by_cases inLeft : v ∈ leftBody
    · have notRight := apart v inLeft
      simp [writeBody, inLeft, notRight]
    · by_cases inRight : v ∈ rightBody <;> simp [writeBody, inLeft, inRight]
  · change (overlay.records ++ [(some left, leftBody)] ++ [(some right, rightBody)]).Perm
      (overlay.records ++ [(some right, rightBody)] ++ [(some left, leftBody)])
    simpa only [List.append_assoc, List.singleton_append] using
      (List.Perm.refl overlay.records).append (List.Perm.swap (some left, leftBody) (some right, rightBody) []).symm


omit [DecidableEq V] in
theorem overlayPermutation_refl (overlay : Overlay V) : OverlayPermutation overlay overlay :=
  ⟨rfl, List.Perm.refl _⟩

omit [DecidableEq V] in
theorem overlayPermutation_symm {left right : Overlay V} (same : OverlayPermutation left right) :
    OverlayPermutation right left := ⟨same.1.symm, same.2.symm⟩

theorem writeBody_permutation {left right : Overlay V} (same : OverlayPermutation left right)
    (head : V) (body : List V) : OverlayPermutation (writeBody left head body) (writeBody right head body) := by
  constructor
  · funext v
    simp only [writeBody, same.1]
  · exact same.2.append (List.Perm.refl _)

/-- Outcomes agree on failure, effective links and the multiset of capture records. -/
@[expose] def RepairResultPermutation : Option (Overlay V) → Option (Overlay V) → Prop
  | none, none => True
  | some left, some right => OverlayPermutation left right
  | _, _ => False

omit [DecidableEq V] in
theorem repairResultPermutation_refl (result : Option (Overlay V)) : RepairResultPermutation result result := by
  cases result with
  | none => trivial
  | some overlay => exact overlayPermutation_refl overlay

omit [DecidableEq V] in
theorem repairResultPermutation_symm {left right : Option (Overlay V)}
    (same : RepairResultPermutation left right) : RepairResultPermutation right left := by
  cases left <;> cases right
  · trivial
  · exact False.elim same
  · exact False.elim same
  · exact overlayPermutation_symm same

/-- Every remaining actual candidate program preserves the observational equality. -/
theorem repairStages_permutation (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right)
    (same : OverlayPermutation left right) :
    RepairResultPermutation (repairStages I registered headers candidates left leftProper)
      (repairStages I registered headers candidates right rightProper) := by
  induction candidates generalizing left right with
  | nil => exact same
  | cons head rest ih =>
    have reads : SubtreeReads I headers left right leftProper rightProper head := by
      apply subtreeReads_of_links
      intro v _
      simp only [effectiveHeaders, same.1]
    have seeds : repairSeeds I headers left leftProper head = repairSeeds I headers right rightProper head := by
      funext key
      exact repair_seeds_equal I headers left right leftProper rightProper head reads key
    have collection := repair_collection_equal I registered headers left right leftProper rightProper head reads
    by_cases seeded : I.vertices.any (repairSeeds I headers left leftProper head) = true
    · have rightSeeded : I.vertices.any (repairSeeds I headers right rightProper head) = true := by
        rw [← seeds]
        exact seeded
      cases collected : collectValidate (repairCollection I headers left leftProper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest left leftProper seeded collected,
          repairStages_rejected I registered headers head rest right rightProper rightSeeded (collection.symm.trans collected)]
        trivial
      | some body =>
        rw [repairStages_collected I registered headers head rest left leftProper seeded body collected,
          repairStages_collected I registered headers head rest right rightProper rightSeeded body (collection.symm.trans collected)]
        exact ih _ _ _ _ (writeBody_permutation same head body)
    · have empty := Bool.eq_false_iff.mpr seeded
      have rightEmpty : I.vertices.any (repairSeeds I headers right rightProper head) = false := by
        rw [← seeds]
        exact empty
      rw [repairStages_seedless I registered headers head rest left leftProper empty,
        repairStages_seedless I registered headers head rest right rightProper rightEmpty]
      exact ih left right leftProper rightProper same


/-- An initially empty disjoint candidate also stays empty after the other capture. -/
theorem repairStages_disjoint_seedless (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head other : V) (rest : List V) (apart : DisjointSubtrees I.jungle head other)
    (emptyOther : I.vertices.any (repairSeeds I headers overlay proper other) = false) :
    repairStages I registered headers (head :: other :: rest) overlay proper =
      repairStages I registered headers (head :: rest) overlay proper := by
  by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
  · cases collected : collectValidate (repairCollection I headers overlay proper head) with
    | none =>
      rw [repairStages_rejected I registered headers head (other :: rest) overlay proper seeded collected,
        repairStages_rejected I registered headers head rest overlay proper seeded collected]
    | some body =>
      rw [repairStages_collected I registered headers head (other :: rest) overlay proper seeded body collected,
        repairStages_collected I registered headers head rest overlay proper seeded body collected]
      apply repairStages_seedless
      rw [← disjoint_collect_seeds I registered headers overlay proper other head
        (disjointSubtrees_symm I.jungle head other apart) collected]
      exact emptyOther
  · have empty := Bool.eq_false_iff.mpr seeded
    rw [repairStages_seedless I registered headers head (other :: rest) overlay proper empty,
      repairStages_seedless I registered headers other rest overlay proper emptyOther,
      repairStages_seedless I registered headers head rest overlay proper empty]

/-- Adjacent disjoint candidates commute through an arbitrary common suffix.
The conclusion includes seedless skips, validation failures, and successful
captures; the chronological record list is compared by permutation. -/
theorem repairStages_disjoint_pair (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (left right : V) (rest : List V) (apart : DisjointSubtrees I.jungle left right) :
    RepairResultPermutation (repairStages I registered headers (left :: right :: rest) overlay proper)
      (repairStages I registered headers (right :: left :: rest) overlay proper) := by
  have reverseApart := disjointSubtrees_symm I.jungle left right apart
  by_cases leftSeeded : I.vertices.any (repairSeeds I headers overlay proper left) = true
  · by_cases rightSeeded : I.vertices.any (repairSeeds I headers overlay proper right) = true
    · cases leftCollected : collectValidate (repairCollection I headers overlay proper left) with
      | none =>
        rw [repairStages_rejected I registered headers left (right :: rest) overlay proper leftSeeded leftCollected]
        cases rightCollected : collectValidate (repairCollection I headers overlay proper right) with
        | none =>
          rw [repairStages_rejected I registered headers right (left :: rest) overlay proper rightSeeded rightCollected]
          trivial
        | some rightBody =>
          have leftSeeds := disjoint_collect_seeds I registered headers overlay proper left right apart rightCollected
          have leftAfter : I.vertices.any (repairSeeds I headers (writeBody overlay right rightBody)
              (dynamic_collect_preserves_proper I registered headers overlay proper right rightCollected) left) = true := by
            rw [← leftSeeds]
            exact leftSeeded
          have leftReject := (disjoint_collect_frame I registered headers overlay proper left right apart rightCollected).symm.trans leftCollected
          rw [repairStages_collected I registered headers right (left :: rest) overlay proper rightSeeded rightBody rightCollected,
            repairStages_rejected I registered headers left rest _ _ leftAfter leftReject]
          trivial
      | some leftBody =>
        have rightSeeds := disjoint_collect_seeds I registered headers overlay proper right left reverseApart leftCollected
        have rightAfter : I.vertices.any (repairSeeds I headers (writeBody overlay left leftBody)
            (dynamic_collect_preserves_proper I registered headers overlay proper left leftCollected) right) = true := by
          rw [← rightSeeds]
          exact rightSeeded
        have rightFrame := disjoint_collect_frame I registered headers overlay proper right left reverseApart leftCollected
        cases rightCollected : collectValidate (repairCollection I headers overlay proper right) with
        | none =>
          rw [repairStages_collected I registered headers left (right :: rest) overlay proper leftSeeded leftBody leftCollected,
            repairStages_rejected I registered headers right rest _ _ rightAfter (rightFrame.symm.trans rightCollected),
            repairStages_rejected I registered headers right (left :: rest) overlay proper rightSeeded rightCollected]
          trivial
        | some rightBody =>
          have leftSeeds := disjoint_collect_seeds I registered headers overlay proper left right apart rightCollected
          have leftAfter : I.vertices.any (repairSeeds I headers (writeBody overlay right rightBody)
              (dynamic_collect_preserves_proper I registered headers overlay proper right rightCollected) left) = true := by
            rw [← leftSeeds]
            exact leftSeeded
          have leftFrame := disjoint_collect_frame I registered headers overlay proper left right apart rightCollected
          rw [repairStages_collected I registered headers left (right :: rest) overlay proper leftSeeded leftBody leftCollected,
            repairStages_collected I registered headers right rest _ _ rightAfter rightBody (rightFrame.symm.trans rightCollected),
            repairStages_collected I registered headers right (left :: rest) overlay proper rightSeeded rightBody rightCollected,
            repairStages_collected I registered headers left rest _ _ leftAfter leftBody (leftFrame.symm.trans leftCollected)]
          apply repairStages_permutation
          exact writeBody_disjoint_permutation overlay left right leftBody rightBody
            (disjoint_collected_bodies I registered headers overlay proper left right apart leftCollected rightCollected)
    · have empty := Bool.eq_false_iff.mpr rightSeeded
      rw [repairStages_disjoint_seedless I registered headers overlay proper left right rest apart empty,
        repairStages_seedless I registered headers right (left :: rest) overlay proper empty]
      exact repairResultPermutation_refl _
  · have empty := Bool.eq_false_iff.mpr leftSeeded
    rw [repairStages_seedless I registered headers left (right :: rest) overlay proper empty,
      repairStages_disjoint_seedless I registered headers overlay proper right left rest reverseApart empty]
    exact repairResultPermutation_refl _

end LNF.Reducible