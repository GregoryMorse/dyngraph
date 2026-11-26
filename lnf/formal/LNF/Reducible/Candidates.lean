module

public import LNF.Reducible.Reattachment

public section

/-! The complete candidate sequence: moved/affected vertices in reverse
new preorder, then the shared real reattachment walks. Existing back-edge
classification is unchanged outside this computed sequence. This proves
only the classification clause, not the separate oracle-body induction. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def recomputeCandidates (new : Jungle V) (vertices moved affected : List V) : List V :=
  reversePreorder {
    vertices := vertices.filter (fun h => decide (h ∈ moved ∨ h ∈ affected))
    edge := fun _ _ => false
    jungle := new
  }

theorem recomputeCandidates_mem (new : Jungle V) (vertices moved affected : List V)
    (registered : ∀ v, v ∈ vertices) (h : V) :
    h ∈ recomputeCandidates new vertices moved affected ↔ h ∈ moved ∨ h ∈ affected := by
  rw [recomputeCandidates, reversePreorder_registered]
  simp [registered h]

theorem recomputeCandidates_order (new : Jungle V) (vertices moved affected : List V)
    (unique : vertices.Nodup) :
    (recomputeCandidates new vertices moved affected).Pairwise
      (fun a b => new.pre (some b) < new.pre (some a)) := by
  exact reversePreorder_strict
    { vertices := vertices.filter (fun h => decide (h ∈ moved ∨ h ∈ affected))
      edge := fun _ _ => false
      jungle := new } (unique.filter _)

theorem recomputeCandidates_nodup (new : Jungle V) (vertices moved affected : List V)
    (unique : vertices.Nodup) : (recomputeCandidates new vertices moved affected).Nodup := by
  apply (recomputeCandidates_order new vertices moved affected unique).imp
  intro a b lower same
  subst b
  exact Nat.lt_irrefl _ lower

@[expose] def repairCandidates (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V) : List V :=
  recomputeCandidates new vertices moved (affectedSet old new headers strict types vertices moved) ++
    reattachmentCandidates new vertices moved

theorem repairCandidates_mem (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V) (registered : ∀ v, v ∈ vertices) (h : V) :
    h ∈ repairCandidates old new headers strict types vertices moved ↔
      h ∈ moved ∨ h ∈ affectedSet old new headers strict types vertices moved ∨
        h ∈ reattachmentCandidates new vertices moved := by
  rw [repairCandidates, List.mem_append, recomputeCandidates_mem new vertices moved _ registered h]
  exact or_assoc

/-- Loss is covered by affected walks; gain is covered by reattachment walks. -/
theorem outside_candidates_back_guard (I K : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (moved : List V) (region : SubtreeRegion I.jungle K.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → I.jungle.parent v = K.jungle.parent v) (z h : V)
    (outside : h ∉ repairCandidates I.jungle K.jungle state.headers
      (maintained_strict_headers I registered unique state forest) state.types I.vertices moved)
    (edge : I.edge z h = true) : staticBack I z h = staticBack K z h := by
  let strict := maintained_strict_headers I registered unique state forest
  have hOutside : h ∉ moved := fun included => outside
    ((repairCandidates_mem I.jungle K.jungle state.headers strict state.types I.vertices moved registered h).mpr (Or.inl included))
  have hUnaffected : h ∉ affectedSet I.jungle K.jungle state.headers strict state.types I.vertices moved :=
    fun included => outside ((repairCandidates_mem I.jungle K.jungle state.headers strict state.types I.vertices moved registered h).mpr
      (Or.inr (Or.inl included)))
  have hUnvisited : h ∉ reattachmentCandidates K.jungle I.vertices moved := fun included => outside
    ((repairCandidates_mem I.jungle K.jungle state.headers strict state.types I.vertices moved registered h).mpr
      (Or.inr (Or.inr included)))
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro oldBack
    have oldGuard := (staticBack_iff I z h).mp oldBack
    apply (staticBack_iff K z h).mpr
    refine ⟨oldGuard.1, ?_⟩
    by_cases ancestor : K.jungle.Anc h z
    · exact ancestor
    · exact False.elim (hUnaffected
        (maintained_lost_back_affected I registered unique state forest K.jungle moved region parents z h edge oldBack ancestor))
  · intro newBack
    have newGuard := (staticBack_iff K z h).mp newBack
    apply (staticBack_iff I z h).mpr
    refine ⟨newGuard.1, ?_⟩
    by_cases ancestor : I.jungle.Anc h z
    · exact ancestor
    · have zMoved : z ∈ moved := by
        by_cases included : z ∈ moved
        · exact included
        · exact False.elim (ancestor ((outside_moved_ancestry_iff I.jungle K.jungle (fun v => v ∈ moved)
            region parents h z included).mpr newGuard.2))
      exact False.elim (hUnvisited (moved_ancestor_candidate K.jungle I.vertices moved registered h z hOutside zMoved newGuard.2))

/-- Exact source clause (i), with the single updated edge explicitly excepted. -/
theorem outside_candidates_back_edges (I K : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (moved : List V) (region : SubtreeRegion I.jungle K.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → I.jungle.parent v = K.jungle.parent v)
    (updated : V × V) (edgeFrame : ∀ z h, (z, h) ≠ updated → I.edge z h = K.edge z h)
    (z h : V) (unchanged : (z, h) ≠ updated)
    (outside : h ∉ repairCandidates I.jungle K.jungle state.headers
      (maintained_strict_headers I registered unique state forest) state.types I.vertices moved) :
    (I.edge z h && staticBack I z h) = (K.edge z h && staticBack K z h) := by
  have sameEdge := edgeFrame z h unchanged
  by_cases present : I.edge z h = true
  · have guard := outside_candidates_back_guard I K registered unique state forest moved region parents z h outside present
    rw [sameEdge, guard]
  · have absent : I.edge z h = false := Bool.eq_false_iff.mpr present
    rw [← sameEdge, absent]
    rfl

/-- Exact finite A/K construction, including phase-local single processing. -/
theorem candidate_definition (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V) (registered : ∀ v, v ∈ vertices) (unique : vertices.Nodup) :
    let affected := affectedSet old new headers strict types vertices moved
    affected.Nodup ∧
      (∀ h, h ∈ affected ↔ ∃ v, v ∈ moved ∧ ((types v = .reducible ∧ h = v) ∨
        h ∈ affectedChain old new headers strict v (headers v))) ∧
      (recomputeCandidates new vertices moved affected).Nodup ∧
      (recomputeCandidates new vertices moved affected).Pairwise
        (fun a b => new.pre (some b) < new.pre (some a)) ∧
      (reattachmentCandidates new vertices moved).Nodup ∧
      (∀ h, h ∈ repairCandidates old new headers strict types vertices moved ↔
        h ∈ moved ∨ h ∈ affected ∨
          ∃ v p, v ∈ moved ∧ new.parent v = some p ∧ p ∉ moved ∧ new.Anc h p) := by
  dsimp only
  refine ⟨affectedSet_nodup old new headers strict types vertices moved unique,
    affectedSet_mem old new headers strict types vertices moved registered,
    recomputeCandidates_nodup new vertices moved _ unique,
    recomputeCandidates_order new vertices moved _ unique,
    reattachmentCandidates_nodup new vertices moved, ?_⟩
  intro h
  rw [repairCandidates_mem old new headers strict types vertices moved registered h,
    reattachmentCandidates_exact new vertices moved registered h]

end LNF.Reducible