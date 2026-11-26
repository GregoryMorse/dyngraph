module
public import ActualInvariantLoopFamilies
public import SumPermutationOrbits

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {I : Type u}

theorem identity_permutation_orbit_eq {a b : V}
    (same : SamePermutationOrbit (LabelIso.identity V) a b) : a = b := by
  let selected : InvariantPredicate (LabelIso.identity V) :=
    ⟨fun vertex => vertex = a, fun _ => Iff.rfl⟩
  exact ((invariant_predicate_constant_on_orbit selected same).mp rfl).symm

def identityPermutationOrbitLabels (V : Type u) :
    LabelIso (PermutationOrbit (LabelIso.identity V)) V where
  forward := Quotient.lift (fun vertex => vertex)
    (fun _ _ same => identity_permutation_orbit_eq same)
  backward := permutationOrbitOf (LabelIso.identity V)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h vertex => rfl
  right_inverse := fun _ => rfl

abbrev FreeMarkedLoopVertex (permutation : LabelIso V V)
    (marks forbidden : InvariantPredicate permutation) :=
  {vertex : V // marks.val vertex ∧ ¬ forbidden.val vertex}

noncomputable def allowedMarkedLoopLabels (permutation : LabelIso V V)
    (marks forbidden : InvariantPredicate permutation)
    (within : ∀ vertex, forbidden.val vertex → marks.val vertex) :
    LabelIso {vertex // ¬ forbidden.val vertex}
      (Sum (FreeMarkedLoopVertex permutation marks forbidden) {vertex // ¬ marks.val vertex}) := by
  classical
  exact {
    forward := fun vertex => if marked : marks.val vertex.val
      then Sum.inl ⟨vertex.val, marked, vertex.property⟩
      else Sum.inr ⟨vertex.val, marked⟩
    backward := fun vertex => match vertex with
      | .inl marked => ⟨marked.val, marked.property.2⟩
      | .inr unmarked => ⟨unmarked.val, fun blocked => unmarked.property (within _ blocked)⟩
    left_inverse := by
      intro vertex
      apply Subtype.ext
      by_cases marked : marks.val vertex.val
      · simp only [dif_pos marked]
      · simp only [dif_neg marked]
    right_inverse := by
      intro vertex
      cases vertex with
      | inl marked => simp only [dif_pos marked.property.1]
      | inr unmarked => simp only [dif_neg unmarked.property] }

theorem allowed_marked_loop_labels_commute (permutation : LabelIso V V)
    (marks forbidden : InvariantPredicate permutation)
    (within : ∀ vertex, forbidden.val vertex → marks.val vertex)
    (fixed : ∀ vertex, marks.val vertex → permutation.forward vertex = vertex)
    (vertex : {vertex // ¬ forbidden.val vertex}) :
    (allowedMarkedLoopLabels permutation marks forbidden within).forward
      ((allowedInvariantLoopPermutation permutation forbidden).forward vertex) =
      ((LabelIso.identity (FreeMarkedLoopVertex permutation marks forbidden)).sum
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marks))).forward
          ((allowedMarkedLoopLabels permutation marks forbidden within).forward vertex) := by
  classical
  by_cases marked : marks.val vertex.val
  · have same : (allowedInvariantLoopPermutation permutation forbidden).forward vertex = vertex :=
      Subtype.ext (fixed vertex.val marked)
    rw [same]
    simp only [allowedMarkedLoopLabels, dif_pos marked, LabelIso.sum, LabelIso.identity]
    rfl
  · have nextUnmarked : ¬ marks.val (permutation.forward vertex.val) :=
      fun next => marked ((marks.property vertex.val).mpr next)
    simp only [allowedMarkedLoopLabels, allowedInvariantLoopPermutation, invariantSubsetPermutation,
      complementInvariantPredicate, dif_neg marked, dif_neg nextUnmarked,
      LabelIso.sum, Sum.map_inr]

noncomputable def allowedMarkedLoopProfileLabels (permutation : LabelIso V V)
    (marks forbidden : InvariantPredicate permutation)
    (within : ∀ vertex, forbidden.val vertex → marks.val vertex)
    (fixed : ∀ vertex, marks.val vertex → permutation.forward vertex = vertex)
    (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marks)) sizes positive) :
    LabelIso (PermutationOrbit (allowedInvariantLoopPermutation permutation forbidden))
      (Sum (FreeMarkedLoopVertex permutation marks forbidden) I) := by
  let markedPermutation := LabelIso.identity (FreeMarkedLoopVertex permutation marks forbidden)
  let unmarkedPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation marks)
  let relabeled := permutationOrbitRelabelLabels
    (allowedMarkedLoopLabels permutation marks forbidden within)
    (allowedInvariantLoopPermutation permutation forbidden) (markedPermutation.sum unmarkedPermutation)
    (allowed_marked_loop_labels_commute permutation marks forbidden within fixed)
  let markedLabels := identityPermutationOrbitLabels (FreeMarkedLoopVertex permutation marks forbidden)
  let unmarkedLabels := cycleAtlasOrbitIndexLabels atlas
  let combine : LabelIso (Sum (PermutationOrbit markedPermutation) (PermutationOrbit unmarkedPermutation))
      (Sum (FreeMarkedLoopVertex permutation marks forbidden) I) := {
    forward := Sum.map markedLabels.forward unmarkedLabels.forward
    backward := Sum.map markedLabels.backward unmarkedLabels.backward
    left_inverse := by
      intro vertex
      cases vertex <;> simp only [Sum.map_inl, Sum.map_inr,
        markedLabels.left_inverse, unmarkedLabels.left_inverse]
    right_inverse := by
      intro vertex
      cases vertex <;> simp only [Sum.map_inl, Sum.map_inr,
        markedLabels.right_inverse, unmarkedLabels.right_inverse] }
  exact (relabeled.trans (sumPermutationOrbitLabels markedPermutation unmarkedPermutation).symm).trans combine

noncomputable def freeMarkedLoopListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks forbidden : InvariantPredicate permutation) :
    FiniteListing (FreeMarkedLoopVertex permutation marks forbidden) :=
  subtypeListing vertices (fun vertex => marks.val vertex ∧ ¬ forbidden.val vertex)

theorem allowed_marked_loop_profile_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks forbidden : InvariantPredicate permutation)
    (within : ∀ vertex, forbidden.val vertex → marks.val vertex)
    (fixed : ∀ vertex, marks.val vertex → permutation.forward vertex = vertex)
    (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marks)) sizes positive) :
    (quotientListing (allowedLoopListing vertices forbidden.val)
      (permutationOrbitSetoid (allowedInvariantLoopPermutation permutation forbidden))).elements.length =
      indices.elements.length + (freeMarkedLoopListing vertices permutation marks forbidden).elements.length := by
  let labels := allowedMarkedLoopProfileLabels permutation marks forbidden within fixed sizes positive atlas
  have counted := bijection_listing_length
    (quotientListing (allowedLoopListing vertices forbidden.val)
      (permutationOrbitSetoid (allowedInvariantLoopPermutation permutation forbidden)))
    (sumListing (freeMarkedLoopListing vertices permutation marks forbidden) indices)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  simp only [sumListing, List.length_append, List.length_map] at counted
  exact counted.trans (Nat.add_comm _ _)

theorem invariant_loop_property_profile_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (Q : (V → V → Prop) → Prop)
    (marks forbidden : InvariantPredicate permutation)
    (within : ∀ vertex, forbidden.val vertex → marks.val vertex)
    (fixed : ∀ vertex, marks.val vertex → permutation.forward vertex = vertex)
    (invariance : ∀ edges, Q edges ↔
      Q (withoutLoops edges) ∧ ∀ vertex, forbidden.val vertex → ¬ edges vertex vertex)
    (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marks)) sizes positive) :
    (rootedGraphInvariantListing vertices Q permutation).elements.length =
      (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ Q edges) permutation).elements.length *
        2 ^ (indices.elements.length +
          (freeMarkedLoopListing vertices permutation marks forbidden).elements.length) := by
  rw [invariant_loop_property_factor vertices permutation Q forbidden invariance,
    allowed_marked_loop_profile_count vertices permutation marks forbidden within fixed indices sizes positive atlas]

end ReducibleFlow.Formal

