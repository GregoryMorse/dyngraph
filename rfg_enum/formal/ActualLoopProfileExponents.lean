module
public import MarkedInvariantLoopProfiles
public import SourcePartitionSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {I : Type u}

theorem free_marked_blocked_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks : InvariantPredicate permutation) :
    (freeMarkedLoopListing vertices permutation marks marks).elements.length = 0 := by
  let listing := freeMarkedLoopListing vertices permutation marks marks
  exact (cardinality_from_listing ⟨listing⟩ listing).symm.trans
    (cardinality_empty ⟨listing⟩ (fun vertex => vertex.property.2 vertex.property.1))

theorem one_free_fixed_mark_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root : V) (fixed : permutation.forward root = root) :
    (freeMarkedLoopListing vertices permutation (fixedLoopForbidden permutation root fixed)
      (noInvariantLoopsForbidden permutation)).elements.length = 1 := by
  let labels : LabelIso (FreeMarkedLoopVertex permutation
      (fixedLoopForbidden permutation root fixed) (noInvariantLoopsForbidden permutation)) Unit := {
    forward := fun _ => ()
    backward := fun _ => ⟨root, rfl, fun empty => False.elim empty⟩
    left_inverse := fun vertex => Subtype.ext vertex.property.1.symm
    right_inverse := by intro vertex; cases vertex; rfl }
  exact (bijection_listing_length
    (freeMarkedLoopListing vertices permutation (fixedLoopForbidden permutation root fixed)
      (noInvariantLoopsForbidden permutation)) unitListing
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans rfl

theorem two_free_fixed_mark_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root exit : V)
    (rootFixed : permutation.forward root = root) (exitFixed : permutation.forward exit = exit)
    (different : exit ≠ root) :
    (freeMarkedLoopListing vertices permutation
      (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed)
      (noInvariantLoopsForbidden permutation)).elements.length = 2 := by
  classical
  let labels : LabelIso (FreeMarkedLoopVertex permutation
      (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed)
      (noInvariantLoopsForbidden permutation)) (Option Unit) := {
    forward := fun vertex => if vertex.val = root then none else some ()
    backward := fun vertex => match vertex with
      | none => ⟨root, Or.inl rfl, fun empty => False.elim empty⟩
      | some _ => ⟨exit, Or.inr rfl, fun empty => False.elim empty⟩
    left_inverse := by
      intro vertex
      apply Subtype.ext
      by_cases atRoot : vertex.val = root
      · simp only [if_pos atRoot]
        exact atRoot.symm
      · simp only [if_neg atRoot]
        exact (vertex.property.1.resolve_left atRoot).symm
    right_inverse := by
      intro vertex
      cases vertex with
      | none => simp
      | some vertex => cases vertex; simp [different] }
  exact (bijection_listing_length
    (freeMarkedLoopListing vertices permutation
      (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed)
      (noInvariantLoopsForbidden permutation)) (optionListing unitListing)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (option_listing_size unitListing)

theorem actual_source_loop_profile_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root : V) (fixed : permutation.forward root = root)
    (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation
        (fixedLoopForbidden permutation root fixed))) sizes positive) :
    (rootedGraphInvariantListing vertices (RootedSource root) permutation).elements.length =
      (rootedGraphInvariantListing vertices
        (fun edges => Loopless edges ∧ RootedSource root edges) permutation).elements.length *
        2 ^ indices.elements.length := by
  have factor := invariant_loop_property_profile_factor vertices permutation (RootedSource root)
    (fixedLoopForbidden permutation root fixed) (fixedLoopForbidden permutation root fixed)
    (fun _ selected => selected) (by
      intro vertex selected
      change vertex = root at selected
      subst vertex
      exact fixed)
    (source_loop_invariance vertices.elements vertices.complete root) indices sizes positive atlas
  rw [free_marked_blocked_count, Nat.add_zero] at factor
  exact factor

theorem actual_reducible_loop_profile_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root : V) (fixed : permutation.forward root = root)
    (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation
        (fixedLoopForbidden permutation root fixed))) sizes positive) :
    (rootedGraphInvariantListing vertices (RootedReducible root) permutation).elements.length =
      (rootedGraphInvariantListing vertices
        (fun edges => Loopless edges ∧ RootedReducible root edges) permutation).elements.length *
        2 ^ (indices.elements.length + 1) := by
  have invariance : ∀ edges, RootedReducible root edges ↔
      RootedReducible root (withoutLoops edges) ∧
        ∀ vertex, (noInvariantLoopsForbidden permutation).val vertex → ¬ edges vertex vertex := by
    intro edges
    constructor
    · intro graph
      exact ⟨(rooted_withoutLoops_iff vertices.elements vertices.complete root edges).mp graph,
        fun _ empty => False.elim empty⟩
    · intro graph
      exact (rooted_withoutLoops_iff vertices.elements vertices.complete root edges).mpr graph.1
  have factor := invariant_loop_property_profile_factor vertices permutation (RootedReducible root)
    (fixedLoopForbidden permutation root fixed) (noInvariantLoopsForbidden permutation)
    (fun _ empty => False.elim empty) (by
      intro vertex selected
      change vertex = root at selected
      subst vertex
      exact fixed)
    invariance indices sizes positive atlas
  rw [one_free_fixed_mark_count] at factor
  exact factor

theorem actual_strong_rooted_loop_profile_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root : V) (fixed : permutation.forward root = root)
    (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation
        (fixedLoopForbidden permutation root fixed))) sizes positive) :
    (rootedGraphInvariantListing vertices
      (fun edges => Strong edges ∧ RootedReducible root edges) permutation).elements.length =
      (rootedGraphInvariantListing vertices
        (fun edges => Loopless edges ∧ Strong edges ∧ RootedReducible root edges) permutation).elements.length *
        2 ^ (indices.elements.length + 1) := by
  have invariance : ∀ edges, (Strong edges ∧ RootedReducible root edges) ↔
      (Strong (withoutLoops edges) ∧ RootedReducible root (withoutLoops edges)) ∧
        ∀ vertex, (noInvariantLoopsForbidden permutation).val vertex → ¬ edges vertex vertex := by
    intro edges
    constructor
    · intro graph
      exact ⟨(invariant_loop_strong_rooted_property vertices root edges).mp graph,
        fun _ empty => False.elim empty⟩
    · intro graph
      exact (invariant_loop_strong_rooted_property vertices root edges).mpr graph.1
  have factor := invariant_loop_property_profile_factor vertices permutation
    (fun edges => Strong edges ∧ RootedReducible root edges)
    (fixedLoopForbidden permutation root fixed) (noInvariantLoopsForbidden permutation)
    (fun _ empty => False.elim empty) (by
      intro vertex selected
      change vertex = root at selected
      subst vertex
      exact fixed)
    invariance indices sizes positive atlas
  rw [one_free_fixed_mark_count] at factor
  exact factor

theorem actual_rooted_exit_loop_profile_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root exit : V)
    (rootFixed : permutation.forward root = root) (exitFixed : permutation.forward exit = exit)
    (different : exit ≠ root)
    (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation
        (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed))) sizes positive) :
    (rootedGraphInvariantListing vertices (RootedExit root exit) permutation).elements.length =
      (rootedGraphInvariantListing vertices
        (fun edges => Loopless edges ∧ RootedExit root exit edges) permutation).elements.length *
        2 ^ (indices.elements.length + 2) := by
  have invariance : ∀ edges, RootedExit root exit edges ↔
      RootedExit root exit (withoutLoops edges) ∧
        ∀ vertex, (noInvariantLoopsForbidden permutation).val vertex → ¬ edges vertex vertex := by
    intro edges
    constructor
    · intro graph
      exact ⟨(invariant_loop_rooted_exit_property vertices root exit edges).mp graph,
        fun _ empty => False.elim empty⟩
    · intro graph
      exact (invariant_loop_rooted_exit_property vertices root exit edges).mpr graph.1
  have factor := invariant_loop_property_profile_factor vertices permutation (RootedExit root exit)
    (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed) (noInvariantLoopsForbidden permutation)
    (fun _ empty => False.elim empty) (by
      intro vertex selected
      change vertex = root ∨ vertex = exit at selected
      rcases selected with selected | selected
      · subst vertex
        exact rootFixed
      · subst vertex
        exact exitFixed)
    invariance indices sizes positive atlas
  rw [two_free_fixed_mark_count vertices permutation root exit rootFixed exitFixed different] at factor
  exact factor

theorem actual_source_sink_loop_profile_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root exit : V)
    (rootFixed : permutation.forward root = root) (exitFixed : permutation.forward exit = exit)
    (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation
        (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed))) sizes positive) :
    (rootedGraphInvariantListing vertices (RootedSourceSink root exit) permutation).elements.length =
      (rootedGraphInvariantListing vertices
        (fun edges => Loopless edges ∧ RootedSourceSink root exit edges) permutation).elements.length *
        2 ^ indices.elements.length := by
  have factor := invariant_loop_property_profile_factor vertices permutation (RootedSourceSink root exit)
    (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed)
    (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed)
    (fun _ selected => selected) (by
      intro vertex selected
      change vertex = root ∨ vertex = exit at selected
      rcases selected with selected | selected
      · subst vertex
        exact rootFixed
      · subst vertex
        exact exitFixed)
    (source_sink_loop_invariance vertices.elements vertices.complete root exit) indices sizes positive atlas
  rw [free_marked_blocked_count, Nat.add_zero] at factor
  exact factor

end ReducibleFlow.Formal

