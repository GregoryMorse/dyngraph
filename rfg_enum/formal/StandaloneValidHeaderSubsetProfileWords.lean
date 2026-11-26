module
public import StandaloneValidHeaderRootPositionWords

@[expose] public section

/-! The complete actual subset/multiplicity loop on an arbitrary original
finite carrier, including the complementary tail. Physical equal-mass
vertices remain distinct until the already proved binomial regrouping. -/
namespace ReducibleFlow.Formal

universe u w

theorem terminal_selected_mass_word_relabel {V : Type u} {W : Type w}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : V → Nat) (second : W → Nat)
    (weights : ∀ vertex, first vertex = second (labels.forward vertex)) (selected : V → Prop) :
    sortedMassList ((subtypeListing source selected).elements.map (fun vertex => first vertex.val)) =
      sortedMassList ((subtypeListing target (transportRetainedPredicate labels selected)).elements.map
        (fun vertex => second vertex.val)) := by
  have perm := (label_iso_listing_permutation (subtypeListing source selected)
    (subtypeListing target (transportRetainedPredicate labels selected))
    (retainedVertexLabels labels selected)).map (fun vertex => second vertex.val)
  rw [List.map_map] at perm
  have same : (subtypeListing source selected).elements.map (fun vertex => first vertex.val) =
      (subtypeListing source selected).elements.map
        (fun vertex => second ((retainedVertexLabels labels selected).forward vertex).val) := by
    apply List.map_congr_left
    intro vertex _
    exact weights vertex.val
  rw [same]
  exact sorted_mass_permutation_equal perm

theorem terminal_whole_subset_profile_relabel {V : Type u} {W : Type w}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : V → Nat) (second : W → Nat)
    (weights : ∀ vertex, first vertex = second (labels.forward vertex))
    (observe : List Nat → List Nat → Int) :
    ((predicateListing source.elements source.complete).elements.map (fun selected =>
      observe (sortedMassList ((subtypeListing source selected).elements.map (fun vertex => first vertex.val)))
        (sortedMassList ((subtypeListing source (fun vertex => ¬ selected vertex)).elements.map
          (fun vertex => first vertex.val))))).sum =
    ((predicateListing target.elements target.complete).elements.map (fun selected =>
      observe (sortedMassList ((subtypeListing target selected).elements.map (fun vertex => second vertex.val)))
        (sortedMassList ((subtypeListing target (fun vertex => ¬ selected vertex)).elements.map
          (fun vertex => second vertex.val))))).sum := by
  apply weighted_sum_relabel_integer _ _ (retainedPredicateLabels labels)
  intro selected
  change observe _ _ = observe _ _
  rw [terminal_selected_mass_word_relabel source target labels first second weights selected,
    terminal_selected_mass_word_relabel source target labels first second weights (fun vertex => ¬ selected vertex)]
  rfl

theorem standalone_valid_header_subset_pairs_original_listing_sum {V : Type u}
    (vertices : FiniteListing V) (mass : V → Nat) (observe : List Nat → List Nat → Int) :
    ((standaloneValidHeaderSubsetPairs (sortedMassList (vertices.elements.map mass))).map (fun choice =>
      (choice.snd.snd : Int) * observe choice.fst choice.snd.fst)).sum =
    ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
      observe (sortedMassList ((subtypeListing vertices selected).elements.map (fun vertex => mass vertex.val)))
        (sortedMassList ((subtypeListing vertices (fun vertex => ¬ selected vertex)).elements.map
          (fun vertex => mass vertex.val))))).sum := by
  let ordered := sortedMassVertexListing vertices mass
  let word := ordered.elements.map mass
  let labels := listingMassLabels ordered mass
  have weights : ∀ vertex, mass vertex = word[(labels.forward vertex).val]'(labels.forward vertex).isLt := by
    intro vertex
    have back := listing_mass_backward_weight ordered mass (labels.forward vertex)
    rw [labels.left_inverse vertex] at back
    exact back.symm
  have indexed := terminal_whole_subset_profile_relabel ordered (finListing word.length) labels
    mass (fun i => word[i.val]'i.isLt) weights observe
  have reordered := terminal_whole_subset_profile_relabel vertices ordered
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ mass mass (fun _ => rfl) observe
  have source := standalone_valid_header_subset_pairs_whole_position_sum word observe
  have value : word = sortedMassList (vertices.elements.map mass) := sorted_vertex_masses vertices mass
  rw [← value]
  exact source.trans (indexed.symm.trans reordered.symm)

theorem standalone_valid_header_actual_remaining_subset_loop (weights : List Nat) (a b : Nat)
    (data : TerminalBlockEntryChoice (none : Option (Option (Fin weights.length))) (some none))
    (observe : List Nat → List Nat → Int) :
    ((standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract weights
      [twoMarkMass a b (fun i => weights[i.val]'i.isLt) data.snd.val.val])).map (fun choice =>
        (choice.snd.snd : Int) * observe choice.fst choice.snd.fst)).sum =
    ((predicateListing (terminalEntryRemainingListing (twoMarkVertices (finListing weights.length)) data).elements
      (terminalEntryRemainingListing (twoMarkVertices (finListing weights.length)) data).complete).elements.map
        (fun selected => observe
          (sortedMassList ((subtypeListing (terminalEntryRemainingListing (twoMarkVertices (finListing weights.length)) data)
            selected).elements.map (fun vertex => twoMarkMass a b (fun i => weights[i.val]'i.isLt) vertex.val.val.val)))
          (sortedMassList ((subtypeListing (terminalEntryRemainingListing (twoMarkVertices (finListing weights.length)) data)
            (fun vertex => ¬ selected vertex)).elements.map
              (fun vertex => twoMarkMass a b (fun i => weights[i.val]'i.isLt) vertex.val.val.val))))).sum := by
  rw [← terminal_original_remaining_mass_word weights a b data]
  exact standalone_valid_header_subset_pairs_original_listing_sum _ _ observe

end ReducibleFlow.Formal

