module
public import TerminalMassClassTableObservations
import all Init.Data.List.Sort.Basic

@[expose] public section

/-! Actual Counter root classes versus ORIGINAL input positions. Removing
one mass removes exactly one chosen physical position after sorting;
the complete class-multiplicity loop equals the entire position loop. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_remove_position_word (weights : List Nat)
    (entry : Fin weights.length) :
    standaloneValidHeaderSubtract weights [weights[entry.val]'entry.isLt] =
      sortedMassList ((subtypeListing (finListing weights.length) (fun position => position ≠ entry)).elements.map
        (fun position => weights[position.val.val]'position.val.isLt)) := by
  let one : FiniteListing {position : Fin weights.length // position = entry} :=
    ⟨[⟨entry, rfl⟩], by simp, fun position => List.mem_singleton.mpr (Subtype.ext position.property)⟩
  have singleton := (label_iso_listing_permutation
    (subtypeListing (finListing weights.length) (fun position => position = entry)) one
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩).map
      (fun position => weights[position.val.val]'position.val.isLt)
  rw [List.map_map] at singleton
  have selected : sortedMassList
      ((subtypeListing (finListing weights.length) (fun position => position = entry)).elements.map
        (fun position => weights[position.val.val]'position.val.isLt)) =
      [weights[entry.val]'entry.isLt] := (sorted_mass_permutation_equal singleton).trans (by
        simp only [one, List.map_cons, List.map_nil, sortedMassList, List.mergeSort])
  have remainder := compact_counter_remainder_actual weights (fun position => position = entry)
  rw [selected] at remainder
  rw [standalone_valid_header_subtract_exact]
  exact remainder.symm

theorem standalone_valid_header_whole_root_position_loop (weights : List Nat)
    (observe : Nat → List Nat → Int) :
    ((standaloneValidHeaderMassCounter weights).map (fun root => root.snd *
      observe root.fst (standaloneValidHeaderSubtract weights [root.fst]))).sum =
      ((finListing weights.length).elements.map (fun entry =>
        observe (weights[entry.val]'entry.isLt)
          (sortedMassList ((subtypeListing (finListing weights.length)
            (fun position => position ≠ entry)).elements.map
              (fun position => weights[position.val.val]'position.val.isLt))))).sum := by
  change weightedTableObservation (standaloneValidHeaderMassCounter weights)
    (fun root => observe root (standaloneValidHeaderSubtract weights [root])) = _
  rw [standalone_valid_header_mass_counter_observation]
  have moved := congrArg (fun word : List Nat =>
    (word.map (fun root => observe root (standaloneValidHeaderSubtract weights [root]))).sum)
    (indexed_mass_values weights)
  rw [List.map_map] at moved
  refine moved.symm.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  simp only [Function.comp_def]
  rw [standalone_valid_header_remove_position_word weights entry]

def terminalOrdinaryPositionLabels (I : Type) :
    LabelIso (OrdinaryTwoMark (none : Option (Option I)) (some none)) I where
  forward position := match position with
    | ⟨none, notFirst, _⟩ => False.elim (notFirst rfl)
    | ⟨some none, _, notSecond⟩ => False.elim (notSecond rfl)
    | ⟨some (some position), _, _⟩ => position
  backward position := ⟨some (some position), by simp, by simp⟩
  left_inverse position := by
    rcases position with ⟨position, notFirst, notSecond⟩
    cases position with
    | none => exact False.elim (notFirst rfl)
    | some position => cases position with
      | none => exact False.elim (notSecond rfl)
      | some position => rfl
  right_inverse _ := rfl

def terminalRemainderPositionLabels {I : Type}
    (entry : OrdinaryTwoMark (none : Option (Option I)) (some none)) :
    LabelIso (TerminalEntryRemainder entry)
      {position : I // position ≠ (terminalOrdinaryPositionLabels I).forward entry} :=
  restrictedLabelIso (terminalOrdinaryPositionLabels I) (fun position => position ≠ entry)
    (fun position => position ≠ (terminalOrdinaryPositionLabels I).forward entry) (fun position => by
      constructor
      · intro different same
        exact different (label_iso_injective (terminalOrdinaryPositionLabels I) same)
      · intro different same
        exact different (congrArg (terminalOrdinaryPositionLabels I).forward same))

theorem terminal_ordinary_position_mass {I : Type} (position : OrdinaryTwoMark (none : Option (Option I)) (some none))
    (a b : Nat) (mass : I → Nat) :
    twoMarkMass a b mass position.val = mass ((terminalOrdinaryPositionLabels I).forward position) := by
  rcases position with ⟨position, notFirst, notSecond⟩
  cases position with
  | none => exact False.elim (notFirst rfl)
  | some position => cases position with
    | none => exact False.elim (notSecond rfl)
    | some position => rfl

theorem terminal_original_remaining_mass_word (weights : List Nat) (a b : Nat)
    (data : TerminalBlockEntryChoice (none : Option (Option (Fin weights.length))) (some none)) :
    sortedMassList ((terminalEntryRemainingListing (twoMarkVertices (finListing weights.length)) data).elements.map
      (fun position => twoMarkMass a b (fun i => weights[i.val]'i.isLt) position.val.val)) =
      standaloneValidHeaderSubtract weights
        [twoMarkMass a b (fun i => weights[i.val]'i.isLt) data.snd.val.val] := by
  let entry := terminalEntryOfBlock data
  let original := terminalEntryRemainingListing (twoMarkVertices (finListing weights.length)) data
  let position := (terminalOrdinaryPositionLabels (Fin weights.length)).forward entry
  let remaining := subtypeListing (finListing weights.length) (fun i => i ≠ position)
  let labels := terminalRemainderPositionLabels entry
  have perm := (label_iso_listing_permutation original remaining labels).map
    (fun i => weights[i.val.val]'i.val.isLt)
  rw [List.map_map] at perm
  have same : original.elements.map (fun next =>
      twoMarkMass a b (fun i => weights[i.val]'i.isLt) next.val.val) =
      original.elements.map (fun next => weights[(labels.forward next).val.val]'(labels.forward next).val.isLt) := by
    apply List.map_congr_left
    intro next _
    exact terminal_ordinary_position_mass next.val a b _
  have converted : sortedMassList (original.elements.map (fun next =>
      twoMarkMass a b (fun i => weights[i.val]'i.isLt) next.val.val)) =
      sortedMassList (remaining.elements.map (fun i => weights[i.val.val]'i.val.isLt)) := by
    rw [same]
    exact sorted_mass_permutation_equal perm
  have removed := standalone_valid_header_remove_position_word weights position
  have entryMass := terminal_ordinary_position_mass entry a b (fun i => weights[i.val]'i.isLt)
  change twoMarkMass a b (fun i => weights[i.val]'i.isLt) data.snd.val.val = weights[position.val]'position.isLt at entryMass
  rw [entryMass]
  exact converted.trans removed.symm

end ReducibleFlow.Formal

