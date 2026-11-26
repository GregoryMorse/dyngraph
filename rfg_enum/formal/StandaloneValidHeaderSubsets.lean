module
public import CounterRemainders
import all Init.Data.List.Sort.Basic

@[expose] public section

/-! The actual `_t2_subs` Cartesian loop: ascending sorted Counter rows,
outer multiplicity before the remaining product, repeated masses and
the complete product of binomial factors, including zero choices. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_range_map {A : Type} (bound : Nat) (term : Nat → A) :
    (List.range bound).map term = (List.finRange bound).map (fun i => term i.val) := by
  induction bound with
  | zero => rfl
  | succ bound ih =>
    rw [List.range_succ, List.finRange_succ_last]
    simp only [List.map_append, List.map_map, Function.comp_def, Fin.val_castSucc,
      Fin.val_last, List.map_cons, List.map_nil, ih]

def standaloneValidHeaderSubsRows : List (Nat × Nat) → List (List Nat × Nat)
  | [] => [([], 1)]
  | (mass, available) :: rows =>
    (List.range (available + 1)).flatMap (fun selected =>
      (standaloneValidHeaderSubsRows rows).map (fun rest =>
        (List.replicate selected mass ++ rest.fst,
          Binomial available selected * rest.snd)))

def standaloneValidHeaderSubs (weights : List Nat) : List (List Nat × Nat) :=
  standaloneValidHeaderSubsRows (massCounterRows weights)

theorem standalone_valid_header_subs_rows_exact (rows : List (Nat × Nat)) :
    standaloneValidHeaderSubsRows rows = histogramChoiceRows rows := by
  induction rows with
  | nil => rfl
  | cons head rows ih =>
    rcases head with ⟨mass, available⟩
    simp only [standaloneValidHeaderSubsRows, histogramChoiceRows, ih]
    rw [List.flatMap_def, List.flatMap_def, standalone_valid_header_range_map]

theorem standalone_valid_header_subs_exact (weights : List Nat) :
    standaloneValidHeaderSubs weights = compactMassSubsetChoices weights :=
  standalone_valid_header_subs_rows_exact _

theorem standalone_valid_header_subs_empty : standaloneValidHeaderSubs [] = [([], 1)] := by
  simp only [standaloneValidHeaderSubs, massCounterRows, sortedMassValues, uniqueMassValues,
    sortedMassList, List.mergeSort, List.map_nil, standaloneValidHeaderSubsRows]

theorem standalone_valid_header_subs_rows_support (rows : List (Nat × Nat))
    (choice : List Nat × Nat) (member : choice ∈ standaloneValidHeaderSubsRows rows)
    (mass : Nat) (present : mass ∈ choice.fst) : mass ∈ rows.map Prod.fst := by
  induction rows generalizing choice with
  | nil =>
    have same := List.mem_singleton.mp member
    subst choice
    cases present
  | cons head rows ih =>
    obtain ⟨selected, _, emitted⟩ := List.mem_flatMap.mp member
    obtain ⟨rest, retained, same⟩ := List.mem_map.mp emitted
    subst choice
    rcases List.mem_append.mp present with first | later
    · exact List.mem_cons.mpr (Or.inl (List.mem_replicate.mp first).2)
    · exact List.mem_cons.mpr (Or.inr (ih rest retained later))

theorem standalone_valid_header_subs_rows_ordered (rows : List (Nat × Nat))
    (ordered : (rows.map Prod.fst).Pairwise (· ≤ ·)) (choice : List Nat × Nat)
    (member : choice ∈ standaloneValidHeaderSubsRows rows) : choice.fst.Pairwise (· ≤ ·) := by
  induction rows generalizing choice with
  | nil =>
    have same := List.mem_singleton.mp member
    subst choice
    exact List.Pairwise.nil
  | cons head rows ih =>
    obtain ⟨selected, _, emitted⟩ := List.mem_flatMap.mp member
    obtain ⟨rest, retained, same⟩ := List.mem_map.mp emitted
    subst choice
    have bounds := List.pairwise_cons.mp ordered
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _)), ih bounds.2 rest retained, ?_⟩
    intro first inside second later
    have same := (List.mem_replicate.mp inside).2
    subst first
    exact bounds.1 second (standalone_valid_header_subs_rows_support rows rest retained second later)

theorem standalone_valid_header_subs_emitted_sorted (weights : List Nat)
    (choice : List Nat × Nat) (member : choice ∈ standaloneValidHeaderSubs weights) :
    sortedMassList choice.fst = choice.fst := by
  have ordered : ((massCounterRows weights).map Prod.fst).Pairwise (· ≤ ·) := by
    have same : (massCounterRows weights).map Prod.fst = sortedMassValues weights := by
      unfold massCounterRows
      rw [List.map_map]
      change (sortedMassValues weights).map id = sortedMassValues weights
      exact List.map_id _
    rw [same]
    exact sorted_mass_list_ordered (uniqueMassValues weights)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b)
    (sorted_mass_list_ordered choice.fst)
    (standalone_valid_header_subs_rows_ordered _ ordered choice member)
    (sorted_mass_list_permutation choice.fst)

def standaloneValidHeaderSubtract (weights selected : List Nat) : List Nat :=
  (sortedMassValues weights).flatMap (fun mass =>
    List.replicate (weights.count mass - selected.count mass) mass)

theorem standalone_valid_header_expand_sorted (labels : List Nat) (counts : Nat → Nat)
    (ordered : labels.Pairwise (· ≤ ·)) :
    (labels.flatMap (fun mass => List.replicate (counts mass) mass)).Pairwise (· ≤ ·) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro mass _
    exact List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _))
  · apply List.Pairwise.imp _ ordered
    intro first second bounded a present b inside
    have left := (List.mem_replicate.mp present).2
    have right := (List.mem_replicate.mp inside).2
    subst a
    subst b
    exact bounded

theorem standalone_valid_header_subtract_exact (weights selected : List Nat) :
    standaloneValidHeaderSubtract weights selected = compactMassRemainder weights selected := by
  unfold standaloneValidHeaderSubtract compactMassRemainder expandMassHistogram
  exact (List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b)
    (sorted_mass_list_ordered _)
    (standalone_valid_header_expand_sorted (sortedMassValues weights) _
      (sorted_mass_list_ordered (uniqueMassValues weights)))
    (sorted_mass_list_permutation _)).symm

def standaloneValidHeaderSubsetPairs (weights : List Nat) : List (List Nat × List Nat × Nat) :=
  (standaloneValidHeaderSubs weights).map (fun choice =>
    (choice.fst, standaloneValidHeaderSubtract weights choice.fst, choice.snd))

theorem standalone_valid_header_subset_pairs_exact (weights : List Nat) :
    standaloneValidHeaderSubsetPairs weights = compactMassSubsetPairs weights := by
  unfold standaloneValidHeaderSubsetPairs compactMassSubsetPairs
  rw [← standalone_valid_header_subs_exact]
  apply List.map_congr_left
  intro choice member
  rw [standalone_valid_header_subs_emitted_sorted weights choice member,
    standalone_valid_header_subtract_exact]

theorem standalone_valid_header_subset_pairs_whole_position_sum (weights : List Nat)
    (observe : List Nat → List Nat → Int) :
    ((standaloneValidHeaderSubsetPairs weights).map (fun choice =>
      (choice.snd.snd : Int) * observe choice.fst choice.snd.fst)).sum =
      ((predicateListing (finListing weights.length).elements
        (finListing weights.length).complete).elements.map (fun selected =>
          observe (sortedMassList ((subtypeListing (finListing weights.length) selected).elements.map
            (fun i => weights[i.val.val]'i.val.isLt)))
            (sortedMassList ((subtypeListing (finListing weights.length) (fun i => ¬ selected i)).elements.map
              (fun i => weights[i.val.val]'i.val.isLt))))).sum := by
  rw [standalone_valid_header_subset_pairs_exact]
  exact (compact_mass_subset_pairs_sum weights observe).symm

theorem standalone_valid_header_subs_whole_position_sum (weights : List Nat)
    (observe : List Nat → Int) :
    ((standaloneValidHeaderSubs weights).map (fun choice =>
      (choice.snd : Int) * observe (sortedMassList choice.fst))).sum =
      ((predicateListing (finListing weights.length).elements
        (finListing weights.length).complete).elements.map (fun selected =>
          observe (sortedMassList ((subtypeListing (finListing weights.length) selected).elements.map
            (fun i => weights[i.val.val]'i.val.isLt))))).sum := by
  rw [standalone_valid_header_subs_exact]
  exact (compact_mass_subset_choices_sum weights observe).symm

end ReducibleFlow.Formal

