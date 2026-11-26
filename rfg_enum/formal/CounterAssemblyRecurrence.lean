module
public import AnchorListStates

@[expose] public section

namespace ReducibleFlow.Formal

open Classical

theorem list_mass_assembly_subset_recurrence (head : Nat) (tail : List Nat) (value : List Nat → Int) :
    listMassAssemblySum (head :: tail) value =
      ((predicateListing (finListing tail.length).elements (finListing tail.length).complete).elements.map
        (fun selected =>
          let retained := sortedMassList ((subtypeListing (finListing tail.length) selected).elements.map
            (fun i => tail[i.val.val]'i.val.isLt))
          let remainder := sortedMassList ((subtypeListing (finListing tail.length) (fun i => ¬ selected i)).elements.map
            (fun i => tail[i.val.val]'i.val.isLt))
          ((finListing (head + retained.sum + 1)).elements.map (fun t =>
            listBlockMassKernel (sortedMassList (head :: retained)) t.val *
              listMassAssemblySum remainder (fun state => value (sortedMassList (t.val :: state))))).sum)).sum := by
  let vertices := sumListing unitListing (finListing tail.length)
  let mass := sumAnchorMass head (fun i : Fin tail.length => tail[i.val]'i.isLt)
  have initial := mass_assembly_list_state vertices mass value
  change massAssemblySum vertices mass value =
    listMassAssemblySum (vertices.elements.map mass) value at initial
  rw [sum_anchor_mass_list, indexed_mass_values] at initial
  refine initial.symm.trans ((mass_assembly_anchor_recurrence vertices (Sum.inl ()) mass value).trans ?_)
  refine (weighted_sum_relabel_integer
    (predicateListing (finListing tail.length).elements (finListing tail.length).complete)
    (unrootedAnchorBlockListing vertices (Sum.inl ())) (sumAnchorBlockLabels (Fin tail.length)).symm
    _ _ ?_).symm
  intro selected
  change _ =
    ((finListing (((subtypeListing vertices (sumAnchorBlock selected).val).elements.map
      (fun v => mass v.val)).sum + 1)).elements.map (fun t =>
        blockMassKernel (subtypeListing vertices (sumAnchorBlock selected).val) (fun v => mass v.val) t.val *
          massAssemblySum (subtypeListing vertices (fun v => ¬ (sumAnchorBlock selected).val v))
            (fun v => mass v.val) (fun state => value (sortedMassList (t.val :: state))))).sum
  rw [sum_anchor_selected_total]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [sum_anchor_selected_kernel, sum_anchor_complement_assembly]

set_option maxHeartbeats 1600000 in
theorem list_mass_assembly_counter_recurrence (head : Nat) (tail : List Nat) (value : List Nat → Int) :
    listMassAssemblySum (head :: tail) value =
      ((compactMassSubsetPairs tail).map (fun choice =>
        (choice.snd.snd : Int) *
          ((List.finRange (head + choice.fst.sum + 1)).map (fun t =>
            compactMassBlockKernel (sortedMassList (head :: choice.fst)) t.val *
              listMassAssemblySum choice.snd.fst (fun state => value (sortedMassList (t.val :: state))))).sum)).sum := by
  rw [list_mass_assembly_subset_recurrence]
  refine Eq.trans ?_ (compact_mass_subset_pairs_sum tail (fun retained remainder =>
    ((List.finRange (head + retained.sum + 1)).map (fun t =>
      compactMassBlockKernel (sortedMassList (head :: retained)) t.val *
        listMassAssemblySum remainder (fun state => value (sortedMassList (t.val :: state))))).sum))
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [executable_mass_block_kernel_exact]

end ReducibleFlow.Formal

