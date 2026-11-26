module
public import StandaloneValidHeaderAssemblies
public import ExecutableTwoProtectedAssemblies

@[expose] public section

/-! Actual `_t2m_two_assemblies` visits the left selection, the right
selection in its exact complement, both protected block rows, and the
remaining ordinary assembly. Neither protected endpoint is interchangeable
with an ordinary vertex. The source's min/max key is retained literally. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderTwoAssemblyEntries (a b : Nat) (ordinary : List Nat) :
    FiniteWeightedTable (Nat × Nat × List Nat) :=
  (standaloneValidHeaderSubsetPairs ordinary).flatMap (fun left =>
    (standaloneValidHeaderSubsetPairs left.snd.fst).flatMap (fun right =>
      (standaloneValidHeaderRootBlockRow a left.fst).flatMap (fun first =>
        (standaloneValidHeaderRootBlockRow b right.fst).flatMap (fun second =>
          (standaloneValidHeaderAssemblies right.snd.fst).map (fun suffix =>
            ((min first.fst second.fst, max first.fst second.fst, suffix.fst),
              (left.snd.snd : Int) * (right.snd.snd : Int) * first.snd * second.snd * suffix.snd))))))

def standaloneValidHeaderTwoAssemblies (a b : Nat) (ordinary : List Nat) :
    FiniteWeightedTable (Nat × Nat × List Nat) :=
  standaloneValidHeaderCounterFinish (fun x y => if x.fst = y.fst then
    if x.snd.fst = y.snd.fst then compare x.snd.snd y.snd.snd != .gt
    else decide (x.snd.fst ≤ y.snd.fst) else decide (x.fst ≤ y.fst))
    (standaloneValidHeaderTwoAssemblyEntries a b ordinary)

theorem standalone_valid_header_two_assemblies_nested_observation (a b : Nat) (ordinary : List Nat)
    (observe : Nat × Nat × List Nat → Int) :
    weightedTableObservation (standaloneValidHeaderTwoAssemblies a b ordinary) observe =
      ((standaloneValidHeaderSubsetPairs ordinary).map (fun left =>
        (left.snd.snd : Int) *
          ((standaloneValidHeaderSubsetPairs left.snd.fst).map (fun right =>
            (right.snd.snd : Int) *
              weightedTableObservation (standaloneValidHeaderRootBlockRow a left.fst)
                (fun first => weightedTableObservation (standaloneValidHeaderRootBlockRow b right.fst)
                  (fun second => weightedTableObservation
                    (standaloneValidHeaderAssemblies right.snd.fst)
                    (fun suffix => observe (min first second, max first second, suffix)))))).sum)).sum := by
  rw [standaloneValidHeaderTwoAssemblies, standalone_valid_header_counter_finish_observation]
  unfold standaloneValidHeaderTwoAssemblyEntries weightedTableObservation
  simp only [flat_map_weight_sum_integer, List.map_map, Function.comp_def, Int.mul_assoc]
  simp only [sum_map_mul_left_integer]

theorem standalone_valid_header_two_assemblies_whole_count (a b : Nat) (ordinary : List Nat)
    (observe : Nat × Nat × List Nat → Int) :
    weightedTableObservation (standaloneValidHeaderTwoAssemblies a b ordinary) observe =
      listTwoProtectedMassAssemblySum a b ordinary
        (fun first second suffix => observe (min first second, max first second, suffix)) := by
  rw [standalone_valid_header_two_assemblies_nested_observation]
  have native := executable_two_protected_mass_assemblies_exact a b ordinary
    (fun first second suffix => observe (min first second, max first second, suffix))
  rw [raw_two_protected_assembly_evaluation a b ordinary
    (fun first second suffix => observe (min first second, max first second, suffix))] at native
  refine Eq.trans ?_ native
  rw [← standalone_valid_header_subset_pairs_exact]
  apply congrArg List.sum
  apply List.map_congr_left
  intro left _
  apply congrArg (fun value : Int => (left.snd.snd : Int) * value)
  have transition : ∀ right : List Nat × List Nat × Nat,
      (right.snd.snd : Int) *
        weightedTableObservation (standaloneValidHeaderRootBlockRow a left.fst)
          (fun first => weightedTableObservation (standaloneValidHeaderRootBlockRow b right.fst)
            (fun second => weightedTableObservation (standaloneValidHeaderAssemblies right.snd.fst)
              (fun suffix => observe (min first second, max first second, suffix)))) =
      ((List.finRange (a + left.fst.sum + 1)).map (fun first =>
        compactProtectedMassBlockKernel a left.fst first.val *
          ((right.snd.snd : Int) *
            ((List.finRange (b + right.fst.sum + 1)).map (fun second =>
              compactProtectedMassBlockKernel b right.fst second.val *
                weightedTableObservation (compactMassAssemblies right.snd.fst)
                  (fun suffix => observe (min first.val second.val, max first.val second.val, suffix)))).sum))).sum := by
    intro right
    rw [standalone_valid_header_root_block_entire_mass_loop, ← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro first _
    rw [standalone_valid_header_root_block_entire_mass_loop]
    have suffix : ∀ second : Fin (b + right.fst.sum + 1),
        weightedTableObservation (standaloneValidHeaderAssemblies right.snd.fst)
          (fun word => observe (min first.val second.val, max first.val second.val, word)) =
        weightedTableObservation (compactMassAssemblies right.snd.fst)
          (fun word => observe (min first.val second.val, max first.val second.val, word)) := by
      intro second
      exact standalone_valid_header_assemblies_fuel_native right.snd.fst.length right.snd.fst _
    simp only [suffix]
    rw [Int.mul_left_comm]
  have normalized := congrArg List.sum (List.map_congr_left
    (l := standaloneValidHeaderSubsetPairs left.snd.fst) (fun right _ => transition right))
  refine normalized.trans ?_
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro first _
  rw [sum_map_mul_left_integer, raw_single_protected_assembly_evaluation b left.snd.fst
    (fun second suffix => observe (min first.val second, max first.val second, suffix)),
    ← standalone_valid_header_subset_pairs_exact]
  rfl

theorem standalone_valid_header_two_assemblies_unique (a b : Nat) (ordinary : List Nat) :
    ((standaloneValidHeaderTwoAssemblies a b ordinary).map Prod.fst).Nodup :=
  standalone_valid_header_counter_finish_unique _ _

theorem standalone_valid_header_two_assemblies_nonzero (a b : Nat) (ordinary : List Nat)
    (entry : (Nat × Nat × List Nat) × Int)
    (member : entry ∈ standaloneValidHeaderTwoAssemblies a b ordinary) : entry.snd ≠ 0 :=
  standalone_valid_header_counter_finish_nonzero _ _ entry member

theorem standalone_valid_header_two_assemblies_every_key (a b : Nat) (ordinary : List Nat)
    (key : Nat × Nat × List Nat) :
    weightedTableLookup (standaloneValidHeaderTwoAssemblies a b ordinary) key =
      listTwoProtectedMassAssemblySum a b ordinary (fun first second suffix =>
        if (min first second, max first second, suffix) = key then 1 else 0) := by
  rw [weightedTableLookup, standalone_valid_header_two_assemblies_whole_count]

theorem standalone_valid_header_two_assemblies_actual_getter (a b : Nat) (ordinary : List Nat)
    (key : Nat × Nat × List Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderTwoAssemblies a b ordinary) key =
      listTwoProtectedMassAssemblySum a b ordinary (fun first second suffix =>
        if (min first second, max first second, suffix) = key then 1 else 0) := by
  rw [standalone_cfg_dictionary_read_whole_lookup _
    (standalone_valid_header_two_assemblies_unique a b ordinary),
    standalone_valid_header_two_assemblies_every_key]

end ReducibleFlow.Formal

