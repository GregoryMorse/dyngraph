module
public import StandaloneValidHeaderSelectionFrames
public import StandaloneValidHeaderBlockLoops
public import ExecutableMassAssemblies

@[expose] public section

/-! The actual `_t2m_assemblies`: anchor before selected masses, complete
block `.items()` before recursive suffix `.items()`, multiplicity/value/
suffix product, sorted mass words and signed Counter accumulation. Fuel
implements the proved strict length descent; it is never a prefix claim. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderAssemblyEntries (head : Nat) (tail : List Nat)
    (child : List Nat → FiniteWeightedTable (List Nat)) : FiniteWeightedTable (List Nat) :=
  (standaloneValidHeaderSubsetPairs tail).flatMap (fun choice =>
    (standaloneValidHeaderBlockRow (sortedMassList (head :: choice.fst))).flatMap (fun block =>
      (child choice.snd.fst).map (fun suffix =>
        (sortedMassList (block.fst :: suffix.fst),
          (choice.snd.snd : Int) * block.snd * suffix.snd))))

def standaloneValidHeaderAssemblyStep (head : Nat) (tail : List Nat)
    (child : List Nat → FiniteWeightedTable (List Nat)) : FiniteWeightedTable (List Nat) :=
  standaloneValidHeaderCounterFinish (fun a b => compare a b != .gt)
    (standaloneValidHeaderAssemblyEntries head tail child)

theorem standalone_valid_header_assembly_step_observation (head : Nat) (tail : List Nat)
    (child : List Nat → FiniteWeightedTable (List Nat)) (observe : List Nat → Int) :
    weightedTableObservation (standaloneValidHeaderAssemblyStep head tail child) observe =
      ((standaloneValidHeaderSubsetPairs tail).map (fun choice =>
        (choice.snd.snd : Int) *
          ((List.finRange (head + choice.fst.sum + 1)).map (fun mass =>
            compactMassBlockKernel (sortedMassList (head :: choice.fst)) mass.val *
              weightedTableObservation (child choice.snd.fst)
                (fun word => observe (sortedMassList (mass.val :: word))))).sum)).sum := by
  rw [standaloneValidHeaderAssemblyStep, standalone_valid_header_counter_finish_observation]
  unfold standaloneValidHeaderAssemblyEntries weightedTableObservation
  rw [flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro choice _
  rw [flat_map_weight_sum_integer]
  have normalize :
      ((standaloneValidHeaderBlockRow (sortedMassList (head :: choice.fst))).map (fun block =>
        (((child choice.snd.fst).map (fun suffix =>
          (sortedMassList (block.fst :: suffix.fst),
            (choice.snd.snd : Int) * block.snd * suffix.snd))).map
              (fun entry => entry.snd * observe entry.fst)).sum)).sum =
      (choice.snd.snd : Int) * weightedTableObservation
        (standaloneValidHeaderBlockRow (sortedMassList (head :: choice.fst)))
        (fun mass => weightedTableObservation (child choice.snd.fst)
          (fun word => observe (sortedMassList (mass :: word)))) := by
    unfold weightedTableObservation
    rw [← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro block _
    rw [List.map_map, ← sum_map_mul_left_integer, ← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro suffix _
    simp only [Function.comp_apply]
    rw [Int.mul_assoc, Int.mul_assoc]
  rw [normalize, standalone_valid_header_block_entire_mass_loop,
    sorted_mass_list_total, List.sum_cons]
  rfl

def standaloneValidHeaderAssembliesFuel : Nat → List Nat → FiniteWeightedTable (List Nat)
  | 0, [] => [([], 1)]
  | 0, _ :: _ => []
  | _ + 1, [] => [([], 1)]
  | fuel + 1, head :: tail =>
    standaloneValidHeaderAssemblyStep head tail (standaloneValidHeaderAssembliesFuel fuel)

def standaloneValidHeaderAssemblies (weights : List Nat) : FiniteWeightedTable (List Nat) :=
  standaloneValidHeaderAssembliesFuel weights.length weights

theorem standalone_valid_header_assemblies_fuel_empty (fuel : Nat) :
    standaloneValidHeaderAssembliesFuel fuel [] = [([], 1)] := by
  cases fuel <;> rfl

theorem standalone_valid_header_assemblies_fuel_native (fuel : Nat) (weights : List Nat)
    (observe : List Nat → Int) :
    weightedTableObservation (standaloneValidHeaderAssembliesFuel fuel weights) observe =
      weightedTableObservation (compactMassAssembliesFuel fuel weights) observe := by
  induction fuel generalizing weights observe with
  | zero => cases weights <;> rfl
  | succ fuel ih =>
    cases weights with
    | nil => rfl
    | cons head tail =>
      change weightedTableObservation (standaloneValidHeaderAssemblyStep head tail
        (standaloneValidHeaderAssembliesFuel fuel)) observe = _
      rw [standalone_valid_header_assembly_step_observation,
        standalone_valid_header_subset_pairs_exact]
      change _ = ((compactMassAssembliesFuel (fuel + 1) (head :: tail)).map
        (fun term => term.snd * observe term.fst)).sum
      rw [raw_counter_assembly_evaluation]
      apply congrArg List.sum
      apply List.map_congr_left
      intro choice _
      apply congrArg (fun value : Int => (choice.snd.snd : Int) * value)
      apply congrArg List.sum
      apply List.map_congr_left
      intro mass _
      rw [ih]
      rfl

theorem standalone_valid_header_assemblies_fuel_count (fuel : Nat) (weights : List Nat)
    (enough : weights.length ≤ fuel) (observe : List Nat → Int) :
    weightedTableObservation (standaloneValidHeaderAssembliesFuel fuel weights) observe =
      listMassAssemblySum weights observe :=
  (standalone_valid_header_assemblies_fuel_native fuel weights observe).trans
    (compact_mass_assemblies_fuel_exact fuel weights enough observe)

theorem standalone_valid_header_assemblies_whole_count (weights : List Nat)
    (observe : List Nat → Int) :
    weightedTableObservation (standaloneValidHeaderAssemblies weights) observe =
      listMassAssemblySum weights observe :=
  standalone_valid_header_assemblies_fuel_count weights.length weights (Nat.le_refl _) observe

theorem standalone_valid_header_assemblies_unique (weights : List Nat) :
    ((standaloneValidHeaderAssemblies weights).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderAssemblies
  cases weights with
  | nil => change (([([], 1)] : FiniteWeightedTable (List Nat)).map Prod.fst).Nodup
           simp only [ List.map_cons, List.map_nil,
      List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self]
  | cons head tail =>
    simp only [List.length_cons, standaloneValidHeaderAssembliesFuel, standaloneValidHeaderAssemblyStep]
    exact standalone_valid_header_counter_finish_unique _ _

theorem standalone_valid_header_assemblies_nonzero (weights : List Nat)
    (entry : List Nat × Int) (member : entry ∈ standaloneValidHeaderAssemblies weights) :
    entry.snd ≠ 0 := by
  unfold standaloneValidHeaderAssemblies at member
  cases weights with
  | nil =>
    change entry ∈ ([([], 1)] : FiniteWeightedTable (List Nat)) at member
    have same := List.mem_singleton.mp member
    subst entry
    decide
  | cons head tail =>
    simp only [List.length_cons, standaloneValidHeaderAssembliesFuel, standaloneValidHeaderAssemblyStep] at member
    exact standalone_valid_header_counter_finish_nonzero _ _ entry member

theorem standalone_valid_header_assemblies_every_key (weights word : List Nat) :
    weightedTableLookup (standaloneValidHeaderAssemblies weights) word =
      listMassAssemblySum weights (fun state => if state = word then 1 else 0) := by
  rw [weightedTableLookup, standalone_valid_header_assemblies_whole_count]

theorem standalone_valid_header_assemblies_actual_getter (weights word : List Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderAssemblies weights) word =
      listMassAssemblySum weights (fun state => if state = word then 1 else 0) := by
  rw [standalone_cfg_dictionary_read_whole_lookup _
    (standalone_valid_header_assemblies_unique weights), standalone_valid_header_assemblies_every_key]

theorem standalone_valid_header_assemblies_empty :
    standaloneValidHeaderAssemblies [] = [([], 1)] := rfl

end ReducibleFlow.Formal

