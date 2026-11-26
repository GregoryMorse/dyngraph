module
public import LayerConePickerAssignments

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {K : Type u} {J : Type w}

theorem weighted_table_double_observation_expansion (first : FiniteWeightedTable K)
    (second : FiniteWeightedTable J) (observe : K → J → Int) :
    weightedTableObservation first (fun key =>
      weightedTableObservation second (fun other => observe key other)) =
      (first.map (fun entry => (second.map (fun other =>
        entry.snd * (other.snd * observe entry.fst other.fst))).sum)).sum := by
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  exact (sum_map_mul_left_integer second entry.snd
    (fun other => other.snd * observe entry.fst other.fst)).symm

/-- Exchanges finite signed products under an arbitrary joint observation. -/
theorem weighted_table_observation_exchange (first : FiniteWeightedTable K)
    (second : FiniteWeightedTable J) (observe : K → J → Int) :
    weightedTableObservation first (fun key =>
      weightedTableObservation second (fun other => observe key other)) =
    weightedTableObservation second (fun other =>
      weightedTableObservation first (fun key => observe key other)) := by
  rw [weighted_table_double_observation_expansion, weighted_table_double_observation_expansion]
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro other _
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  exact Int.mul_left_comm _ _ _

theorem layer_cone_picker_fold_swap (first second : LayerConePickerKind)
    (rest : List LayerConePickerKind) (observe : LayerConePickerKey → Int) :
    weightedTableObservation (layerConePickerFold (first :: second :: rest)) observe =
      weightedTableObservation (layerConePickerFold (second :: first :: rest)) observe := by
  simp only [layerConePickerFold, layer_cone_picker_convolution_observation]
  apply congrArg (weightedTableObservation (layerConePickerFold rest))
  funext key
  rw [weighted_table_observation_exchange]
  apply congrArg (weightedTableObservation (layerConePickerCells first))
  funext firstKey
  apply congrArg (weightedTableObservation (layerConePickerCells second))
  funext secondKey
  apply congrArg observe
  simp only [layerConePickerKeyAdd, Nat.add_left_comm, Nat.add_comm]

theorem layer_cone_picker_fold_permutation {first second : List LayerConePickerKind}
    (permutation : first.Perm second) (observe : LayerConePickerKey → Int) :
    weightedTableObservation (layerConePickerFold first) observe =
      weightedTableObservation (layerConePickerFold second) observe := by
  induction permutation generalizing observe with
  | nil => rfl
  | cons kind permutation ih =>
    simp only [layerConePickerFold, layer_cone_picker_convolution_observation]
    exact ih _
  | swap first second rest =>
    exact layer_cone_picker_fold_swap _ _ _ _
  | trans first second ihFirst ihSecond =>
    exact (ihFirst observe).trans (ihSecond observe)

def layerConePickerKindCount (kind : LayerConePickerKind) (kinds : List LayerConePickerKind) : Nat :=
  kinds.countP (fun other => decide (other = kind))

theorem layer_cone_picker_filter_replicate (kind : LayerConePickerKind) (kinds : List LayerConePickerKind) :
    kinds.filter (fun other => decide (other = kind)) =
      List.replicate (layerConePickerKindCount kind kinds) kind := by
  rw [layerConePickerKindCount, List.countP_eq_length_filter]
  apply List.eq_replicate_of_mem
  intro other member
  exact of_decide_eq_true (List.mem_filter.mp member).2

theorem layer_cone_picker_grouped_permutation (kinds : List LayerConePickerKind) :
    (List.replicate (layerConePickerKindCount .plain kinds) LayerConePickerKind.plain ++
      List.replicate (layerConePickerKindCount .single kinds) LayerConePickerKind.single ++
      List.replicate (layerConePickerKindCount .late kinds) LayerConePickerKind.late).Perm kinds := by
  let plain := fun kind : LayerConePickerKind => decide (kind = LayerConePickerKind.plain)
  let single := fun kind : LayerConePickerKind => decide (kind = LayerConePickerKind.single)
  let late := fun kind : LayerConePickerKind => decide (kind = LayerConePickerKind.late)
  have middle : (kinds.filter (fun kind => !plain kind)).filter single = kinds.filter single := by
    rw [List.filter_filter]
    congr 1
    funext kind
    cases kind <;> rfl
  have tail : (kinds.filter (fun kind => !plain kind)).filter (fun kind => !single kind) =
      kinds.filter late := by
    rw [List.filter_filter]
    congr 1
    funext kind
    cases kind <;> rfl
  have split := List.filter_append_perm single (kinds.filter (fun kind => !plain kind))
  rw [middle, tail] at split
  have result := (List.Perm.append_left (kinds.filter plain) split).trans
    (List.filter_append_perm plain kinds)
  change ((kinds.filter plain) ++ (kinds.filter single ++ kinds.filter late)).Perm kinds at result
  simpa only [plain, single, late, layer_cone_picker_filter_replicate, List.append_assoc] using result

theorem layer_cone_picker_group_counts_exact (kinds : List LayerConePickerKind)
    (observe : LayerConePickerKey → Int) :
    weightedTableObservation (layerConePickerFold kinds) observe =
      weightedTableObservation (layerConePickerGroups
        (layerConePickerKindCount .plain kinds)
        (layerConePickerKindCount .single kinds)
        (layerConePickerKindCount .late kinds)) observe := by
  exact layer_cone_picker_fold_permutation (layer_cone_picker_grouped_permutation kinds).symm observe

theorem layer_cone_picker_enabled_group_counts {V : Type q} {C : Type u} {F : Type w}
    (vertices : FiniteListing V) (profiles : V → LayerIncomingProfile C F)
    (noninitial : ∀ v, (profiles v).first = false) (observe : LayerConePickerKey → Int) :
    ((layerEnabledRegimeAssignmentListing vertices profiles).elements.map (fun regimes =>
      layerRegimeAssignmentSign vertices regimes.val *
        observe (layerConePickerAssignmentKey vertices.elements regimes.val))).sum =
      weightedTableObservation (layerConePickerGroups
        (layerConePickerKindCount .plain (vertices.elements.map (fun v => layerConePickerKind (profiles v))))
        (layerConePickerKindCount .single (vertices.elements.map (fun v => layerConePickerKind (profiles v))))
        (layerConePickerKindCount .late (vertices.elements.map (fun v => layerConePickerKind (profiles v))))) observe :=
  (layer_cone_picker_enabled_product vertices profiles noninitial observe).trans
    (layer_cone_picker_group_counts_exact _ observe)

end ReducibleFlow.Formal

