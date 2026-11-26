module
public import GammaDeterminantModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem gamma_minor_bridge {n : Nat} (nodes : Fin (n+1) → GammaNode)
    (parents : List (Fin (n+1))) : gammaMinor nodes parents = electionT2EqNativeTreeMatrix nodes parents := by
  funext row column
  rw [election_t2_native_matrix_ENTIRE_complete_actual_loop_EVERY_entry_IS_native_parent_sum]
  unfold gammaMinor electionT2EqTreeParentContribution
  simp only [gamma_parent_weight_bridge]

theorem gamma_determinant_tree_identity (n : Nat) (nodes : Fin (n+1) → GammaNode)
    (parents : List (Fin (n+1))) (unique : parents.Nodup)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d) :
    gammaDeterminant (finListing n) (gammaMinor nodes parents) =
      (gammaTreeSum nodes (0 : Fin (n+1)) (fun v => v ∈ parents) : Int) := by
  let V := ElectionT2NativePayloadVertex nodes
  let I := fun v => Fin (nodes v).snd.length
  let vertices := electionT2NativePayloadVertexListing nodes
  let returns := electionT2NativePayloadReturn nodes payloads
  let cycles := fun v => finListing (nodes v).snd.length
  let sizes := electionT2NativePayloadSize nodes
  let positive := election_t2_native_payload_ENTIRE_EVERY_original_cycle_slot_positive nodes payloads
  let atlas := electionT2NativePayloadAtlas nodes payloads
  have words : (fun v => (cycles v).elements.map (sizes v)) = (fun v => (nodes v).snd) := by
    funext v
    simp only [cycles, sizes, electionT2NativePayloadSize, finListing, List.finRange,
      List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  have keys : (fun v => ((nodes v).fst, (cycles v).elements.map (sizes v))) = nodes := by
    funext v
    rw [congrFun words v]
  have determinant := election_t2_native_matrix_ENTIRE_STANDARD_determinant_IS_COMPLETE_native_period_PRUEFER_product
    V I vertices returns cycles sizes positive atlas (fun v => (nodes v).fst) periods parents unique
  rw [keys] at determinant
  have tree := election_t2_COMPONENT_ENTIRE_ALL_positive_payload_allowed_TREE_edge_sum_IS_complete_native_PRUEFER_product
    (finListing (n+1)) nodes periods payloads 0 (fun v => v ∈ parents)
  rw [← gamma_tree_sum_bridge] at tree
  rw [gamma_minor_bridge, gamma_determinant_bridge]
  apply determinant.trans
  rw [tree]
  exact congrArg (fun value : Nat => (value : Int))
    (congrArg List.prod (List.map_congr_left (fun period _ =>
      congrArg (fun payload => electionT2PeriodPrueferCount (finListing (n+1))
        (fun v => v ∈ parents) (electionT2NativeForestParentWeight (fun v => (nodes v).fst) payload) period) words)))

theorem gamma_determinant_forbidden (n : Nat) (nodes : Fin (n+1) → GammaNode)
    (parents : List (Fin (n+1))) (unique : parents.Nodup)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d)
    (violated : ∃ v, ¬ (nodes 0).fst ∣ (nodes v).fst) :
    gammaDeterminant (finListing n) (gammaMinor nodes parents) = 0 := by
  let V := ElectionT2NativePayloadVertex nodes
  let I := fun v => Fin (nodes v).snd.length
  let vertices := electionT2NativePayloadVertexListing nodes
  let returns := electionT2NativePayloadReturn nodes payloads
  let cycles := fun v => finListing (nodes v).snd.length
  let sizes := electionT2NativePayloadSize nodes
  let positive := election_t2_native_payload_ENTIRE_EVERY_original_cycle_slot_positive nodes payloads
  let atlas := electionT2NativePayloadAtlas nodes payloads
  have keys : (fun v => ((nodes v).fst, (cycles v).elements.map (sizes v))) = nodes := by
    funext v
    simp only [cycles, sizes, electionT2NativePayloadSize, finListing, List.finRange,
      List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  have result := election_t2_native_matrix_ENTIRE_failed_actual_ROOT_period_guard_DERIVES_STANDARD_determinant_ZERO
    V I vertices returns cycles sizes positive atlas (fun v => (nodes v).fst) periods parents unique violated
  rw [keys] at result
  rw [gamma_minor_bridge, gamma_determinant_bridge]
  exact result

theorem gamma_determinant_package : GammaDeterminantSpecification := by
  constructor
  · exact gamma_determinant_tree_identity
  · intro n nodes parents unique periods payloads
    rw [gamma_determinant_tree_identity n nodes parents unique periods payloads]
    exact Int.natCast_nonneg _
  · exact gamma_determinant_forbidden

#print axioms gamma_determinant_package
end ReducibleFlow.Statement
