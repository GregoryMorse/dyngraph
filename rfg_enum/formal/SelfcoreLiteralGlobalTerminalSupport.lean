module
public import SelfcoreLiteralNativeWholeCodeInjectivity

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

public theorem leastNodeEquality (state : MarkedStrongState.{0}) (m : state.carrier)
    {S T : state.carrier → Prop} {s t : state.carrier}
    (first : OriginalLeastFatMarkNode state m S s) (second : OriginalLeastFatMarkNode state m T t) : S=T ∧ s=t := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have flow : FlowOn state.relation (fun _ => True) state.header :=
    fun a _ => by simpa only [inside_true_eq] using state.strong state.header a
  exact hierarchy_least_fat_mark_node_unique hierarchy flow m first.1 second.1
    first.2.1 second.2.1 first.2.2.1 second.2.2.1 first.2.2.2 second.2.2.2

section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state)
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
  (matrix : ExitLiftEdges
    (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
  (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
  (fat : ∃ a : state.carrier,a≠state.mark)

public theorem different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
  intro same; have values := congrArg Fin.val same; change 1=0 at values; omega

noncomputable def selfcoreLiteralGlobalOriginalState :=
  let final := selfcoreLiteralNativeChainProduce levels state code
  selfcoreCountedAOriginalMarkedState ⟨0,by omega⟩ ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
    primitive final.returned (different size) matrix final.mark

include flat fat in
theorem selfcore_literal_WHOLE_final_A_least_terminal_ALL_physical_support_exact
    (terminal : OriginalTowerReturnNode (selfcoreLiteralGlobalOriginalState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralGlobalOriginalState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val) :
    terminal.region=(fun v => ∃ a : state.carrier,v=Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a)) ∧
    terminal.entry.val=Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code state.point) := by
  let final := selfcoreLiteralNativeChainProduce levels state code
  have bodyLeast := selfcore_WHOLE_chain_literal_flat_fat_terminal_ORIGINAL_least_node levels state code flat fat
  have localFlat := selfcore_WHOLE_chain_decoded_body_internal_flat levels state code flat
  have nativeLeast := selfcore_counted_A_original_flat_fat_region_is_least_marked_node
    (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
    primitive final.returned (different size) matrix
    (fun a => ∃ old : state.carrier,selfcoreWholeChainOriginalDecode levels state code a=some old)
    (selfcoreWholeChainOriginalEmbedding levels state code state.point) final.mark
    bodyLeast.1 localFlat bodyLeast.2.1 bodyLeast.2.2.1
  have matched := leastNodeEquality (selfcoreLiteralGlobalOriginalState levels state code size primitive matrix)
    (Sum.inr final.mark) least nativeLeast
  refine ⟨matched.1.trans ?_,matched.2⟩
  funext v
  apply propext
  constructor
  · rintro ⟨a,⟨old,decoded⟩,seen⟩
    have original := (selfcore_WHOLE_chain_original_decode_exact_inverse levels state code a old).mp decoded
    exact ⟨old,seen.trans (congrArg Sum.inr original)⟩
  · rintro ⟨old,seen⟩
    exact ⟨selfcoreWholeChainOriginalEmbedding levels state code old,
      ⟨old,selfcore_WHOLE_chain_original_decode_embedding levels state code old⟩,seen⟩

include flat fat in
theorem selfcore_literal_WHOLE_final_A_independent_original_depth_ALL_prefix_support
    (terminal : OriginalTowerReturnNode (selfcoreLiteralGlobalOriginalState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralGlobalOriginalState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame (selfcoreLiteralGlobalOriginalState levels state code size primitive matrix) depth)
    (finalRegion : frame.region depth=terminal.region) :
    depth=levels.length+1 ∧
      ∀ i,i≤depth → i≤levels.length+1 →
        frame.region i=(selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region i ∧
        frame.header i=(selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).header i := by
  have terminalExact := selfcore_literal_WHOLE_final_A_least_terminal_ALL_physical_support_exact
    levels state code size primitive matrix flat fat terminal least
  exact selfcore_literal_final_A_canonical_ancestor_length_and_ALL_prefix_recovery levels state code size primitive matrix
    depth frame (finalRegion.trans terminalExact.1)

include flat fat in
theorem selfcore_literal_WHOLE_final_A_independent_terminal_entry_mark_branch_exact
    (terminal : OriginalTowerReturnNode (selfcoreLiteralGlobalOriginalState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralGlobalOriginalState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val) :
    (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark=
      terminal.entry.val) ↔ state.mark=state.point := by
  have support := selfcore_literal_WHOLE_final_A_least_terminal_ALL_physical_support_exact
    levels state code size primitive matrix flat fat terminal least
  have marks := (selfcore_WHOLE_chain_original_mark_forward_and_inverse levels state code).1
  rw [support.2]
  constructor
  · intro seen
    have original := marks.trans (Sum.inr.inj seen)
    exact iso_injective (selfcoreWholeChainOriginalBodyGraphIso levels state code) (Subtype.ext original)
  · intro atEntry
    exact congrArg Sum.inr (marks.symm.trans (congrArg (selfcoreWholeChainOriginalEmbedding levels state code) atEntry))

end
end ReducibleFlow.Formal

