module
public import CanonicalBodyAncestorOwnerRecovery

@[expose] public section

/-! Exact original canonical owners for EVERY actual M/A insertion, on the
literal physical sum carrier and remaining return-deleted body subtype. -/
namespace ReducibleFlow.Formal
open Classical

def selfcorePhysicalBodyOwnerOnSum {Q C : Type} (child : Q) (depth : Nat)
    (owner : C → Fin (depth+1)) : SelfcoreNativeOneChildCarrier Q child C → Fin (depth+2)
  | .inl _ => 0
  | .inr a => (owner a).succ

theorem selfcore_literal_M_ALL_physical_owner_coordinates
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame (selfcoreNativeChainOriginalBodyMarkedState state) depth) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  ∀ a, towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState next)
      (selfcoreLiteralMAncestorFramePrepend level remaining state choice frame) a=
    selfcorePhysicalBodyOwnerOnSum (⟨1,by omega⟩ : Fin (level.size+3)) depth
      (towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState state) frame) a.val := by
  intro next a
  let oldState := selfcoreNativeChainOriginalBodyMarkedState state
  let nextState := selfcoreNativeChainOriginalBodyMarkedState next
  let iso := selfcoreLiteralNativeChainCanonicalChildGraphIso level remaining state choice
  let region := ChildRegion nextState.relation (fun _ => True) nextState.header
    (selfcoreLiteralNativeChainOldEmbedding level remaining state choice state.point)
  let lift := selfcore_literal_chain_advance_ALL_original_hierarchy_nodes_lift level remaining state choice
  rcases a with ⟨physical,survives⟩
  cases physical with
  | inl q =>
    have absent : ¬ region ⟨Sum.inl q,survives⟩ := by
      intro inside
      exact q.property ((selfcore_literal_native_chain_advance_canonical_child_labels level remaining state choice ⟨Sum.inl q,survives⟩).mp inside)
    exact (canonical_body_ancestor_prepend_owner_zero_iff oldState nextState region iso rfl lift frame ⟨Sum.inl q,survives⟩).mpr absent
  | inr a =>
    exact canonical_body_ancestor_prepend_ALL_old_owners_shift oldState nextState region iso rfl lift frame a

theorem selfcore_literal_final_A_ALL_physical_owner_coordinates
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (depth : Nat)
    (frame : TowerPhysicalAncestorFrame
      (selfcoreNativeChainOriginalBodyMarkedState (selfcoreLiteralNativeChainProduce levels state code)) depth) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let actual := selfcoreCountedAOriginalMarkedState ⟨0,by omega⟩ ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  ∀ a : SelfcoreNativeOneChildCarrier (Fin (size+2)) (⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ : Fin (size+2)) final.carrier,towerPhysicalStratumOwner actual
      (selfcoreLiteralFinalAAncestorFramePrepend levels state code size primitive matrix depth frame) a=
    selfcorePhysicalBodyOwnerOnSum (C := final.carrier) (⟨1,by omega⟩ : Fin (size+2)) depth
      (towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState final) frame) a := by
  intro final different actual a
  let old := selfcoreNativeChainOriginalBodyMarkedState final
  let iso := selfcoreCountedACanonicalChildGraphIso (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
    final.vertices final.point primitive final.returned different matrix
  let region := ChildRegion actual.relation (fun _ => True) actual.header (Sum.inr final.point)
  let lift := selfcore_counted_A_ALL_original_body_hierarchy_nodes_lift (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
    final.vertices final.point primitive final.returned different matrix
  cases a with
  | inl q =>
    have absent : ¬ region (Sum.inl q) := by
      intro inside
      exact q.property ((selfcore_counted_A_actual_canonical_child_region_and_entry (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
        final.vertices final.point primitive final.returned different matrix).1 (Sum.inl q) |>.mp inside)
    exact (canonical_body_ancestor_prepend_owner_zero_iff old actual region iso rfl lift frame (Sum.inl q)).mpr absent
  | inr a =>
    exact canonical_body_ancestor_prepend_ALL_old_owners_shift old actual region iso rfl lift frame a

public theorem ownerValSameRegions (state : MarkedStrongState) {firstDepth secondDepth : Nat}
    (first : TowerPhysicalAncestorFrame state firstDepth) (second : TowerPhysicalAncestorFrame state secondDepth)
    (sameDepth : firstDepth=secondDepth) (regions : ∀ i,first.region i=second.region i) (a : state.carrier) :
    (towerPhysicalStratumOwner state first a).val=(towerPhysicalStratumOwner state second a).val := by
  let one := towerPhysicalStratumOwner state first a
  let two := towerPhysicalStratumOwner state second a
  have firstBound : one.val≤firstDepth := by have bound := one.isLt; omega
  have secondBound : two.val≤secondDepth := by have bound := two.isLt; omega
  have firstIn := (tower_physical_owner_region_iff state first a one.val firstBound).mpr (Nat.le_refl _)
  have secondIn := (tower_physical_owner_region_iff state second a two.val secondBound).mpr (Nat.le_refl _)
  have firstMoved : second.region one.val a := (Iff.of_eq (congrFun (regions one.val) a)).mp firstIn
  have secondMoved : first.region two.val a := (Iff.of_eq (congrFun (regions two.val) a)).mpr secondIn
  have le := (tower_physical_owner_region_iff state second a one.val (by omega)).mp firstMoved
  have ge := (tower_physical_owner_region_iff state first a two.val (by omega)).mp secondMoved
  omega

theorem selfcore_literal_COMPLETE_final_A_source_owner_coordinates
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
 :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  let actual := selfcoreCountedAOriginalMarkedState ⟨0,by omega⟩ ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix final.mark
  let start := towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState state)
  let insideFrame := selfcoreLiteralWholeChainBodyAncestorFrame levels state code 0 start
  ∀ a : SelfcoreNativeOneChildCarrier (Fin (size+2)) (⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ : Fin (size+2)) final.carrier,
    (towerPhysicalStratumOwner actual (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix) a).val=
      match a with
      | .inl _ => 0
      | .inr body => (towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState final) insideFrame body).val+1 := by
  intro final different actual start insideFrame a
  let written := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  let joined := selfcoreLiteralFinalAAncestorFramePrepend levels state code size primitive matrix (0+levels.length) insideFrame
  have owners := ownerValSameRegions actual written joined (by omega) (fun _ => rfl) a
  have physical := selfcore_literal_final_A_ALL_physical_owner_coordinates levels state code size primitive matrix
    (0+levels.length) insideFrame a
  have coordinate := owners.trans (congrArg Fin.val physical)
  cases a <;> exact coordinate

end ReducibleFlow.Formal

