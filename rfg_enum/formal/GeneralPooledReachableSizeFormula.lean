module
public import GeneralPooledReachableCounts
public import IntegerSubsetGrouping

@[expose] public section

/-! Actual pool and vertex relabeling and the complete binomial size sum
for Robinson's lambda. No reachable subset, including the empty one, is dropped. -/
namespace ReducibleFlow.Formal

universe p q u w
variable {P : Type p} {Q : Type q} {V : Type u} {W : Type w}

def transportGeneralPooledCfg (pools : LabelIso P Q) (vertices : LabelIso V W)
    (graph : GeneralPooledCfg P V) : GeneralPooledCfg Q W := by
  let edges := transportedRelation vertices graph.val.fst.val
  let feeds := fun pool v => graph.val.snd (pools.backward pool) (vertices.backward v)
  refine ⟨(⟨edges, fun v => graph.val.fst.property (vertices.backward v)⟩, feeds), ?_⟩
  intro v
  obtain ⟨pool, start, feed, path⟩ := graph.property (vertices.backward v)
  refine ⟨pools.forward pool, vertices.forward start, ?_, ?_⟩
  · change graph.val.snd (pools.backward (pools.forward pool)) (vertices.backward (vertices.forward start))
    rw [pools.left_inverse, vertices.left_inverse]
    exact feed
  · have moved := (iso_reach_iff (transportedRelationIso vertices graph.val.fst.val)).mp path
    change Reach edges (vertices.forward start) (vertices.forward (vertices.backward v)) at moved
    simpa only [vertices.right_inverse] using moved

theorem general_pooled_cfg_transport_roundtrip (pools : LabelIso P Q) (vertices : LabelIso V W)
    (graph : GeneralPooledCfg P V) :
    transportGeneralPooledCfg pools.symm vertices.symm (transportGeneralPooledCfg pools vertices graph) = graph := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact transported_relation_roundtrip vertices graph.val.fst.val
  · funext pool v
    change graph.val.snd (pools.backward (pools.forward pool)) (vertices.backward (vertices.forward v)) = graph.val.snd pool v
    rw [pools.left_inverse, vertices.left_inverse]

theorem general_pooled_cfg_count_relabel (sourcePools : FiniteListing P) (targetPools : FiniteListing Q)
    (source : FiniteListing V) (target : FiniteListing W) (pools : LabelIso P Q) (vertices : LabelIso V W) :
    finiteCardinality ⟨generalPooledCfgListing sourcePools source⟩ =
      finiteCardinality ⟨generalPooledCfgListing targetPools target⟩ :=
  cardinality_bijection _ _ (transportGeneralPooledCfg pools vertices)
    (transportGeneralPooledCfg pools.symm vertices.symm)
    (general_pooled_cfg_transport_roundtrip pools vertices)
    (general_pooled_cfg_transport_roundtrip pools.symm vertices.symm)

noncomputable def GeneralPooledCfgNumber (m n : Nat) : Nat :=
  finiteCardinality ⟨generalPooledCfgListing (finListing m) (finListing n)⟩

theorem general_pooled_cfg_count_by_size (pools : FiniteListing P) (vertices : FiniteListing V) :
    finiteCardinality ⟨generalPooledCfgListing pools vertices⟩ =
      GeneralPooledCfgNumber pools.elements.length vertices.elements.length :=
  general_pooled_cfg_count_relabel pools (finListing pools.elements.length) vertices
    (finListing vertices.elements.length) (listingLabelIso pools) (listingLabelIso vertices)

theorem general_pooled_cfg_empty_vertices (m : Nat) : GeneralPooledCfgNumber m 0 = 1 := by
  let graph : GeneralPooledCfg (Fin m) (Fin 0) :=
    ⟨(⟨fun _ _ => False, fun v => Fin.elim0 v⟩, fun _ _ => False), fun v => Fin.elim0 v⟩
  have unique : ∀ other : GeneralPooledCfg (Fin m) (Fin 0), other = graph := by
    intro other
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext v
      exact Fin.elim0 v
    · funext pool v
      exact Fin.elim0 v
  let listing : FiniteListing (GeneralPooledCfg (Fin m) (Fin 0)) :=
    ⟨[graph], by simp, fun other => List.mem_singleton.mpr (unique other)⟩
  exact cardinality_from_listing _ listing

theorem general_pooled_cfg_empty_pool (n : Nat) (positive : 0 < n) : GeneralPooledCfgNumber 0 n = 0 := by
  apply cardinality_empty _
  intro graph
  obtain ⟨pool, _, _, _⟩ := graph.property ⟨0, positive⟩
  exact Fin.elim0 pool

theorem general_pooled_reachable_whole_size_sum (pools : FiniteListing P) (vertices : FiniteListing V) :
    (2 ^ (vertices.elements.length * (vertices.elements.length + pools.elements.length - 1)) : Nat) =
      IntPrefixSum (vertices.elements.length + 1) (fun k =>
        (Binomial vertices.elements.length k : Int) *
          ((GeneralPooledCfgNumber pools.elements.length k : Int) *
            (2 ^ ((vertices.elements.length - k) * (vertices.elements.length - 1)) : Nat))) := by
  classical
  have counted := congrArg (fun n : Nat => (n : Int)) (general_pooled_reachable_whole_subset_sum pools vertices)
  rw [← sum_map_nat_cast] at counted
  let weight := fun k => (GeneralPooledCfgNumber pools.elements.length k : Int) *
    (2 ^ ((vertices.elements.length - k) * (vertices.elements.length - 1)) : Nat)
  have terms :
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        ((finiteCardinality ⟨generalPooledCfgListing pools (subtypeListing vertices selected)⟩ *
          2 ^ ((subtypeListing vertices (fun v => ¬ selected v)).elements.length * (vertices.elements.length - 1)) : Nat) : Int))).sum =
      ((predicateCandidates vertices.elements).map (fun selected => weight (selectionSize vertices.elements selected))).sum := by
    have elements : (predicateListing vertices.elements vertices.complete).elements = predicateCandidates vertices.elements :=
      uniqueList_eq_of_nodup (predicateCandidates_nodup vertices.nodup)
    rw [elements]
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have split := subset_and_complement_size vertices selected
    have complement : (subtypeListing vertices (fun v => ¬ selected v)).elements.length =
        vertices.elements.length - (subtypeListing vertices selected).elements.length := by omega
    rw [Int.natCast_mul, general_pooled_cfg_count_by_size pools (subtypeListing vertices selected),
      complement, selection_size_listing]
  exact counted.trans (terms.trans (subset_integer_size_sum vertices weight))

end ReducibleFlow.Formal

