module
public import StrongSetSaturatedSplitting
public import EquivariantAnchorOrbitCounting
public import EquivariantPointedDecorationReindexing

@[expose] public section

/-! Full inverse maps between literal invariant SCC-discrete graphs and
their canonical anchor block orbit, its strong graphs, and the complement. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev StrongSetAnchorSplitData (permutation : LabelIso V V) (anchor : V) (loops : Bool) :=
  Sigma (fun data : EquivariantAnchorOrbitSplit permutation anchor =>
    StrongSetCovariantAtoms data.snd.fst.val loops × StrongSetCovariantAtoms data.snd.snd loops)

noncomputable def strongSetAnchorSplitLabels (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    LabelIso (StrongSetEquivariantData permutation loops) (StrongSetAnchorSplitData permutation anchor loops) :=
  (dependentSigmaReindexLabels (equivariantAnchorOrbitSplitLabels permutation anchor).symm
    (fun partition => StrongSetCovariantAtoms partition loops)).symm.trans
    (sigmaFiberwiseLabels
      (fun data : EquivariantAnchorOrbitSplit permutation anchor =>
        StrongSetCovariantAtoms (joinEquivariantAnchorOrbitSplit permutation anchor data) loops)
      (fun data => StrongSetCovariantAtoms data.snd.fst.val loops × StrongSetCovariantAtoms data.snd.snd loops)
      (fun data => by
        have labels := strongSetCovariantSplitLabels
          (joinEquivariantPartitions permutation data.fst.val data.snd.fst.val data.snd.snd) data.fst.val
          (joined_equivariant_partition_saturated permutation data.fst.val data.snd.fst.val data.snd.snd) loops
        rw [restrict_join_equivariant_partition_left, restrict_join_equivariant_partition_right] at labels
        exact labels))

noncomputable def strongSetAnchorGraphLabels (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    LabelIso (StrongSetFixedGraph permutation loops) (StrongSetAnchorSplitData permutation anchor loops) :=
  (strongSetFixedLabels permutation loops).trans (strongSetAnchorSplitLabels permutation anchor loops)

theorem strong_set_anchor_graph_roundtrip (permutation : LabelIso V V) (anchor : V) (loops : Bool)
    (graph : StrongSetFixedGraph permutation loops) :
    (strongSetAnchorGraphLabels permutation anchor loops).backward
      ((strongSetAnchorGraphLabels permutation anchor loops).forward graph) = graph :=
  (strongSetAnchorGraphLabels permutation anchor loops).left_inverse graph

theorem strong_set_anchor_atoms_roundtrip (permutation : LabelIso V V) (anchor : V) (loops : Bool)
    (data : StrongSetAnchorSplitData permutation anchor loops) :
    (strongSetAnchorGraphLabels permutation anchor loops).forward
      ((strongSetAnchorGraphLabels permutation anchor loops).backward data) = data :=
  (strongSetAnchorGraphLabels permutation anchor loops).right_inverse data

theorem strong_set_anchor_extracted_support (permutation : LabelIso V V) (anchor : V) (loops : Bool)
    (graph : StrongSetFixedGraph permutation loops) :
    ((strongSetAnchorGraphLabels permutation anchor loops).forward graph).fst.fst.val.val =
      partitionAnchorOrbitSupport (strongSetFixedExtract graph).fst anchor := rfl

theorem strong_set_anchor_reconstructed_partition (permutation : LabelIso V V) (anchor : V) (loops : Bool)
    (data : StrongSetAnchorSplitData permutation anchor loops) :
    (strongSetFixedExtract ((strongSetAnchorGraphLabels permutation anchor loops).backward data)).fst =
      joinEquivariantAnchorOrbitSplit permutation anchor data.fst := by
  have same := strong_set_covariant_atoms_roundtrip
    ((strongSetAnchorSplitLabels permutation anchor loops).backward data)
  exact congrArg Sigma.fst same

theorem strong_set_anchor_reconstruction_no_crossing (permutation : LabelIso V V) (anchor : V) (loops : Bool)
    (data : StrongSetAnchorSplitData permutation anchor loops) (a b : V)
    (different : ¬ (data.fst.fst.val.val a ↔ data.fst.fst.val.val b)) :
    ¬ ((strongSetAnchorGraphLabels permutation anchor loops).backward data).val.val a b := by
  intro edge
  let graph := (strongSetAnchorGraphLabels permutation anchor loops).backward data
  have same := graph.val.property.2 a b edge
  have partition := strong_set_anchor_reconstructed_partition permutation anchor loops data
  have related : (strongSetFixedExtract graph).fst.val.r a b := same
  rw [partition] at related
  exact different (joined_equivariant_partition_saturated permutation data.fst.fst.val
    data.fst.snd.fst.val data.fst.snd.snd a b related)

noncomputable def strongSetAnchorSplitDataListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    FiniteListing (StrongSetAnchorSplitData permutation anchor loops) :=
  sigmaListing (equivariantAnchorOrbitSplitListing vertices permutation anchor) (fun data =>
    productListing
      (strongSetCovariantAtomsListing (subtypeListing vertices data.fst.val.val) loops data.snd.fst.val)
      (strongSetCovariantAtomsListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) loops data.snd.snd))

theorem strong_set_anchor_whole_graph_cardinality (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    finiteCardinality ⟨rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation⟩ =
      finiteCardinality ⟨strongSetAnchorSplitDataListing vertices permutation anchor loops⟩ :=
  cardinality_bijection _ _ (strongSetAnchorGraphLabels permutation anchor loops).forward
    (strongSetAnchorGraphLabels permutation anchor loops).backward
    (strongSetAnchorGraphLabels permutation anchor loops).left_inverse
    (strongSetAnchorGraphLabels permutation anchor loops).right_inverse

end ReducibleFlow.Formal

