module
public import AnchoredConeCounting
public import MarkedPartitionCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev MarkedPointedPartition (V : Type u) (h : V) :=
  Sigma (fun partition : PointedPartition V h => PartitionRoot partition)

abbrev PointedSelectedBlock (V : Type u) (h : V) :=
  Sigma (fun root : {v : V // v ≠ h} => AnchoredBlock V h root.val)

abbrev DetachedMarkedPartition (V : Type u) (h : V) :=
  Sigma (fun block : PointedSelectedBlock V h =>
    PointedPartition (ComplementLabel block.snd) (complementRoot block.snd))

def detachedAnchorData {h : V} (data : DetachedMarkedPartition V h) :
    AnchorPartitionData V h data.fst.fst.val :=
  ⟨data.fst.snd, ⟨data.fst.fst.val, data.fst.snd.property.2⟩, data.snd⟩

noncomputable def attachMarkedBlock {h : V} (data : DetachedMarkedPartition V h) :
    MarkedPointedPartition V h :=
  ⟨joinAnchorPartition (detachedAnchorData data), joinedAnchorRoot (detachedAnchorData data)⟩

def detachMarkedBlock {h : V} (data : MarkedPointedPartition V h) :
    DetachedMarkedPartition V h :=
  ⟨⟨⟨data.snd.val, data.snd.property.1⟩, splitAnchorBlock data.fst data.snd.property.1⟩,
    splitComplementPartition data.fst data.snd.property.1⟩

theorem detached_marked_root_projection {h : V} (data : DetachedMarkedPartition V h) :
    (attachMarkedBlock data).snd.val = data.fst.fst.val := rfl

theorem marked_pointed_partition_ext {h : V} {first second : MarkedPointedPartition V h}
    (partitions : first.fst = second.fst) (roots : first.snd.val = second.snd.val) : first = second := by
  rcases first with ⟨firstPartition, firstRoot⟩
  rcases second with ⟨secondPartition, secondRoot⟩
  cases partitions
  exact congrArg (Sigma.mk firstPartition) (Subtype.ext roots)

theorem attached_detached_marked_partition {h : V} (data : MarkedPointedPartition V h) :
    attachMarkedBlock (detachMarkedBlock data) = data := by
  have oldRoot : data.fst.owner data.snd.val = data.snd.val := data.snd.property.2
  have anchors : detachedAnchorData (detachMarkedBlock data) =
      splitAnchorPartition data.fst data.snd.property.1 := by
    apply congrArg (Sigma.mk (splitAnchorBlock data.fst data.snd.property.1))
    apply Prod.ext
    · exact Subtype.ext oldRoot.symm
    · rfl
  apply marked_pointed_partition_ext
  · exact (congrArg joinAnchorPartition anchors).trans (join_split_anchor_partition _ _)
  · rfl

theorem attach_marked_block_injective {h : V} {first second : DetachedMarkedPartition V h}
    (same : attachMarkedBlock first = attachMarkedBlock second) : first = second := by
  have roots : first.fst.fst = second.fst.fst :=
    Subtype.ext (congrArg (fun data : MarkedPointedPartition V h => data.snd.val) same)
  have parts := congrArg (fun data : MarkedPointedPartition V h => data.fst) same
  rcases first with ⟨⟨firstRoot, firstBlock⟩, firstRest⟩
  rcases second with ⟨⟨secondRoot, secondBlock⟩, secondRest⟩
  cases roots
  have anchors := join_anchor_partition_injective
    (detachedAnchorData (⟨⟨firstRoot, firstBlock⟩, firstRest⟩ : DetachedMarkedPartition V h))
    (detachedAnchorData (⟨⟨firstRoot, secondBlock⟩, secondRest⟩ : DetachedMarkedPartition V h)) parts
  have blocks : firstBlock = secondBlock := congrArg Sigma.fst anchors
  cases blocks
  have rests : firstRest = secondRest := by
    have pairs : ((⟨firstRoot.val, firstBlock.property.2⟩ : BlockLabel firstBlock), firstRest) =
        ((⟨firstRoot.val, firstBlock.property.2⟩ : BlockLabel firstBlock), secondRest) := by
      exact eq_of_heq (Sigma.mk.inj anchors).2
    exact congrArg Prod.snd pairs
  cases rests
  rfl

theorem detached_attached_marked_partition {h : V} (data : DetachedMarkedPartition V h) :
    detachMarkedBlock (attachMarkedBlock data) = data :=
  attach_marked_block_injective (attached_detached_marked_partition (attachMarkedBlock data))

noncomputable def markedBlockLabels {h : V} :
    LabelIso (DetachedMarkedPartition V h) (MarkedPointedPartition V h) :=
  ⟨attachMarkedBlock, detachMarkedBlock, detached_attached_marked_partition,
    attached_detached_marked_partition⟩

noncomputable def markedPointedPartitionListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (MarkedPointedPartition V h) :=
  sigmaListing (pointedPartitionListing vertices h) (partitionRootListing vertices)

noncomputable def pointedSelectedBlockListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (PointedSelectedBlock V h) :=
  sigmaListing (subtypeListing vertices (fun v => v ≠ h))
    (fun root => anchoredBlockListing vertices h root.val)

noncomputable def detachedMarkedPartitionListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (DetachedMarkedPartition V h) :=
  sigmaListing (pointedSelectedBlockListing vertices h) (fun block =>
    pointedPartitionListing (complementListing vertices block.snd) (complementRoot block.snd))

end ReducibleFlow.Formal

