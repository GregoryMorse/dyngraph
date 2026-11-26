module
public import CardinalitySequences
public import WeightedGrouping
public import InjectionCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- An unordered layer of independently decorated, pointed cone blocks.
There are no focus or cross-edge choices in this object. -/
def ConeLayerData (V : Type u) (h : V) := Sigma (fun partition : PointedPartition V h =>
  ∀ c : PartitionRoot partition, RootedConeData (PartitionFiber partition c) (partitionFiberRoot partition c))

noncomputable def coneLayerListing (listing : FiniteListing V) (h : V) : FiniteListing (ConeLayerData V h) :=
  sigmaListing (pointedPartitionListing listing h) (partitionConesListing listing)

def ConeLayerAssembly (V : Type u) (h : V) :=
  Sigma (fun layer : ConeLayerData V h => FocusAssembly (PartitionRoot layer.fst))

noncomputable def coneLayerAssemblyListing (listing : FiniteListing V) (h : V) :
    FiniteListing (ConeLayerAssembly V h) :=
  sigmaListing (coneLayerListing listing h)
    (fun layer => focusAssemblyListing (partitionRootListing listing layer.fst))

def choicesToLayerAssembly {h : V} (choices : AllPartitionChoices V h) : ConeLayerAssembly V h :=
  ⟨⟨choices.fst, choices.snd.fst⟩, choices.snd.snd⟩

def layerAssemblyToChoices {h : V} (assembly : ConeLayerAssembly V h) : AllPartitionChoices V h :=
  ⟨assembly.fst.fst, assembly.fst.snd, assembly.snd⟩

theorem layer_choices_layer {h : V} (assembly : ConeLayerAssembly V h) :
    choicesToLayerAssembly (layerAssemblyToChoices assembly) = assembly := by
  obtain ⟨⟨partition, cones⟩, top⟩ := assembly
  rfl

theorem choices_layer_choices {h : V} (choices : AllPartitionChoices V h) :
    layerAssemblyToChoices (choicesToLayerAssembly choices) = choices := by
  obtain ⟨partition, cones, top⟩ := choices
  rfl

noncomputable def coneLayerRootCount {h : V} (listing : FiniteListing V) (layer : ConeLayerData V h) : Nat :=
  (partitionRootListing listing layer.fst).elements.length

theorem cone_layer_roots_bounded {h : V} (listing : FiniteListing V) (layer : ConeLayerData V h) :
    coneLayerRootCount listing layer ≤ listing.elements.length - 1 := by
  have bound := cardinality_injection ⟨partitionRootListing listing layer.fst⟩
    ⟨allowedLoopListing listing (fun v => v = h)⟩
    (fun root => ⟨root.val, root.property.1⟩)
    (fun a b same => Subtype.ext (congrArg (fun v : {v : V // ¬v = h} => v.val) same))
  rw [cardinality_from_listing _ (partitionRootListing listing layer.fst),
    cardinality_from_listing _ (allowedLoopListing listing (fun v => v = h)), allowed_one_length] at bound
  exact bound

noncomputable def coneLayerTag {h : V} (listing : FiniteListing V) (layer : ConeLayerData V h) :
    Fin (listing.elements.length - 1 + 1) :=
  ⟨coneLayerRootCount listing layer, Nat.lt_succ_of_le (cone_layer_roots_bounded listing layer)⟩

noncomputable def coneLayerBlockListing (listing : FiniteListing V) (h : V) (k : Nat) :
    FiniteListing {layer : ConeLayerData V h // coneLayerRootCount listing layer = k} :=
  subtypeListing (coneLayerListing listing h) _

theorem cone_layer_tag_filter_count {h : V} (listing : FiniteListing V)
    (k : Fin (listing.elements.length - 1 + 1)) :
    ((coneLayerListing listing h).elements.filter (fun layer => decide (coneLayerTag listing layer = k))).length =
      finiteCardinality ⟨coneLayerBlockListing listing h k.val⟩ := by
  classical
  have predicates : (fun layer : ConeLayerData V h => decide (coneLayerTag listing layer = k)) =
      (fun layer => decide (coneLayerRootCount listing layer = k.val)) := by
    funext layer
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩
  rw [predicates, cardinality_from_listing _ (coneLayerBlockListing listing h k.val)]
  exact (subtypeListing_length (coneLayerListing listing h) (fun layer => coneLayerRootCount listing layer = k.val)).symm

theorem flat_graph_layer_weighted_count (listing : FiniteListing V) (h : V) :
    finiteCardinality ⟨validFlatGraphListing listing h⟩ =
      ((coneLayerListing listing h).elements.map (fun layer => FocusTopNumber (coneLayerRootCount listing layer))).sum := by
  calc
    finiteCardinality ⟨validFlatGraphListing listing h⟩ =
        finiteCardinality ⟨decoratedPartitionListing listing h⟩ := flat_graph_decorated_partition_count listing h
    _ = finiteCardinality ⟨allPartitionChoicesListing listing h⟩ :=
      cardinality_bijection _ _ decoratedToPartitionChoices partitionChoicesToDecorated
        decorated_choices_decorated choices_decorated_choices
    _ = finiteCardinality ⟨coneLayerAssemblyListing listing h⟩ :=
      cardinality_bijection _ _ choicesToLayerAssembly layerAssemblyToChoices choices_layer_choices layer_choices_layer
    _ = ((coneLayerListing listing h).elements.map (fun layer =>
        finiteCardinality ⟨focusAssemblyListing (partitionRootListing listing layer.fst)⟩)).sum :=
      cardinality_sigma (coneLayerListing listing h)
        (fun layer => ⟨focusAssemblyListing (partitionRootListing listing layer.fst)⟩)
        ⟨coneLayerAssemblyListing listing h⟩
    _ = _ := congrArg (fun weight => ((coneLayerListing listing h).elements.map weight).sum)
      (funext (fun layer => focus_assembly_count_by_size (partitionRootListing listing layer.fst)))

/-- Group the actual independent cone layers by their number of blocks.
This derives the finite numerical convolution; it does not yet derive
the separate min-label-anchored recurrence for its block-layer table. -/
theorem flat_graph_cone_layer_convolution (listing : FiniteListing V) (h : V) :
    finiteCardinality ⟨validFlatGraphListing listing h⟩ =
      ((finListing (listing.elements.length - 1 + 1)).elements.map (fun k =>
        finiteCardinality ⟨coneLayerBlockListing listing h k.val⟩ * FocusTopNumber k.val)).sum := by
  classical
  calc
    finiteCardinality ⟨validFlatGraphListing listing h⟩ =
        ((coneLayerListing listing h).elements.map (fun layer =>
          FocusTopNumber (coneLayerTag listing layer).val)).sum := flat_graph_layer_weighted_count listing h
    _ = ((finListing (listing.elements.length - 1 + 1)).elements.map (fun k =>
        ((coneLayerListing listing h).elements.filter (fun layer => decide (coneLayerTag listing layer = k))).length *
          FocusTopNumber k.val)).sum :=
      finite_weighted_grouping (coneLayerListing listing h).elements
        (finListing (listing.elements.length - 1 + 1)) (coneLayerTag listing) (fun k => FocusTopNumber k.val)
    _ = _ := congrArg List.sum (List.map_congr_left (fun k _ =>
      congrArg (fun count => count * FocusTopNumber k.val) (cone_layer_tag_filter_count listing k)))

noncomputable def ConeBlockNumber (n k : Nat) : Nat :=
  finiteCardinality ⟨coneLayerBlockListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k⟩

theorem flat_number_convolution (n : Nat) : FlatNumber n =
    ((finListing (n + 1)).elements.map (fun k => ConeBlockNumber n k.val * FocusTopNumber k.val)).sum := by
  have convolution := flat_graph_cone_layer_convolution (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
  have size : (finListing (n + 1)).elements.length - 1 + 1 = n + 1 := by
    rw [fin_listing_length]
    omega
  rw [size] at convolution
  exact convolution

end ReducibleFlow.Formal

