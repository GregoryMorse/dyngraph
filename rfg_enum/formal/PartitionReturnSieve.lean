module
public import SourcePoolSinkReturns
public import SelectedEventAvoidance
public import MarkedSinkPoolRegionAssemblies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev PartitionReturnPopulation {h : V} (partition : PointedPartition V h) :=
  PartitionReachablePoolAssembly Unit partition × ({v : V // v ≠ h} → Prop)

noncomputable def partitionReturnPopulationListing {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) : FiniteListing (PartitionReturnPopulation partition) :=
  let proper := subtypeListing vertices (fun v => v ≠ h)
  productListing (partitionReachablePoolAssemblyListing unitListing vertices partition)
    (predicateListing proper.elements proper.complete)

def PartitionReturnMiss {h : V} {partition : PointedPartition V h}
    (data : PartitionReturnPopulation partition) (c : PartitionRoot partition) : Prop :=
  Sink (headerCondensation (regionAssemblyHeaderOwner partition) data.fst.snd.val.fst.val) c ∧
    ∀ v : {v : V // v ≠ h}, partition.owner v.val = c.val → ¬ data.snd v

theorem partition_return_no_miss_iff {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (data : PartitionReturnPopulation partition) :
    ¬ SomeHit (partitionRootListing vertices partition).elements (PartitionReturnMiss data) ↔
      CoversPartitionSinks partition data.fst.snd.val data.snd := by
  constructor
  · intro noMiss c sink
    by_cases existsBit : ∃ v : {v : V // v ≠ h}, partition.owner v.val = c.val ∧ data.snd v
    · exact existsBit
    · exact False.elim (noMiss ⟨c, (partitionRootListing vertices partition).complete c,
        sink, fun v owner bit => existsBit ⟨v, owner, bit⟩⟩)
  · intro covers ⟨c, _, sink, miss⟩
    obtain ⟨v, owner, bit⟩ := covers c sink
    exact miss v owner bit

abbrev PartitionReturnAssembly {h : V} (partition : PointedPartition V h) :=
  Sigma (fun assembly : PartitionReachablePoolAssembly Unit partition =>
    {bits : {v : V // v ≠ h} → Prop // CoversPartitionSinks partition assembly.snd.val bits})

noncomputable def partitionReturnAssemblyListing {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) : FiniteListing (PartitionReturnAssembly partition) :=
  sigmaListing (partitionReachablePoolAssemblyListing unitListing vertices partition)
    (fun assembly => partitionSinkReturnBitsListing vertices partition assembly.snd.val)

theorem partition_return_assembly_avoidance_count {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionReturnAssemblyListing vertices partition⟩ =
      finiteCardinality ⟨subtypeListing (partitionReturnPopulationListing vertices partition)
        (fun data => ¬ SomeHit (partitionRootListing vertices partition).elements (PartitionReturnMiss data))⟩ :=
  cardinality_bijection _ _
    (fun data => ⟨(data.fst, data.snd.val),
      (partition_return_no_miss_iff vertices partition _).mpr data.snd.property⟩)
    (fun data => ⟨data.val.fst, data.val.snd,
      (partition_return_no_miss_iff vertices partition _).mp data.property⟩)
    (fun _ => rfl) (fun _ => Subtype.ext rfl)

noncomputable def partitionReturnMissLabels {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    LabelIso
      {data : PartitionReturnPopulation partition // SelectionHit (partitionRootListing vertices partition).elements
        (PartitionReturnMiss data) marked}
      (PartitionReachableMarkedSinkPoolAssembly Unit partition marked ×
        {bits : {v : V // v ≠ h} → Prop // ∀ v, marked (regionAssemblyHeaderOwner partition v) → ¬ bits v}) where
  forward := fun data =>
    ((data.val.fst.fst,
      ⟨(⟨data.val.fst.snd.val.fst,
          fun c mark => (data.property c ((partitionRootListing vertices partition).complete c) mark).1⟩,
        data.val.fst.snd.val.snd), data.val.fst.snd.property⟩),
      ⟨data.val.snd, fun v mark =>
        (data.property (regionAssemblyHeaderOwner partition v)
          ((partitionRootListing vertices partition).complete _) mark).2 v rfl⟩)
  backward := fun data =>
    ⟨((data.fst.fst, ⟨forgetMarkedSinkPoolGraph data.fst.snd.val, data.fst.snd.property⟩), data.snd.val), by
      intro c _ mark
      refine ⟨data.fst.snd.val.fst.property c mark, ?_⟩
      intro v owner
      have same : regionAssemblyHeaderOwner partition v = c := Subtype.ext owner
      exact data.snd.property v (same.symm ▸ mark)⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun data => Prod.ext (Prod.ext rfl (Subtype.ext (Prod.ext (Subtype.ext rfl) rfl))) (Subtype.ext rfl)

theorem partition_return_miss_intersection_count {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    finiteCardinality ⟨selectedEventListing (partitionReturnPopulationListing vertices partition)
      (partitionRootListing vertices partition) PartitionReturnMiss marked⟩ =
      finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing unitListing vertices partition marked⟩ *
        2 ^ ((subtypeListing vertices (fun v => v ≠ h)).elements.length -
          selectionSize (subtypeListing vertices (fun v => v ≠ h)).elements
            (fun v => marked (regionAssemblyHeaderOwner partition v))) := by
  let iso := partitionReturnMissLabels vertices partition marked
  let left := partitionReachableMarkedSinkPoolAssemblyListing unitListing vertices partition marked
  let right := avoidingPredicateListing (subtypeListing vertices (fun v => v ≠ h))
    (fun v => marked (regionAssemblyHeaderOwner partition v))
  rw [cardinality_bijection _ ⟨productListing left right⟩ iso.forward iso.backward iso.left_inverse iso.right_inverse,
    cardinality_product ⟨left⟩ ⟨right⟩, avoiding_predicate_count]

theorem partition_return_assembly_signed_sieve {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) :
    (finiteCardinality ⟨partitionReturnAssemblyListing vertices partition⟩ : Int) =
      ((predicateCandidates (partitionRootListing vertices partition).elements).map (fun marked =>
        AlternatingSign (selectionSize (partitionRootListing vertices partition).elements marked) *
          (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing unitListing vertices partition marked⟩ : Int) *
            (2 ^ ((subtypeListing vertices (fun v => v ≠ h)).elements.length -
              selectionSize (subtypeListing vertices (fun v => v ≠ h)).elements
                (fun v => marked (regionAssemblyHeaderOwner partition v))) : Nat))).sum := by
  rw [partition_return_assembly_avoidance_count,
    selected_event_avoidance_count (partitionReturnPopulationListing vertices partition)
      (partitionRootListing vertices partition) PartitionReturnMiss]
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  rw [partition_return_miss_intersection_count, Int.natCast_mul, Int.mul_assoc]

end ReducibleFlow.Formal

