module
public import ElectionGraphFamilies
public import SingleOrbitPartitionNormalization

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ElectionPartitionFiber (partition : Setoid V) (C : Quotient partition) :=
  {v : V // Quotient.mk partition v = C}

abbrev ElectionPartitionRegions (partition : Setoid V) :=
  ∀ C : Quotient partition, StrongSimpleGraph (ElectionPartitionFiber partition C)

def electionPartitionLocal (partition : Setoid V) (regions : ElectionPartitionRegions partition) (a b : V) : Prop :=
  ∃ (C : Quotient partition) (x y : ElectionPartitionFiber partition C),
    x.val = a ∧ y.val = b ∧ (regions C).val x y

theorem election_partition_local_iff (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (C : Quotient partition) (x y : ElectionPartitionFiber partition C) :
    electionPartitionLocal partition regions x.val y.val ↔ (regions C).val x y := by
  constructor
  · rintro ⟨D, a, b, first, second, edge⟩
    have same : D = C := a.property.symm.trans ((congrArg (Quotient.mk partition) first).trans x.property)
    subst D
    have ax : a = x := Subtype.ext first
    have bSame : b = y := Subtype.ext second
    subst a
    subst b
    exact edge
  · exact fun edge => ⟨C, x, y, rfl, rfl, edge⟩

theorem election_partition_local_same (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    {a b : V} (edge : electionPartitionLocal partition regions a b) : partition.r a b := by
  obtain ⟨C, x, y, first, second, _⟩ := edge
  have same := x.property.trans y.property.symm
  have related : partition.r x.val y.val := Quotient.exact same
  exact first ▸ second ▸ related

structure ElectionSCCAssembly (V : Type u) where
  partition : Setoid V
  regions : ElectionPartitionRegions partition
  cross : V → V → Prop
  cross_outside : ∀ a b, cross a b → ¬ partition.r a b
  cross_acyclic : Acyclic (BlockCross cross (Quotient.mk partition))

def ElectionSCCAssembly.relation (data : ElectionSCCAssembly V) (a b : V) : Prop :=
  electionPartitionLocal data.partition data.regions a b ∨ data.cross a b

theorem election_assembly_local_iff (data : ElectionSCCAssembly V) (C : Quotient data.partition)
    (a b : ElectionPartitionFiber data.partition C) :
    data.relation a.val b.val ↔ (data.regions C).val a b := by
  constructor
  · intro edge
    rcases edge with localEdge | crossEdge
    · exact (election_partition_local_iff data.partition data.regions C a b).mp localEdge
    · exact False.elim (data.cross_outside _ _ crossEdge (Quotient.exact (a.property.trans b.property.symm)))
  · exact fun edge => Or.inl ((election_partition_local_iff data.partition data.regions C a b).mpr edge)

theorem election_assembly_cross_iff (data : ElectionSCCAssembly V) (a b : V)
    (outside : ¬ data.partition.r a b) : data.relation a b ↔ data.cross a b :=
  ⟨fun edge => edge.elim (fun localEdge => False.elim
    (outside (election_partition_local_same data.partition data.regions localEdge))) id, Or.inr⟩

theorem election_assembly_loopless (data : ElectionSCCAssembly V) : Loopless data.relation := by
  intro v edge
  rcases edge with localEdge | crossEdge
  · let C := Quotient.mk data.partition v
    let x : ElectionPartitionFiber data.partition C := ⟨v, rfl⟩
    exact (data.regions C).property.2 x
      ((election_partition_local_iff data.partition data.regions C x x).mp localEdge)
  · exact data.cross_outside v v crossEdge (data.partition.refl v)

theorem election_assembly_fibers_strong (data : ElectionSCCAssembly V) (a b : V)
    (same : Quotient.mk data.partition a = Quotient.mk data.partition b) :
    Reach (inside data.relation (fun v => Quotient.mk data.partition v = Quotient.mk data.partition a)) a b := by
  let C := Quotient.mk data.partition a
  let x : ElectionPartitionFiber data.partition C := ⟨a, rfl⟩
  let y : ElectionPartitionFiber data.partition C := ⟨b, same.symm⟩
  exact reach_map Subtype.val (fun p q edge =>
    ⟨p.property, q.property, (election_assembly_local_iff data C p q).mpr edge⟩)
    ((data.regions C).property.1 x y)

theorem election_assembly_block_cross_iff (data : ElectionSCCAssembly V) (C D : Quotient data.partition) :
    BlockCross data.relation (Quotient.mk data.partition) C D ↔ BlockCross data.cross (Quotient.mk data.partition) C D := by
  constructor
  · rintro ⟨different, a, b, aMember, bMember, edge⟩
    have outside : ¬ data.partition.r a b := fun same =>
      different (aMember.symm.trans ((@Quotient.sound V data.partition a b same).trans bMember))
    exact ⟨different, a, b, aMember, bMember, (election_assembly_cross_iff data a b outside).mp edge⟩
  · rintro ⟨different, a, b, aMember, bMember, edge⟩
    exact ⟨different, a, b, aMember, bMember, Or.inr edge⟩

theorem election_assembly_block_acyclic (data : ElectionSCCAssembly V) :
    Acyclic (BlockCross data.relation (Quotient.mk data.partition)) := by
  intro C D edge back
  exact data.cross_acyclic C D ((election_assembly_block_cross_iff data C D).mp edge)
    (reach_mono (fun a b e => (election_assembly_block_cross_iff data a b).mp e) back)

theorem election_assembly_scc_iff (data : ElectionSCCAssembly V) (a b : V) :
    SameSCC data.relation a b ↔ data.partition.r a b := by
  constructor
  · intro same
    exact Quotient.exact (acyclic_same_scc_eq (election_assembly_block_acyclic data)
      ⟨reach_projects_blocks same.1, reach_projects_blocks same.2⟩)
  · intro same
    have labels : Quotient.mk data.partition a = Quotient.mk data.partition b := @Quotient.sound V data.partition a b same
    exact ⟨reach_mono (fun _ _ e => e.2.2) (election_assembly_fibers_strong data a b labels),
      reach_mono (fun _ _ e => e.2.2) (election_assembly_fibers_strong data b a labels.symm)⟩

theorem election_assembly_canonical_partition (data : ElectionSCCAssembly V) : sccSetoid data.relation = data.partition :=
  setoid_relation_ext (election_assembly_scc_iff data)

end ReducibleFlow.Formal

