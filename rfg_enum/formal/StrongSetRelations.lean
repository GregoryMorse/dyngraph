module
public import SccSignedGraphCuts
public import ElectionComponentFibers
public import PartitionBlockChoices
public import MergePartitions

@[expose] public section

/-! Actual SET assembly of strong graphs on the nonempty quotient blocks.
Both literal loop conventions are retained. There are no interblock arcs. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev StrongSetAtom (V : Type u) (loops : Bool) :=
  {E : V → V → Prop // Strong E ∧ sccSourceLoopFamily loops E}

abbrev StrongSetAtoms (partition : Setoid V) (loops : Bool) :=
  ∀ C : Quotient partition, StrongSetAtom (PartitionBlock partition C) loops

structure StrongSetAssembly (V : Type u) (loops : Bool) where
  partition : Setoid V
  atoms : StrongSetAtoms partition loops

def StrongSetAssembly.relation {loops : Bool} (data : StrongSetAssembly V loops) (a b : V) : Prop :=
  ∃ (C : Quotient data.partition) (x y : PartitionBlock data.partition C),
    x.val = a ∧ y.val = b ∧ (data.atoms C).val x y

theorem strong_set_block_nonempty (partition : Setoid V) (C : Quotient partition) :
    Nonempty (PartitionBlock partition C) := by
  induction C using Quotient.inductionOn with
  | h v => exact ⟨⟨v, rfl⟩⟩

theorem strong_set_local_iff {loops : Bool} (data : StrongSetAssembly V loops)
    (C : Quotient data.partition) (x y : PartitionBlock data.partition C) :
    data.relation x.val y.val ↔ (data.atoms C).val x y := by
  constructor
  · rintro ⟨D, a, b, first, second, edge⟩
    have same : D = C := a.property.symm.trans
      ((congrArg (Quotient.mk data.partition) first).trans x.property)
    subst D
    have ax : a = x := Subtype.ext first
    have bySame : b = y := Subtype.ext second
    subst a
    subst b
    exact edge
  · exact fun edge => ⟨C, x, y, rfl, rfl, edge⟩

theorem strong_set_edge_same {loops : Bool} (data : StrongSetAssembly V loops)
    {a b : V} (edge : data.relation a b) : data.partition.r a b := by
  obtain ⟨C, x, y, first, second, _⟩ := edge
  have related : data.partition.r x.val y.val := Quotient.exact (x.property.trans y.property.symm)
  exact first ▸ second ▸ related

theorem strong_set_reach_same {loops : Bool} (data : StrongSetAssembly V loops)
    {a b : V} (path : Reach data.relation a b) : data.partition.r a b := by
  induction path with
  | refl => exact data.partition.refl _
  | tail _ edge ih => exact data.partition.trans ih (strong_set_edge_same data edge)

theorem strong_set_same_reach {loops : Bool} (data : StrongSetAssembly V loops)
    {a b : V} (same : data.partition.r a b) : Reach data.relation a b := by
  let C := Quotient.mk data.partition a
  let x : PartitionBlock data.partition C := ⟨a, rfl⟩
  let y : PartitionBlock data.partition C := ⟨b, (Quotient.sound same).symm⟩
  exact reach_map Subtype.val (fun p q edge => (strong_set_local_iff data C p q).mpr edge)
    ((data.atoms C).property.1 x y)

theorem strong_set_scc_iff {loops : Bool} (data : StrongSetAssembly V loops) (a b : V) :
    SameSCC data.relation a b ↔ data.partition.r a b :=
  ⟨fun same => strong_set_reach_same data same.1,
    fun same => ⟨strong_set_same_reach data same, strong_set_same_reach data (data.partition.symm same)⟩⟩

theorem strong_set_canonical_partition {loops : Bool} (data : StrongSetAssembly V loops) :
    sccSetoid data.relation = data.partition := partition_ext (strong_set_scc_iff data)

theorem strong_set_loop_family {loops : Bool} (data : StrongSetAssembly V loops) :
    sccSourceLoopFamily loops data.relation := by
  cases loops with
  | true => trivial
  | false =>
    intro v edge
    let C := Quotient.mk data.partition v
    let x : PartitionBlock data.partition C := ⟨v, rfl⟩
    exact (data.atoms C).property.2 x ((strong_set_local_iff data C x x).mp edge)

theorem strong_set_discrete_family {loops : Bool} (data : StrongSetAssembly V loops) :
    sccSourceDiscreteFamily loops data.relation :=
  ⟨strong_set_loop_family data, fun a b edge =>
    (strong_set_scc_iff data a b).mpr (strong_set_edge_same data edge)⟩

end ReducibleFlow.Formal

