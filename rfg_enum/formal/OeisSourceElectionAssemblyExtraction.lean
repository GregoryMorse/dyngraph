module
public import OeisSourceElectionFamilies
public import SourceCorePoolBijection
public import EquivariantProtectedRootInventoryFormula

@[expose] public section

/-! Extraction of the complete D assembly from the literal source-election
objects. The SCC/root coordinates and every real graph edge are retained. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def oeisElectionRootValue (partition : PointedPartition (Option V) none)
    (c : PartitionRoot partition) : V :=
  (optionRootComplementSourceLabels V).backward ⟨c.val, c.property.1⟩

theorem oeis_election_root_some (partition : PointedPartition (Option V) none)
    (c : PartitionRoot partition) : some (oeisElectionRootValue partition c) = c.val :=
  congrArg Subtype.val ((optionRootComplementSourceLabels V).right_inverse ⟨c.val, c.property.1⟩)

def oeisComponentRootLabels (E : V → V → Prop) (header : ComponentHeaderAssignment E) :
    LabelIso (Component E) (PartitionRoot (oeisComponentHeaderPartition E header)) where
  forward C := by
    refine ⟨some (header C).val, ?_, ?_⟩
    · intro impossible; cases impossible
    · exact congrArg some (congrArg (fun D => (header D).val) (header C).property)
  backward c := componentOf E (oeisElectionRootValue (oeisComponentHeaderPartition E header) c)
  left_inverse C := by
    change componentOf E (header C).val = C
    exact (header C).property
  right_inverse c := by
    apply Subtype.ext
    have fixed := c.property.2
    rw [← oeis_election_root_some] at fixed
    exact fixed.trans (oeis_election_root_some _ c)

theorem oeis_component_root_value (E : V → V → Prop) (header : ComponentHeaderAssignment E)
    (C : Component E) :
    oeisElectionRootValue (oeisComponentHeaderPartition E header)
      ((oeisComponentRootLabels E header).forward C) = (header C).val := rfl

def oeisComponentFiberLabels (E : V → V → Prop) (header : ComponentHeaderAssignment E)
    (C : Component E) :
    LabelIso {v : V // componentOf E v = C}
      (PartitionFiber (oeisComponentHeaderPartition E header) ((oeisComponentRootLabels E header).forward C)) where
  forward a := ⟨some a.val, congrArg (fun D => some (header D).val) a.property⟩
  backward a :=
    let v := (optionRootComplementSourceLabels V).backward
      ⟨a.val, partition_fiber_ne_root _ _ a⟩
    have someV : some v = a.val :=
      congrArg Subtype.val ((optionRootComplementSourceLabels V).right_inverse
        ⟨a.val, partition_fiber_ne_root _ _ a⟩)
    have same : some (header (componentOf E v)).val = some (header C).val := by
      have member := a.property
      rw [← someV] at member
      exact member
    ⟨v, (header (componentOf E v)).property.symm.trans
      ((congrArg (componentOf E) (Option.some.inj same)).trans (header C).property)⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse a := Subtype.ext
    (congrArg (fun x : RootComplement (none : Option V) => x.val) ((optionRootComplementSourceLabels V).right_inverse
      ⟨a.val, partition_fiber_ne_root _ _ a⟩))

theorem oeis_component_fiber_root (E : V → V → Prop) (header : ComponentHeaderAssignment E)
    (C : Component E) :
    (oeisComponentFiberLabels E header C).forward (header C) =
      partitionFiberRoot (oeisComponentHeaderPartition E header) ((oeisComponentRootLabels E header).forward C) :=
  Subtype.ext rfl

def oeisComponentFiberAtLabels (E : V → V → Prop) (header : ComponentHeaderAssignment E)
    (c : PartitionRoot (oeisComponentHeaderPartition E header)) :
    LabelIso {v : V // componentOf E v = (oeisComponentRootLabels E header).backward c}
      (PartitionFiber (oeisComponentHeaderPartition E header) c) where
  forward a := ⟨some a.val, (congrArg (fun D => some (header D).val) a.property).trans
    (congrArg Subtype.val ((oeisComponentRootLabels E header).right_inverse c))⟩
  backward a :=
    let v := (optionRootComplementSourceLabels V).backward
      ⟨a.val, partition_fiber_ne_root _ _ a⟩
    have someV : some v = a.val :=
      congrArg Subtype.val ((optionRootComplementSourceLabels V).right_inverse
        ⟨a.val, partition_fiber_ne_root _ _ a⟩)
    have own : some (header (componentOf E v)).val = c.val := by
      have member := a.property
      rw [← someV] at member
      exact member
    have chosen := own.trans
      (congrArg Subtype.val ((oeisComponentRootLabels E header).right_inverse c)).symm
    ⟨v, (header (componentOf E v)).property.symm.trans
      ((congrArg (componentOf E) (Option.some.inj chosen)).trans
        (header ((oeisComponentRootLabels E header).backward c)).property)⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse a := Subtype.ext
    (congrArg (fun x : RootComplement (none : Option V) => x.val)
      ((optionRootComplementSourceLabels V).right_inverse
        ⟨a.val, partition_fiber_ne_root _ _ a⟩))

noncomputable def oeisComponentHeaderRegions (vertices : FiniteListing V)
    (data : OeisComponentHeaderFamily V) : PartitionRegions (oeisComponentHeaderPartition data.fst.val data.snd.val) :=
  fun c =>
    let C := (oeisComponentRootLabels data.fst.val data.snd.val).backward c
    let region : StrongRootedGraph {v : V // componentOf data.fst.val v = C} (data.snd.val C) :=
      ⟨componentRelation data.fst.val C, component_relation_strong data.fst.val C,
        fun v => data.fst.property v.val, data.snd.property.1 C⟩
    transportStrongRootedGraph (oeisComponentFiberAtLabels data.fst.val data.snd.val c)
      (partitionFiberListing (optionListing vertices) (oeisComponentHeaderPartition data.fst.val data.snd.val) c)
      (Subtype.ext (congrArg (fun x : PartitionRoot (oeisComponentHeaderPartition data.fst.val data.snd.val) => x.val)
        ((oeisComponentRootLabels data.fst.val data.snd.val).right_inverse c)))
      region

theorem oeis_component_regions_edge (vertices : FiniteListing V)
    (data : OeisComponentHeaderFamily V)
    (c : PartitionRoot (oeisComponentHeaderPartition data.fst.val data.snd.val))
    (a b : PartitionFiber (oeisComponentHeaderPartition data.fst.val data.snd.val) c) :
    (oeisComponentHeaderRegions vertices data c).val a b ↔
      data.fst.val
        ((optionRootComplementSourceLabels V).backward ⟨a.val, partition_fiber_ne_root _ _ a⟩)
        ((optionRootComplementSourceLabels V).backward ⟨b.val, partition_fiber_ne_root _ _ b⟩) := Iff.rfl

def oeisComponentHeaderEdges (data : OeisComponentHeaderFamily V)
    (tail : {v : Option V // v ≠ none})
    (c : PartitionRoot (oeisComponentHeaderPartition data.fst.val data.snd.val)) : Prop :=
  data.fst.val ((optionRootComplementSourceLabels V).backward tail)
    (oeisElectionRootValue (oeisComponentHeaderPartition data.fst.val data.snd.val) c) ∧
    regionAssemblyHeaderOwner (oeisComponentHeaderPartition data.fst.val data.snd.val) tail ≠ c

theorem oeis_component_header_condensation (data : OeisComponentHeaderFamily V)
    (first second : PartitionRoot (oeisComponentHeaderPartition data.fst.val data.snd.val)) :
    headerCondensation (regionAssemblyHeaderOwner (oeisComponentHeaderPartition data.fst.val data.snd.val))
      (oeisComponentHeaderEdges data) first second ↔
      Condensation data.fst.val
        ((oeisComponentRootLabels data.fst.val data.snd.val).backward first)
        ((oeisComponentRootLabels data.fst.val data.snd.val).backward second) := by
  constructor
  · rintro ⟨tail, owner, edge, different⟩
    let a := (optionRootComplementSourceLabels V).backward tail
    let b := oeisElectionRootValue (oeisComponentHeaderPartition data.fst.val data.snd.val) second
    have ownBack : (oeisComponentRootLabels data.fst.val data.snd.val).backward
        (regionAssemblyHeaderOwner (oeisComponentHeaderPartition data.fst.val data.snd.val) tail) =
          componentOf data.fst.val a := by
      have forward : (oeisComponentRootLabels data.fst.val data.snd.val).forward (componentOf data.fst.val a) =
          regionAssemblyHeaderOwner (oeisComponentHeaderPartition data.fst.val data.snd.val) tail := by
        apply Subtype.ext
        change some (data.snd.val (componentOf data.fst.val a)).val =
          (oeisComponentHeaderPartition data.fst.val data.snd.val).owner tail.val
        rw [← congrArg Subtype.val ((optionRootComplementSourceLabels V).right_inverse tail)]
        rfl
      exact ((congrArg (oeisComponentRootLabels data.fst.val data.snd.val).backward forward).symm).trans
        ((oeisComponentRootLabels data.fst.val data.snd.val).left_inverse _)
    have same : componentOf data.fst.val a =
        (oeisComponentRootLabels data.fst.val data.snd.val).backward first := by
      have projected := congrArg (oeisComponentRootLabels data.fst.val data.snd.val).backward owner
      exact ownBack.symm.trans projected
    refine ⟨?_, a, b, same, rfl, edge⟩
    intro equal
    exact different (owner.trans (label_iso_injective
      (oeisComponentRootLabels data.fst.val data.snd.val).symm equal))
  · rintro ⟨different, a, b, firstEq, secondEq, edge⟩
    let tail := (optionRootComplementSourceLabels V).forward a
    have owner : regionAssemblyHeaderOwner (oeisComponentHeaderPartition data.fst.val data.snd.val) tail = first := by
      have same := congrArg (oeisComponentRootLabels data.fst.val data.snd.val).forward firstEq
      exact same.trans ((oeisComponentRootLabels data.fst.val data.snd.val).right_inverse _)
    have outside : componentOf data.fst.val a ≠ componentOf data.fst.val b := by
      rw [firstEq, secondEq]
      exact different
    have target := data.snd.property.2 a b edge outside
    have selected : b = oeisElectionRootValue (oeisComponentHeaderPartition data.fst.val data.snd.val) second :=
      target.trans ((congrArg (fun C => (data.snd.val C).val) secondEq).trans (by
        have fixed := second.property.2
        rw [← oeis_election_root_some] at fixed
        exact Option.some.inj fixed))
    have rewritten : data.fst.val a
        (oeisElectionRootValue (oeisComponentHeaderPartition data.fst.val data.snd.val) second) := selected ▸ edge
    refine ⟨tail, owner, rewritten, ?_⟩
    intro own
    exact different (congrArg (oeisComponentRootLabels data.fst.val data.snd.val).backward (owner.symm.trans own))

def oeisComponentAcyclicHeaderGraph (data : OeisComponentHeaderFamily V) :
    AcyclicHeaderGraph (regionAssemblyHeaderOwner (oeisComponentHeaderPartition data.fst.val data.snd.val)) :=
  ⟨oeisComponentHeaderEdges data, fun _ _ edge => edge.2, by
    intro first second edge back
    exact condensation_acyclic data.fst.val _ _ ((oeis_component_header_condensation data first second).mp edge)
      (reach_map (oeisComponentRootLabels data.fst.val data.snd.val).backward
        (fun a b e => (oeis_component_header_condensation data a b).mp e) back)⟩

abbrev OeisSourceElectionAssembly (V : Type u) :=
  Sigma (fun partition : PointedPartition (Option V) none => PartitionRegionAssembly partition)

noncomputable def oeisComponentToAcyclicAssembly (vertices : FiniteListing V)
    (data : OeisComponentHeaderFamily V) : OeisSourceElectionAssembly V :=
  ⟨oeisComponentHeaderPartition data.fst.val data.snd.val,
    oeisComponentHeaderRegions vertices data, oeisComponentAcyclicHeaderGraph data⟩

noncomputable def oeisSourceElectionToAcyclicAssembly (vertices : FiniteListing V)
    (pair : OeisSourceElectionFamily V) : OeisSourceElectionAssembly V :=
  oeisComponentToAcyclicAssembly vertices (compileOeisSourceElection vertices pair)

end ReducibleFlow.Formal

