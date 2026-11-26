module
public import OeisSourceElectionAssemblyRelations

@[expose] public section

/-! Recover the actual SCC headers from every independent D assembly.
No validity or evaluator premise is assumed about the reconstructed graph. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def oeisElectionAssemblyComponentRoot (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) :
    Component (oeisElectionAssemblyRelation vertices data) → PartitionRoot data.fst :=
  Quotient.lift (fun a => partitionBlock data.fst (some a) (by intro impossible; cases impossible))
    (fun a b same => Subtype.ext ((oeis_election_assembly_scc_iff vertices data a b).mp same))

theorem oeis_election_assembly_component_at (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) (a : V) :
    (oeisElectionAssemblyComponentRoot vertices data (componentOf (oeisElectionAssemblyRelation vertices data) a)).val =
      data.fst.owner (some a) := rfl

def oeisElectionAssemblyComponentLabels (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) :
    LabelIso (Component (oeisElectionAssemblyRelation vertices data)) (PartitionRoot data.fst) where
  forward := oeisElectionAssemblyComponentRoot vertices data
  backward c := componentOf (oeisElectionAssemblyRelation vertices data) (oeisElectionRootValue data.fst c)
  left_inverse C := by
    induction C using Quotient.inductionOn with
    | h a =>
      apply component_eq_iff.mpr
      apply (oeis_election_assembly_scc_iff vertices data _ a).mpr
      rw [oeis_election_root_some]
      exact data.fst.idempotent (some a)
  right_inverse c := by
    apply Subtype.ext
    change data.fst.owner (some (oeisElectionRootValue data.fst c)) = c.val
    rw [oeis_election_root_some]
    exact c.property.2

def oeisElectionAssemblyHeader (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) : ComponentHeaderAssignment (oeisElectionAssemblyRelation vertices data) :=
  fun C => ⟨oeisElectionRootValue data.fst ((oeisElectionAssemblyComponentLabels vertices data).forward C),
    (oeisElectionAssemblyComponentLabels vertices data).left_inverse C⟩

def oeisElectionAssemblyFiberIso (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) (C : Component (oeisElectionAssemblyRelation vertices data)) :
    GraphIso (componentRelation (oeisElectionAssemblyRelation vertices data) C)
      (data.snd.fst ((oeisElectionAssemblyComponentLabels vertices data).forward C)).val where
  forward a := ⟨some a.val,
    congrArg (fun D => (oeisElectionAssemblyComponentLabels vertices data).forward D |>.val) a.property⟩
  backward a :=
    let v := (optionRootComplementSourceLabels V).backward ⟨a.val, partition_fiber_ne_root _ _ a⟩
    have someV : some v = a.val :=
      congrArg Subtype.val ((optionRootComplementSourceLabels V).right_inverse
        ⟨a.val, partition_fiber_ne_root _ _ a⟩)
    have block : (oeisElectionAssemblyComponentLabels vertices data).forward
        (componentOf (oeisElectionAssemblyRelation vertices data) v) =
          (oeisElectionAssemblyComponentLabels vertices data).forward C := by
      apply Subtype.ext
      change data.fst.owner (some v) = ((oeisElectionAssemblyComponentLabels vertices data).forward C).val
      rw [someV]
      exact a.property
    ⟨v, label_iso_injective (oeisElectionAssemblyComponentLabels vertices data) block⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse a := Subtype.ext
    (congrArg (fun x : RootComplement (none : Option V) => x.val)
      ((optionRootComplementSourceLabels V).right_inverse ⟨a.val, partition_fiber_ne_root _ _ a⟩))
  edge_iff a b := source_pool_assembly_local_iff data.fst data.snd.fst
    (oeisSourceElectionAssemblyPool vertices data).val
    ((oeisElectionAssemblyComponentLabels vertices data).forward C)
    ⟨some a.val, congrArg (fun D => (oeisElectionAssemblyComponentLabels vertices data).forward D |>.val) a.property⟩
    ⟨some b.val, congrArg (fun D => (oeisElectionAssemblyComponentLabels vertices data).forward D |>.val) b.property⟩

theorem oeis_election_assembly_header_collapse (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) (C : Component (oeisElectionAssemblyRelation vertices data)) :
    T1T2Collapse (componentRelation (oeisElectionAssemblyRelation vertices data) C)
      (oeisElectionAssemblyHeader vertices data C) := by
  let iso := oeisElectionAssemblyFiberIso vertices data C
  have root : iso.forward (oeisElectionAssemblyHeader vertices data C) =
      partitionFiberRoot data.fst ((oeisElectionAssemblyComponentLabels vertices data).forward C) :=
    Subtype.ext (oeis_election_root_some data.fst _)
  apply (finite_graph_iso_collapse_iff
    (subtypeListing vertices (fun v => componentOf (oeisElectionAssemblyRelation vertices data) v = C))
    (partitionFiberListing (optionListing vertices) data.fst ((oeisElectionAssemblyComponentLabels vertices data).forward C))
    iso (oeisElectionAssemblyHeader vertices data C)
    (component_relation_strong _ _ (oeisElectionAssemblyHeader vertices data C))).mpr
  exact root.symm ▸ (data.snd.fst ((oeisElectionAssemblyComponentLabels vertices data).forward C)).property.2.2

theorem oeis_election_assembly_cross_header (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) (a b : V)
    (edge : oeisElectionAssemblyRelation vertices data a b)
    (different : componentOf (oeisElectionAssemblyRelation vertices data) a ≠
      componentOf (oeisElectionAssemblyRelation vertices data) b) :
    b = (oeisElectionAssemblyHeader vertices data (componentOf (oeisElectionAssemblyRelation vertices data) b)).val := by
  have outside : sourcePoolAssemblyLabel data.fst (some a) ≠ sourcePoolAssemblyLabel data.fst (some b) := by
    intro same
    exact different (component_eq_iff.mpr ((oeis_election_assembly_scc_iff vertices data a b).mpr
      ((source_pool_assembly_labels_equal_iff data.fst _ _).mp same)))
  have selected := source_pool_assembly_cross_targets_header data.fst data.snd.fst
    (oeisSourceElectionAssemblyPool vertices data).val edge outside
  rw [source_pool_assembly_header_label] at selected
  apply Option.some.inj
  exact selected.trans (oeis_election_root_some data.fst
    ((oeisElectionAssemblyComponentLabels vertices data).forward
      (componentOf (oeisElectionAssemblyRelation vertices data) b))).symm

def oeisAcyclicAssemblyToComponent (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) : OeisComponentHeaderFamily V :=
  ⟨⟨oeisElectionAssemblyRelation vertices data, oeis_election_assembly_loopless vertices data⟩,
    oeisElectionAssemblyHeader vertices data, oeis_election_assembly_header_collapse vertices data,
    oeis_election_assembly_cross_header vertices data⟩

def oeisAcyclicAssemblyToSourceElection (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) : OeisSourceElectionFamily V :=
  extractOeisSourceElection vertices (oeisAcyclicAssemblyToComponent vertices data)

theorem oeis_election_assembly_owner_recovered (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) :
    oeisComponentHeaderPartition (oeisAcyclicAssemblyToComponent vertices data).fst.val
      (oeisAcyclicAssemblyToComponent vertices data).snd.val = data.fst := by
  apply pointed_partition_ext
  funext v
  cases v with
  | none => exact data.fst.root.symm
  | some a =>
    exact oeis_election_root_some data.fst
      ((oeisElectionAssemblyComponentLabels vertices data).forward
        (componentOf (oeisElectionAssemblyRelation vertices data) a))

end ReducibleFlow.Formal

