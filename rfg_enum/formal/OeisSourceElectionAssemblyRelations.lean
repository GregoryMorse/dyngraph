module
public import OeisSourceElectionAssemblyExtraction

@[expose] public section

/-! Every acyclic pointed-region assembly supplies its actual real graph.
The virtual root feeds precisely its source blocks. Real paths, SCCs and
all extracted graph edges are preserved at arbitrary finite orders. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def oeisSourceElectionAssemblyPool (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) :
    ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner data.fst) :=
  ⟨⟨data.snd.snd, fun _ c => Source (headerCondensation (regionAssemblyHeaderOwner data.fst) data.snd.snd.val) c⟩,
    fun c => by
      obtain ⟨source, isSource, path⟩ := finite_acyclic_source_reaches
        (partitionRootListing (optionListing vertices) data.fst) data.snd.snd.property.2 c
      exact ⟨(), source, isSource, path⟩⟩

noncomputable def oeisElectionAssemblyCore (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) : RootSourceCore (Option V) none :=
  sourcePoolAssemblyToCore (optionListing vertices) data.fst data.snd.fst
    (oeisSourceElectionAssemblyPool vertices data)

def oeisElectionAssemblyRelation (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) (a b : V) : Prop :=
  (oeisElectionAssemblyCore vertices data).val (some a) (some b)

theorem oeis_election_assembly_loopless (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) : Loopless (oeisElectionAssemblyRelation vertices data) :=
  fun v => (oeisElectionAssemblyCore vertices data).property.2.1 (some v)

theorem oeis_election_assembly_real_path (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) (a : V) (target : Option V)
    (path : Reach (oeisElectionAssemblyCore vertices data).val (some a) target) :
    ∃ b, target = some b ∧ Reach (oeisElectionAssemblyRelation vertices data) a b := by
  induction path with
  | refl => exact ⟨a, rfl, Reach.refl⟩
  | @tail previous target _ edge ih =>
    obtain ⟨b, same, real⟩ := ih
    subst previous
    cases target with
    | none => exact False.elim ((oeisElectionAssemblyCore vertices data).property.2.2.1 (some b) edge)
    | some c => exact ⟨c, rfl, Reach.tail real edge⟩

theorem oeis_election_assembly_real_reach_iff (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) (a b : V) :
    Reach (oeisElectionAssemblyRelation vertices data) a b ↔
      Reach (oeisElectionAssemblyCore vertices data).val (some a) (some b) := by
  constructor
  · exact reach_map some (fun _ _ edge => edge)
  · intro path
    obtain ⟨c, same, real⟩ := oeis_election_assembly_real_path vertices data a (some b) path
    exact (Option.some.inj same).symm ▸ real

theorem oeis_election_assembly_scc_iff (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) (a b : V) :
    SameSCC (oeisElectionAssemblyRelation vertices data) a b ↔
      data.fst.owner (some a) = data.fst.owner (some b) :=
  (show SameSCC (oeisElectionAssemblyRelation vertices data) a b ↔
    SameSCC (oeisElectionAssemblyCore vertices data).val (some a) (some b) from
    ⟨fun same => ⟨(oeis_election_assembly_real_reach_iff vertices data a b).mp same.1,
      (oeis_election_assembly_real_reach_iff vertices data b a).mp same.2⟩,
     fun same => ⟨(oeis_election_assembly_real_reach_iff vertices data a b).mpr same.1,
      (oeis_election_assembly_real_reach_iff vertices data b a).mpr same.2⟩⟩).trans
    (source_pool_assembly_actual_scc_iff (optionListing vertices) data.fst data.snd.fst
      (oeisSourceElectionAssemblyPool vertices data) (some a) (some b))

theorem oeis_component_assembly_relation (vertices : FiniteListing V)
    (data : OeisComponentHeaderFamily V) :
    oeisElectionAssemblyRelation vertices (oeisComponentToAcyclicAssembly vertices data) = data.fst.val := by
  funext a b
  apply propext
  constructor
  · intro edge
    rcases edge with ⟨impossible, _⟩ | ⟨c, first, second, aEq, bEq, localEdge⟩ |
      ⟨tail, c, aEq, bEq, cross⟩
    · cases impossible
    · have someFirst := congrArg Subtype.val ((optionRootComplementSourceLabels V).right_inverse
        ⟨first.val, partition_fiber_ne_root _ _ first⟩)
      have someSecond := congrArg Subtype.val ((optionRootComplementSourceLabels V).right_inverse
        ⟨second.val, partition_fiber_ne_root _ _ second⟩)
      have edge := (oeis_component_regions_edge vertices data c first second).mp localEdge
      exact (Option.some.inj (someFirst.trans aEq.symm)).symm ▸
        (Option.some.inj (someSecond.trans bEq.symm)).symm ▸ edge
    · have someTail := congrArg Subtype.val ((optionRootComplementSourceLabels V).right_inverse tail)
      have someHead := oeis_election_root_some (oeisComponentHeaderPartition data.fst.val data.snd.val) c
      exact (Option.some.inj (someTail.trans aEq.symm)).symm ▸
        (Option.some.inj (someHead.trans bEq.symm)).symm ▸ cross.1
  · intro edge
    by_cases same : componentOf data.fst.val a = componentOf data.fst.val b
    · let C := componentOf data.fst.val b
      let c := (oeisComponentRootLabels data.fst.val data.snd.val).forward C
      let first := (oeisComponentFiberLabels data.fst.val data.snd.val C).forward ⟨a, same⟩
      let second := (oeisComponentFiberLabels data.fst.val data.snd.val C).forward ⟨b, rfl⟩
      exact Or.inr (Or.inl ⟨c, first, second, rfl, rfl,
        (oeis_component_regions_edge vertices data c first second).mpr edge⟩)
    · let c := (oeisComponentRootLabels data.fst.val data.snd.val).forward (componentOf data.fst.val b)
      let tail := (optionRootComplementSourceLabels V).forward a
      have selected := data.snd.property.2 a b edge same
      refine Or.inr (Or.inr ⟨tail, c, rfl, congrArg some selected, ?_, ?_⟩)
      · change data.fst.val a (data.snd.val (componentOf data.fst.val b)).val
        exact (congrArg (data.fst.val a) selected).mp edge
      · intro own
        have projected := congrArg (oeisComponentRootLabels data.fst.val data.snd.val).backward own
        exact same (((oeisComponentRootLabels data.fst.val data.snd.val).left_inverse _).symm.trans
          (projected.trans ((oeisComponentRootLabels data.fst.val data.snd.val).left_inverse _)))

theorem oeis_source_election_assembly_graph_exact (vertices : FiniteListing V)
    (pair : OeisSourceElectionFamily V) :
    oeisElectionAssemblyRelation vertices (oeisSourceElectionToAcyclicAssembly vertices pair) = pair.fst.val :=
  oeis_component_assembly_relation vertices (compileOeisSourceElection vertices pair)

end ReducibleFlow.Formal

