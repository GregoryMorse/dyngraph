module
public import OeisSourceElectionAssemblyRecovery

@[expose] public section

/-! Whole inverse maps for the published graph/election family and the
independent acyclic pointed-region assembly. No finite prefix is selected. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem oeis_component_header_family_ext {first second : OeisComponentHeaderFamily V}
    (graphs : first.fst.val = second.fst.val)
    (owners : (oeisComponentHeaderPartition first.fst.val first.snd.val).owner =
      (oeisComponentHeaderPartition second.fst.val second.snd.val).owner) : first = second := by
  rcases first with ⟨⟨E, looplessE⟩, ⟨header, valid⟩⟩
  rcases second with ⟨⟨F, looplessF⟩, ⟨other, otherValid⟩⟩
  change E = F at graphs
  subst F
  have same : header = other := by
    funext C
    obtain ⟨v, member⟩ := component_representative E C
    have atV := congrFun owners (some v)
    change some (header (componentOf E v)).val = some (other (componentOf E v)).val at atV
    rw [member] at atV
    exact Subtype.ext (Option.some.inj atV)
  subst other
  rfl

theorem oeis_component_assembly_component_roundtrip (vertices : FiniteListing V)
    (data : OeisComponentHeaderFamily V) :
    oeisAcyclicAssemblyToComponent vertices (oeisComponentToAcyclicAssembly vertices data) = data :=
  oeis_component_header_family_ext (oeis_component_assembly_relation vertices data)
    (congrArg PointedPartition.owner
      (oeis_election_assembly_owner_recovered vertices (oeisComponentToAcyclicAssembly vertices data)))

theorem oeis_election_assembly_same_partition_ext (vertices : FiniteListing V)
    (partition : PointedPartition (Option V) none)
    (first second : PartitionRegionAssembly partition)
    (graphs : oeisElectionAssemblyRelation vertices ⟨partition, first⟩ =
      oeisElectionAssemblyRelation vertices ⟨partition, second⟩) : first = second := by
  have real : ∀ a b : {v : Option V // v ≠ none},
      sourcePoolAssemblyRelation partition first.fst (oeisSourceElectionAssemblyPool vertices ⟨partition, first⟩).val
        a.val b.val ↔
      sourcePoolAssemblyRelation partition second.fst (oeisSourceElectionAssemblyPool vertices ⟨partition, second⟩).val
        a.val b.val := by
    intro a b
    have atValues := congrFun (congrFun graphs ((optionRootComplementSourceLabels V).backward a))
      ((optionRootComplementSourceLabels V).backward b)
    change sourcePoolAssemblyRelation partition first.fst (oeisSourceElectionAssemblyPool vertices ⟨partition, first⟩).val
        (some ((optionRootComplementSourceLabels V).backward a))
        (some ((optionRootComplementSourceLabels V).backward b)) =
      sourcePoolAssemblyRelation partition second.fst (oeisSourceElectionAssemblyPool vertices ⟨partition, second⟩).val
        (some ((optionRootComplementSourceLabels V).backward a))
        (some ((optionRootComplementSourceLabels V).backward b)) at atValues
    have firstValue : some ((optionRootComplementSourceLabels V).backward a) = a.val :=
      congrArg Subtype.val ((optionRootComplementSourceLabels V).right_inverse a)
    have secondValue : some ((optionRootComplementSourceLabels V).backward b) = b.val :=
      congrArg Subtype.val ((optionRootComplementSourceLabels V).right_inverse b)
    rw [firstValue, secondValue] at atValues
    exact Iff.of_eq atValues
  apply Prod.ext
  · funext c
    apply Subtype.ext
    funext a b
    apply propext
    exact (source_pool_assembly_local_iff partition first.fst
      (oeisSourceElectionAssemblyPool vertices ⟨partition, first⟩).val c a b).symm.trans
      ((real ⟨a.val, partition_fiber_ne_root partition c a⟩
        ⟨b.val, partition_fiber_ne_root partition c b⟩).trans
        (source_pool_assembly_local_iff partition second.fst
          (oeisSourceElectionAssemblyPool vertices ⟨partition, second⟩).val c a b))
  · apply Subtype.ext
    funext tail c
    apply propext
    by_cases own : regionAssemblyHeaderOwner partition tail = c
    · exact ⟨fun edge => False.elim (first.snd.property.1 tail c edge own),
        fun edge => False.elim (second.snd.property.1 tail c edge own)⟩
    · exact (source_pool_assembly_cross_edge_iff partition first.fst
        (oeisSourceElectionAssemblyPool vertices ⟨partition, first⟩).val tail c own).symm.trans
        ((real tail ⟨c.val, c.property.1⟩).trans
          (source_pool_assembly_cross_edge_iff partition second.fst
            (oeisSourceElectionAssemblyPool vertices ⟨partition, second⟩).val tail c own))

theorem oeis_component_assembly_assembly_roundtrip (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) :
    oeisComponentToAcyclicAssembly vertices (oeisAcyclicAssemblyToComponent vertices data) = data := by
  have partition := oeis_election_assembly_owner_recovered vertices data
  have graphs := oeis_component_assembly_relation vertices (oeisAcyclicAssemblyToComponent vertices data)
  generalize compiled : oeisComponentToAcyclicAssembly vertices (oeisAcyclicAssemblyToComponent vertices data) = result at graphs
  have same : result.fst = data.fst := by rw [← compiled]; exact partition
  rcases data with ⟨p, first⟩
  rcases result with ⟨q, second⟩
  change q = p at same
  subst q
  exact congrArg (fun value => (⟨p, value⟩ : OeisSourceElectionAssembly V))
    (oeis_election_assembly_same_partition_ext vertices p second first graphs)

theorem oeis_source_election_assembly_pair_roundtrip (vertices : FiniteListing V)
    (pair : OeisSourceElectionFamily V) :
    oeisAcyclicAssemblyToSourceElection vertices (oeisSourceElectionToAcyclicAssembly vertices pair) = pair := by
  unfold oeisAcyclicAssemblyToSourceElection oeisSourceElectionToAcyclicAssembly
  rw [oeis_component_assembly_component_roundtrip, oeis_source_election_extract_compile]

theorem oeis_source_election_pair_assembly_roundtrip (vertices : FiniteListing V)
    (data : OeisSourceElectionAssembly V) :
    oeisSourceElectionToAcyclicAssembly vertices (oeisAcyclicAssemblyToSourceElection vertices data) = data := by
  unfold oeisSourceElectionToAcyclicAssembly oeisAcyclicAssemblyToSourceElection
  rw [oeis_source_election_compile_extract, oeis_component_assembly_assembly_roundtrip]

noncomputable def oeisSourceElectionAssemblyListing (vertices : FiniteListing V) :
    FiniteListing (OeisSourceElectionAssembly V) :=
  sigmaListing (pointedPartitionListing (optionListing vertices) none)
    (partitionRegionAssemblyListing (optionListing vertices))

theorem oeis_source_election_acyclic_assembly_count (vertices : FiniteListing V) :
    finiteCardinality ⟨oeisSourceElectionListing vertices⟩ =
      finiteCardinality ⟨oeisSourceElectionAssemblyListing vertices⟩ :=
  cardinality_bijection _ _ (oeisSourceElectionToAcyclicAssembly vertices) (oeisAcyclicAssemblyToSourceElection vertices)
    (oeis_source_election_assembly_pair_roundtrip vertices) (oeis_source_election_pair_assembly_roundtrip vertices)

end ReducibleFlow.Formal

