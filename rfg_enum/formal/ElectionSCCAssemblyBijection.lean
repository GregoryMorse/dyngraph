module
public import ElectionSCCAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def canonicalElectionSCCAssembly (E : V → V → Prop) (loopless : Loopless E) : ElectionSCCAssembly V where
  partition := sccSetoid E
  regions C := ⟨componentRelation E C, component_relation_strong E C, fun v => loopless v.val⟩
  cross a b := E a b ∧ ¬ SameSCC E a b
  cross_outside _ _ edge := edge.2
  cross_acyclic := by
    have included : ∀ C D, BlockCross (fun a b => E a b ∧ ¬ SameSCC E a b) (componentOf E) C D →
        Condensation E C D := by
      rintro C D ⟨different, a, b, aMember, bMember, edge⟩
      exact ⟨different, a, b, aMember, bMember, edge.1⟩
    intro C D edge back
    exact condensation_acyclic E C D (included C D edge) (reach_mono included back)

theorem canonical_election_assembly_relation (E : V → V → Prop) (loopless : Loopless E) :
    (canonicalElectionSCCAssembly E loopless).relation = E := by
  funext a b
  apply propext
  constructor
  · intro edge
    rcases edge with localEdge | crossEdge
    · obtain ⟨C, x, y, first, second, xy⟩ := localEdge
      exact first ▸ second ▸ xy
    · exact crossEdge.1
  · intro edge
    by_cases same : SameSCC E a b
    · let C := componentOf E a
      let x : ElectionPartitionFiber (sccSetoid E) C := ⟨a, rfl⟩
      let y : ElectionPartitionFiber (sccSetoid E) C := ⟨b, (component_eq_iff.mpr same).symm⟩
      exact Or.inl ⟨C, x, y, rfl, rfl, edge⟩
    · exact Or.inr ⟨edge, same⟩

theorem election_assembly_relation_injective (first second : ElectionSCCAssembly V)
    (same : first.relation = second.relation) : first = second := by
  have partitionSame : first.partition = second.partition :=
    (election_assembly_canonical_partition first).symm.trans
      ((congrArg sccSetoid same).trans (election_assembly_canonical_partition second))
  obtain ⟨firstPartition, firstRegions, firstCross, firstOutside, firstAcyclic⟩ := first
  obtain ⟨secondPartition, secondRegions, secondCross, secondOutside, secondAcyclic⟩ := second
  dsimp only at partitionSame
  subst secondPartition
  have regionsSame : firstRegions = secondRegions := by
    funext C
    apply Subtype.ext
    funext a b
    apply propext
    have firstLocal := election_assembly_local_iff
      (ElectionSCCAssembly.mk firstPartition firstRegions firstCross firstOutside firstAcyclic) C a b
    have secondLocal := election_assembly_local_iff
      (ElectionSCCAssembly.mk firstPartition secondRegions secondCross secondOutside secondAcyclic) C a b
    exact firstLocal.symm.trans ((congrArg (fun relation => relation a.val b.val) same) ▸ secondLocal)
  have crossSame : firstCross = secondCross := by
    funext a b
    apply propext
    by_cases related : firstPartition.r a b
    · exact ⟨fun edge => False.elim (firstOutside a b edge related),
        fun edge => False.elim (secondOutside a b edge related)⟩
    · have firstCrossIff := election_assembly_cross_iff
        (ElectionSCCAssembly.mk firstPartition firstRegions firstCross firstOutside firstAcyclic) a b related
      have secondCrossIff := election_assembly_cross_iff
        (ElectionSCCAssembly.mk firstPartition secondRegions secondCross secondOutside secondAcyclic) a b related
      exact firstCrossIff.symm.trans ((congrArg (fun relation => relation a b) same) ▸ secondCrossIff)
  subst secondRegions
  subst secondCross
  rfl

theorem canonical_election_assembly_roundtrip (data : ElectionSCCAssembly V) :
    canonicalElectionSCCAssembly data.relation (election_assembly_loopless data) = data :=
  election_assembly_relation_injective _ data (canonical_election_assembly_relation data.relation _)

abbrev ElectionUnderlyingGraph (V : Type u) := {E : V → V → Prop // Loopless E}

def electionAssemblyUnderlying (data : ElectionSCCAssembly V) : ElectionUnderlyingGraph V :=
  ⟨data.relation, election_assembly_loopless data⟩

def electionUnderlyingAssembly (graph : ElectionUnderlyingGraph V) : ElectionSCCAssembly V :=
  canonicalElectionSCCAssembly graph.val graph.property

def electionUnderlyingAssemblyLabels (V : Type u) : LabelIso (ElectionUnderlyingGraph V) (ElectionSCCAssembly V) where
  forward := electionUnderlyingAssembly
  backward := electionAssemblyUnderlying
  left_inverse graph := Subtype.ext (canonical_election_assembly_relation graph.val graph.property)
  right_inverse := canonical_election_assembly_roundtrip

end ReducibleFlow.Formal

