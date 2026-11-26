module
public import ElectionAssemblyComponentLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def ElectionAssemblyEntryAt (data : ElectionSCCAssembly V) (C : Quotient data.partition)
    (h : ElectionPartitionFiber data.partition C) : Prop :=
  ∀ a b, data.cross a b → Quotient.mk data.partition b = C → b = h.val

def ElectionAssemblyNonSourceValid (data : ElectionSCCAssembly V) : Prop :=
  ∀ C, ¬ Source (BlockCross data.cross (Quotient.mk data.partition)) C →
    ∃ h : ElectionPartitionFiber data.partition C, ElectionAssemblyEntryAt data C h ∧ T1T2Collapse (data.regions C).val h

def ElectionAssemblySourcesValid (mode : ElectionMode) (data : ElectionSCCAssembly V) : Prop :=
  ∀ C, Source (BlockCross data.cross (Quotient.mk data.partition)) C → StrongElectionModeValid mode (data.regions C).val

theorem election_assembly_entry_iff (data : ElectionSCCAssembly V) (C : Component data.relation)
    (h : {v : V // componentOf data.relation v = C}) :
    ComponentEntryAt data.relation C h ↔ ElectionAssemblyEntryAt data _ ((electionAssemblyFiberIso data C).forward h) := by
  constructor
  · intro entry a b edge member
    have coreMember := (election_assembly_class_vertex data C b).mpr member
    have outside : componentOf data.relation a ≠ C := by
      intro same
      have related := (election_assembly_scc_iff data a b).mp
        (component_eq_iff.mp (same.trans coreMember.symm))
      exact data.cross_outside a b edge related
    exact entry a b (Or.inr edge) coreMember outside
  · intro entry a b edge member outside
    have unrelated : ¬ data.partition.r a b := by
      intro same
      exact outside ((component_eq_iff.mpr ((election_assembly_scc_iff data a b).mpr same)).trans member)
    exact entry a b ((election_assembly_cross_iff data a b unrelated).mp edge)
      ((election_assembly_class_vertex data C b).mp member)

theorem election_assembly_non_source_at_iff (vertices : FiniteListing V) (data : ElectionSCCAssembly V)
    (C : Component data.relation) :
    (∃ h : {v : V // componentOf data.relation v = C}, ComponentEntryAt data.relation C h ∧
      T1T2Collapse (componentRelation data.relation C) h) ↔
    ∃ h : ElectionPartitionFiber data.partition ((electionAssemblyComponentLabels data).forward C),
      ElectionAssemblyEntryAt data _ h ∧ T1T2Collapse (data.regions _).val h := by
  constructor
  · rintro ⟨h, entry, valid⟩
    exact ⟨(electionAssemblyFiberIso data C).forward h, (election_assembly_entry_iff data C h).mp entry,
      (election_assembly_fiber_collapse_iff vertices data C h).mp valid⟩
  · rintro ⟨h, entry, valid⟩
    let old := (electionAssemblyFiberIso data C).backward h
    refine ⟨old, (election_assembly_entry_iff data C old).mpr ?_,
      (election_assembly_fiber_collapse_iff vertices data C old).mpr ?_⟩
    · exact entry
    · exact valid

theorem election_assembly_non_source_iff (vertices : FiniteListing V) (data : ElectionSCCAssembly V) :
    NonSourceElectionRegions data.relation ↔ ElectionAssemblyNonSourceValid data := by
  constructor
  · intro valid D nonSource
    let C := (electionAssemblyComponentLabels data).backward D
    have oldNonSource : ¬ Source (Condensation data.relation) C := by
      intro source
      have transported := (election_assembly_source_iff data C).mp source
      change Source (BlockCross data.cross (Quotient.mk data.partition))
        ((electionAssemblyComponentLabels data).forward ((electionAssemblyComponentLabels data).backward D)) at transported
      rw [(electionAssemblyComponentLabels data).right_inverse] at transported
      exact nonSource transported
    have chosen := (election_assembly_non_source_at_iff vertices data C).mp (valid C oldNonSource)
    change ∃ h : ElectionPartitionFiber data.partition
      ((electionAssemblyComponentLabels data).forward ((electionAssemblyComponentLabels data).backward D)),
      ElectionAssemblyEntryAt data _ h ∧ T1T2Collapse (data.regions _).val h at chosen
    rw [(electionAssemblyComponentLabels data).right_inverse] at chosen
    exact chosen
  · intro valid C nonSource
    exact (election_assembly_non_source_at_iff vertices data C).mpr
      (valid _ (fun source => nonSource ((election_assembly_source_iff data C).mpr source)))

theorem finite_strong_election_mode_iso (source : FiniteListing V) (target : FiniteListing W)
    (mode : ElectionMode) {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) (strong : Strong E) :
    StrongElectionModeValid mode E ↔ StrongElectionModeValid mode F := by
  have strongTarget := graph_iso_strong iso strong
  cases mode with
  | some =>
    constructor
    · rintro ⟨h, valid⟩
      exact ⟨iso.forward h, (finite_graph_iso_collapse_iff source target iso h (strong h)).mp valid⟩
    · rintro ⟨h, valid⟩
      exact ⟨iso.backward h, (finite_graph_iso_collapse_iff target source iso.symm h (strongTarget h)).mp valid⟩
  | every =>
    constructor
    · intro all h
      have old := (finite_graph_iso_collapse_iff source target iso (iso.backward h) (strong _)).mp (all _)
      rw [iso.right_inverse] at old
      exact old
    · intro all h
      exact (finite_graph_iso_collapse_iff source target iso h (strong h)).mpr (all _)

theorem election_assembly_source_at_iff (vertices : FiniteListing V) (mode : ElectionMode)
    (data : ElectionSCCAssembly V) (C : SourceComponent data.relation) :
    SourceElectionModeValid mode data.relation C ↔
      StrongElectionModeValid mode (data.regions ((electionAssemblyComponentLabels data).forward C.val)).val :=
  finite_strong_election_mode_iso (subtypeListing vertices _) (subtypeListing vertices _) mode
    (electionAssemblyFiberIso data C.val) (component_relation_strong data.relation C.val)

theorem election_assembly_sources_iff (vertices : FiniteListing V) (mode : ElectionMode) (data : ElectionSCCAssembly V) :
    (∀ C : SourceComponent data.relation, SourceElectionModeValid mode data.relation C) ↔
      ElectionAssemblySourcesValid mode data := by
  constructor
  · intro valid D source
    let C : SourceComponent data.relation := ⟨(electionAssemblyComponentLabels data).backward D, by
      apply (election_assembly_source_iff data _).mpr
      change Source (BlockCross data.cross (Quotient.mk data.partition))
        ((electionAssemblyComponentLabels data).forward ((electionAssemblyComponentLabels data).backward D))
      rw [(electionAssemblyComponentLabels data).right_inverse]
      exact source⟩
    have chosen := (election_assembly_source_at_iff vertices mode data C).mp (valid C)
    change StrongElectionModeValid mode (data.regions
      ((electionAssemblyComponentLabels data).forward ((electionAssemblyComponentLabels data).backward D))).val at chosen
    rw [(electionAssemblyComponentLabels data).right_inverse] at chosen
    exact chosen
  · intro valid C
    exact (election_assembly_source_at_iff vertices mode data C).mpr
      (valid _ ((election_assembly_source_iff data C.val).mp C.property))

theorem election_mode_assembly_iff (vertices : FiniteListing V) (mode : ElectionMode) (data : ElectionSCCAssembly V) :
    ElectionModeValid mode data.relation ↔ ElectionAssemblyNonSourceValid data ∧ ElectionAssemblySourcesValid mode data := by
  rw [election_mode_component_iff vertices mode data.relation]
  exact and_congr (election_assembly_non_source_iff vertices data) (election_assembly_sources_iff vertices mode data)

end ReducibleFlow.Formal

