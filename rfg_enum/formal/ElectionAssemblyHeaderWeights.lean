module
public import ElectionAssemblyCounting
public import EquivariantEmptyHeaderCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev ElectionAcceptedHeader (data : ElectionSCCAssembly V) (C : Quotient data.partition) :=
  {h : ValidHeader (data.regions C).val // ElectionAssemblyEntryAt data C h.val}

noncomputable def electionAcceptedHeaderListing (vertices : FiniteListing V) (data : ElectionSCCAssembly V)
    (C : Quotient data.partition) : FiniteListing (ElectionAcceptedHeader data C) :=
  subtypeListing (validHeaderListing (subtypeListing vertices (fun v => Quotient.mk data.partition v = C))
    (data.regions C).val) _

noncomputable def ElectionAcceptedHeaderNumber (vertices : FiniteListing V) (data : ElectionSCCAssembly V)
    (C : Quotient data.partition) : Nat := finiteCardinality ⟨electionAcceptedHeaderListing vertices data C⟩

theorem election_source_entry_vacuous (data : ElectionSCCAssembly V) (C : Quotient data.partition)
    (source : Source (BlockCross data.cross (Quotient.mk data.partition)) C)
    (h : ElectionPartitionFiber data.partition C) : ElectionAssemblyEntryAt data C h := by
  intro a b edge member
  have different : Quotient.mk data.partition a ≠ C := by
    intro same
    exact data.cross_outside a b edge (Quotient.exact (same.trans member.symm))
  exact False.elim (source _ ⟨different, a, b, rfl, member, edge⟩)

theorem election_non_source_cross_exists (data : ElectionSCCAssembly V) (C : Quotient data.partition)
    (nonSource : ¬ Source (BlockCross data.cross (Quotient.mk data.partition)) C) :
    ∃ a b, data.cross a b ∧ Quotient.mk data.partition b = C := by
  by_cases found : ∃ a b, data.cross a b ∧ Quotient.mk data.partition b = C
  · exact found
  · exact False.elim (nonSource (fun D edge => by
      obtain ⟨_, a, b, _, member, cross⟩ := edge
      exact found ⟨a, b, cross, member⟩))

theorem election_non_source_entry_unique (data : ElectionSCCAssembly V) (C : Quotient data.partition)
    (nonSource : ¬ Source (BlockCross data.cross (Quotient.mk data.partition)) C)
    (first second : ElectionPartitionFiber data.partition C)
    (firstEntry : ElectionAssemblyEntryAt data C first) (secondEntry : ElectionAssemblyEntryAt data C second) : first = second := by
  obtain ⟨a, b, edge, member⟩ := election_non_source_cross_exists data C nonSource
  exact Subtype.ext ((firstEntry a b edge member).symm.trans (secondEntry a b edge member))

theorem election_source_accepted_header_count (vertices : FiniteListing V) (data : ElectionSCCAssembly V)
    (C : Quotient data.partition) (source : Source (BlockCross data.cross (Quotient.mk data.partition)) C) :
    ElectionAcceptedHeaderNumber vertices data C =
      ValidHeaderNumber (subtypeListing vertices (fun v => Quotient.mk data.partition v = C)) (data.regions C).val :=
  cardinality_bijection _ _ Subtype.val (fun h => ⟨h, election_source_entry_vacuous data C source h.val⟩)
    (fun _ => Subtype.ext rfl) (fun _ => rfl)

theorem election_non_source_accepted_header_count (vertices : FiniteListing V) (data : ElectionSCCAssembly V)
    (C : Quotient data.partition) (nonSource : ¬ Source (BlockCross data.cross (Quotient.mk data.partition)) C) :
    ElectionAcceptedHeaderNumber vertices data C =
      if ∃ h : ElectionPartitionFiber data.partition C,
        ElectionAssemblyEntryAt data C h ∧ T1T2Collapse (data.regions C).val h then 1 else 0 := by
  by_cases found : ∃ h : ElectionPartitionFiber data.partition C,
      ElectionAssemblyEntryAt data C h ∧ T1T2Collapse (data.regions C).val h
  · rw [if_pos found]
    obtain ⟨h, entry, valid⟩ := found
    let point : ElectionAcceptedHeader data C := ⟨⟨h, valid⟩, entry⟩
    exact finite_listing_unique_cardinality (electionAcceptedHeaderListing vertices data C) point (fun other =>
      Subtype.ext (Subtype.ext (election_non_source_entry_unique data C nonSource other.val.val h other.property entry)))
  · rw [if_neg found]
    exact cardinality_empty _ (fun h => found ⟨h.val.val, h.property, h.val.property⟩)

def ElectionAssemblyCellValid (mode : ElectionMode) (data : ElectionSCCAssembly V) (C : Quotient data.partition) : Prop :=
  if Source (BlockCross data.cross (Quotient.mk data.partition)) C then StrongElectionModeValid mode (data.regions C).val
  else ∃ h : ElectionPartitionFiber data.partition C, ElectionAssemblyEntryAt data C h ∧ T1T2Collapse (data.regions C).val h

theorem election_assembly_cells_valid_iff (mode : ElectionMode) (data : ElectionSCCAssembly V) :
    (∀ C, ElectionAssemblyCellValid mode data C) ↔ ElectionAssemblyNonSourceValid data ∧ ElectionAssemblySourcesValid mode data := by
  constructor
  · intro all
    constructor
    · intro C nonSource
      have chosen := all C
      unfold ElectionAssemblyCellValid at chosen
      rw [if_neg nonSource] at chosen
      exact chosen
    · intro C source
      have chosen := all C
      unfold ElectionAssemblyCellValid at chosen
      rw [if_pos source] at chosen
      exact chosen
  · rintro ⟨nonSources, sources⟩ C
    unfold ElectionAssemblyCellValid
    by_cases source : Source (BlockCross data.cross (Quotient.mk data.partition)) C
    · exact (if_pos source).symm ▸ sources C source
    · exact (if_neg source).symm ▸ nonSources C source

noncomputable def electionAssemblySourceCorrection (vertices : FiniteListing V) (mode : ElectionMode)
    (data : ElectionSCCAssembly V) (C : Quotient data.partition) : Int :=
  if Source (BlockCross data.cross (Quotient.mk data.partition)) C then
    strongElectionCorrection (subtypeListing vertices (fun v => Quotient.mk data.partition v = C)) mode (data.regions C)
  else 0

theorem election_assembly_cell_weight (vertices : FiniteListing V) (mode : ElectionMode)
    (data : ElectionSCCAssembly V) (C : Quotient data.partition) :
    (ElectionAcceptedHeaderNumber vertices data C : Int) + electionAssemblySourceCorrection vertices mode data C =
      if ElectionAssemblyCellValid mode data C then 1 else 0 := by
  unfold electionAssemblySourceCorrection ElectionAssemblyCellValid
  by_cases source : Source (BlockCross data.cross (Quotient.mk data.partition)) C
  · rw [if_pos source, if_pos source, election_source_accepted_header_count vertices data C source]
    exact (strong_election_pointwise_split
      (subtypeListing vertices (fun v => Quotient.mk data.partition v = C)) mode (data.regions C)).symm
  · rw [if_neg source, if_neg source, Int.add_zero,
      election_non_source_accepted_header_count vertices data C source]
    split <;> rfl

end ReducibleFlow.Formal

