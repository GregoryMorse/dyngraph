module
public import ElectionHeaderAssignments

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def ComponentEntryAt (E : V → V → Prop) (C : Component E) (h : {v : V // componentOf E v = C}) : Prop :=
  ∀ a b, E a b → componentOf E b = C → componentOf E a ≠ C → b = h.val

def NonSourceElectionRegions (E : V → V → Prop) : Prop :=
  ∀ C : Component E, ¬ Source (Condensation E) C →
    ∃ h : {v : V // componentOf E v = C}, ComponentEntryAt E C h ∧ T1T2Collapse (componentRelation E C) h

def ValidSourceElection (E : V → V → Prop) (election : HeaderElection E) : Prop :=
  ∀ C : SourceComponent E, T1T2Collapse (componentRelation E C.val) (election C)

theorem non_source_component_has_entry (E : V → V → Prop) (C : Component E)
    (nonSource : ¬ Source (Condensation E) C) :
    ∃ a b, componentOf E a ≠ C ∧ componentOf E b = C ∧ E a b := by
  by_cases found : ∃ a b, componentOf E a ≠ C ∧ componentOf E b = C ∧ E a b
  · exact found
  · exact False.elim (nonSource ((source_component_no_entry E C).mpr (by
      intro a b member outside edge
      exact found ⟨a, b, outside, member, edge⟩)))

theorem non_source_entry_header_unique (E : V → V → Prop) (C : Component E)
    (nonSource : ¬ Source (Condensation E) C) (first second : {v : V // componentOf E v = C})
    (left : ComponentEntryAt E C first) (right : ComponentEntryAt E C second) : first = second := by
  obtain ⟨a, b, outside, member, edge⟩ := non_source_component_has_entry E C nonSource
  exact Subtype.ext ((left a b edge member outside).symm.trans (right a b edge member outside))

theorem election_headers_component_conditions (E : V → V → Prop) (election : HeaderElection E)
    (header : ComponentHeaderAssignment E) (conditions : ElectionHeaderConditions E election header) :
    NonSourceElectionRegions E ∧ ValidSourceElection E election := by
  constructor
  · intro C _
    refine ⟨header C, ?_, conditions.collapse C⟩
    intro a b edge member outside
    have target := conditions.real_entry a b edge (fun same => outside (same.trans member))
    exact target.trans (congrArg (fun C => (header C).val) member)
  · intro C
    have same : header C.val = election C := Subtype.ext (conditions.elected C)
    exact same ▸ conditions.collapse C.val

theorem election_component_conditions_supply_headers (E : V → V → Prop) (election : HeaderElection E)
    (nonSource : NonSourceElectionRegions E) (valid : ValidSourceElection E election) :
    ∃ header : ComponentHeaderAssignment E, ElectionHeaderConditions E election header := by
  let header : ComponentHeaderAssignment E := fun C =>
    if source : Source (Condensation E) C then election ⟨C, source⟩ else Classical.choose (nonSource C source)
  refine ⟨header, ?_, ?_, ?_⟩
  · intro C
    by_cases source : Source (Condensation E) C
    · dsimp only [header]
      rw [dif_pos source]
      exact valid ⟨C, source⟩
    · dsimp only [header]
      rw [dif_neg source]
      exact (Classical.choose_spec (nonSource C source)).2
  · intro a b edge different
    have nonTarget : ¬ Source (Condensation E) (componentOf E b) := fun source =>
      source (componentOf E a) ⟨different, a, b, rfl, rfl, edge⟩
    dsimp only [header]
    rw [dif_neg nonTarget]
    exact (Classical.choose_spec (nonSource (componentOf E b) nonTarget)).1 a b edge rfl different
  · intro C
    dsimp only [header]
    rw [dif_pos C.property]

/-- Exactly the election-independent non-source condition and one local
validity condition for each elected source header. -/
theorem election_structure_iff (vertices : FiniteListing V) (E : V → V → Prop) (election : HeaderElection E) :
    T1T2Collapse (electionRelation E election) none ↔
      NonSourceElectionRegions E ∧ ValidSourceElection E election :=
  (election_reducible_iff_headers vertices E election).trans
    ⟨fun ⟨header, conditions⟩ => election_headers_component_conditions E election header conditions,
      fun ⟨nonSource, valid⟩ => election_component_conditions_supply_headers E election nonSource valid⟩

def SomeElectionReducible (E : V → V → Prop) : Prop :=
  ∃ election : HeaderElection E, T1T2Collapse (electionRelation E election) none

def EveryElectionReducible (E : V → V → Prop) : Prop :=
  ∀ election : HeaderElection E, T1T2Collapse (electionRelation E election) none

theorem some_election_component_iff (vertices : FiniteListing V) (E : V → V → Prop) :
    SomeElectionReducible E ↔ NonSourceElectionRegions E ∧
      ∀ C : SourceComponent E, ∃ h : {v : V // componentOf E v = C.val}, T1T2Collapse (componentRelation E C.val) h := by
  constructor
  · rintro ⟨election, collapse⟩
    have conditions := (election_structure_iff vertices E election).mp collapse
    exact ⟨conditions.1, fun C => ⟨election C, conditions.2 C⟩⟩
  · rintro ⟨nonSource, sources⟩
    let election : HeaderElection E := fun C => Classical.choose (sources C)
    exact ⟨election, (election_structure_iff vertices E election).mpr
      ⟨nonSource, fun C => Classical.choose_spec (sources C)⟩⟩

noncomputable def replaceElectionHeader (E : V → V → Prop) (election : HeaderElection E)
    (C : SourceComponent E) (h : {v : V // componentOf E v = C.val}) : HeaderElection E :=
  fun D => if same : D = C then ⟨h.val, h.property.trans (congrArg Subtype.val same).symm⟩ else election D

theorem replace_election_header_at (E : V → V → Prop) (election : HeaderElection E)
    (C : SourceComponent E) (h : {v : V // componentOf E v = C.val}) :
    replaceElectionHeader E election C h C = h := by
  unfold replaceElectionHeader
  rw [dif_pos rfl]

theorem every_election_component_iff (vertices : FiniteListing V) (E : V → V → Prop) :
    EveryElectionReducible E ↔ NonSourceElectionRegions E ∧
      ∀ (C : SourceComponent E) (h : {v : V // componentOf E v = C.val}), T1T2Collapse (componentRelation E C.val) h := by
  constructor
  · intro all
    refine ⟨((election_structure_iff vertices E (canonicalHeaderElection E)).mp (all (canonicalHeaderElection E))).1, ?_⟩
    intro C h
    have conditions := (election_structure_iff vertices E (replaceElectionHeader E (canonicalHeaderElection E) C h)).mp
      (all (replaceElectionHeader E (canonicalHeaderElection E) C h))
    have chosenValidity := conditions.2 C
    rw [replace_election_header_at] at chosenValidity
    exact chosenValidity
  · rintro ⟨nonSource, sources⟩ election
    exact (election_structure_iff vertices E election).mpr ⟨nonSource, fun C => sources C (election C)⟩

theorem valid_elections_independent (vertices : FiniteListing V) (E : V → V → Prop)
    (nonSource : NonSourceElectionRegions E) (election : HeaderElection E) :
    T1T2Collapse (electionRelation E election) none ↔
      ∀ C : SourceComponent E, T1T2Collapse (componentRelation E C.val) (election C) := by
  exact (election_structure_iff vertices E election).trans ⟨And.right, fun valid => ⟨nonSource, valid⟩⟩

theorem every_election_implies_some (E : V → V → Prop) (all : EveryElectionReducible E) : SomeElectionReducible E :=
  ⟨canonicalHeaderElection E, all (canonicalHeaderElection E)⟩

end ReducibleFlow.Formal

