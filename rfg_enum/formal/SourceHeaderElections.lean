module
public import RegionAssembly
public import AcyclicSourceLayers
public import FiniteCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev SourceComponent (E : V → V → Prop) := {C : Component E // Source (Condensation E) C}

abbrev HeaderElection (E : V → V → Prop) :=
  ∀ C : SourceComponent E, {v : V // componentOf E v = C.val}

noncomputable def canonicalHeaderElection (E : V → V → Prop) : HeaderElection E :=
  fun C => ⟨Classical.choose (component_representative E C.val), Classical.choose_spec (component_representative E C.val)⟩

def electionRelation (E : V → V → Prop) (election : HeaderElection E) : Option V → Option V → Prop
  | none, none => False
  | none, some v => ∃ C : SourceComponent E, (election C).val = v
  | some _, none => False
  | some a, some b => E a b

theorem election_virtual_root_source (E : V → V → Prop) (election : HeaderElection E) :
    Source (electionRelation E election) none := by
  intro v
  cases v <;> exact fun impossible => impossible

theorem election_real_reach_lift (E : V → V → Prop) (election : HeaderElection E)
    {a b : V} (path : Reach E a b) : Reach (electionRelation E election) (some a) (some b) :=
  reach_map some (fun _ _ edge => edge) path

theorem election_real_reach_core (E : V → V → Prop) (election : HeaderElection E)
    {a : V} {target : Option V} (path : Reach (electionRelation E election) (some a) target) :
    ∃ b, target = some b ∧ Reach E a b := by
  induction path with
  | refl => exact ⟨a, rfl, Reach.refl⟩
  | @tail p q _ edge ih =>
    obtain ⟨b, same, core⟩ := ih
    subst p
    cases q with
    | none => exact False.elim edge
    | some c => exact ⟨c, rfl, Reach.tail core edge⟩

theorem election_real_reach_iff (E : V → V → Prop) (election : HeaderElection E) (a b : V) :
    Reach (electionRelation E election) (some a) (some b) ↔ Reach E a b := by
  constructor
  · intro path
    obtain ⟨c, same, core⟩ := election_real_reach_core E election path
    have equal := Option.some.inj same
    exact equal ▸ core
  · exact election_real_reach_lift E election

theorem election_real_scc_iff (E : V → V → Prop) (election : HeaderElection E) (a b : V) :
    SameSCC (electionRelation E election) (some a) (some b) ↔ SameSCC E a b :=
  ⟨fun same => ⟨(election_real_reach_iff E election a b).mp same.1,
    (election_real_reach_iff E election b a).mp same.2⟩,
    fun same => ⟨(election_real_reach_iff E election a b).mpr same.1,
      (election_real_reach_iff E election b a).mpr same.2⟩⟩

theorem election_real_not_root_scc (E : V → V → Prop) (election : HeaderElection E) (a : V) :
    ¬ SameSCC (electionRelation E election) (some a) none := by
  intro same
  obtain ⟨_, impossible, _⟩ := election_real_reach_core E election same.1
  cases impossible

def electionComponentLabel (E : V → V → Prop) : Option V → Option (Component E)
  | none => none
  | some v => some (componentOf E v)

theorem election_scc_label_iff (E : V → V → Prop) (election : HeaderElection E) (a b : Option V) :
    SameSCC (electionRelation E election) a b ↔ electionComponentLabel E a = electionComponentLabel E b := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨fun _ => rfl, fun _ => sameSCC_refl _ none⟩
    | some b => exact ⟨fun same => False.elim (election_real_not_root_scc E election b (sameSCC_symm same)),
      fun impossible => by cases impossible⟩
  | some a =>
    cases b with
    | none => exact ⟨fun same => False.elim (election_real_not_root_scc E election a same), fun impossible => by cases impossible⟩
    | some b =>
      exact (election_real_scc_iff E election a b).trans (component_eq_iff.symm.trans ⟨congrArg some, Option.some.inj⟩)

theorem election_virtual_flow (vertices : FiniteListing V) (E : V → V → Prop) (election : HeaderElection E) :
    Flow (electionRelation E election) none := by
  intro target
  cases target with
  | none => exact Reach.refl
  | some v =>
    let components : FiniteListing (Component E) := quotientListing vertices (sccSetoid E)
    obtain ⟨C, source, path⟩ := finite_acyclic_source_reaches components (condensation_acyclic E) (componentOf E v)
    let chosen : SourceComponent E := ⟨C, source⟩
    have start : Reach (electionRelation E election) none (some (election chosen).val) :=
      reach_edge ⟨chosen, rfl⟩
    have real := condensation_reach_lift path (election chosen).val v (election chosen).property rfl
    exact reach_trans start (election_real_reach_lift E election real)

theorem source_component_no_entry (E : V → V → Prop) (C : Component E) :
    Source (Condensation E) C ↔
      ∀ a b, componentOf E b = C → componentOf E a ≠ C → ¬ E a b := by
  constructor
  · intro source a b inside outside edge
    exact source (componentOf E a) ⟨outside, a, b, rfl, inside, edge⟩
  · intro noEntry D edge
    obtain ⟨a, b, first, second, real⟩ := edge.2
    exact noEntry a b second (fun same => edge.1 (first.symm.trans same)) real

theorem election_virtual_loopless (E : V → V → Prop) (election : HeaderElection E) (loopless : Loopless E) :
    Loopless (electionRelation E election) := by
  intro v
  cases v with
  | none => exact fun impossible => impossible
  | some v => exact loopless v

end ReducibleFlow.Formal

