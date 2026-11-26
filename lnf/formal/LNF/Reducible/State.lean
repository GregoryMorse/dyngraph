module

public import LNF.Reducible.Commit
public import LNF.Reducible.StaticCorrectness

public section

/-! Maintained R1--R3 semantics and their actual static initialization.
The update theorems must preserve these predicates; defining them is not
an assumption that the Python backend or dynamic drivers are correct. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- R1: the maintained arrays are the output of the actual static program. -/
@[expose] def ForestExact (I : CollapseInputs V) (state : MaintainedState V) : Prop :=
  ∃ result, collapse I = some result ∧ state.headers = result.headers ∧ state.types = result.types

/-- R2: augmented dominance, parent ancestry, and proper interval nesting. -/
structure DominanceNested (I : CollapseInputs V) (state : MaintainedState V) : Prop where
  dominance : ∀ h v, TransitiveMembers state.headers h v →
    Dominates (collapseGraph I) none (some h) (some v)
  ancestry : ∀ v p, state.headers v = some p → I.jungle.Anc p v
  intervals : ∀ h v, TransitiveMembers state.headers h v →
    I.jungle.pre (some h) < I.jungle.pre (some v) ∧ I.jungle.post (some v) < I.jungle.post (some h)

/-- R1 plus exact counters implies all R2--R3 consequences through the proved oracle. -/
@[expose] def MaintainedInvariant (I : CollapseInputs V) (state : MaintainedState V) : Prop :=
  ForestExact I state ∧ CountsExact I.vertices state

@[expose] def initializeMaintained (I : CollapseInputs V) : Option (MaintainedState V) :=
  (collapse I).map (maintainedOfCollapse I.vertices)

theorem initializeMaintained_exact (I : CollapseInputs V) (state : MaintainedState V) :
    initializeMaintained I = some state ↔
      ∃ result, collapse I = some result ∧ state = maintainedOfCollapse I.vertices result := by
  unfold initializeMaintained
  cases executed : collapse I with
  | none => simp
  | some result =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro same
      exact ⟨result, rfl, same.symm⟩
    · rintro ⟨other, equalRun, same⟩
      subst other
      exact same.symm

theorem initializeMaintained_rejection (I : CollapseInputs V) :
    initializeMaintained I = none ↔ collapse I = none := by
  unfold initializeMaintained
  cases collapse I <;> simp

theorem initializeMaintained_invariant (I : CollapseInputs V) {state : MaintainedState V}
    (success : initializeMaintained I = some state) : MaintainedInvariant I state := by
  obtain ⟨result, executed, same⟩ := (initializeMaintained_exact I state).mp success
  subst state
  exact ⟨⟨result, executed, rfl, rfl⟩, rfl⟩

theorem forest_exact_dominance_nested (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state) :
    DominanceNested I state := by
  obtain ⟨result, executed, headers, _⟩ := forest
  refine ⟨?_, ?_, ?_⟩
  · intro h v member
    rw [headers] at member
    exact collapse_header_dominance I registered unique executed member
  · intro v p link
    rw [headers] at link
    exact (collapse_stage_invariant I registered unique executed).links v p link |>.1
  · intro h v member
    rw [headers] at member
    exact collapse_member_interval I registered unique executed member

theorem maintained_types_counts_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (invariant : MaintainedInvariant I state) :
    ∃ result, collapse I = some result ∧ state.headers = result.headers ∧
      TypesCountsExact I state result.bodies := by
  obtain ⟨result, executed, headers, types⟩ := invariant.1
  have semantic := collapse_types_counts_exact I registered unique executed
  refine ⟨result, executed, headers, invariant.2, ?_, ?_⟩
  · intro h
    rw [types]
    exact semantic.reducible h
  · intro h
    rw [types]
    exact semantic.self h

/-- Initialization proves all three paper invariants from the executable collapse. -/
theorem initializeMaintained_r1_r2_r3 (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : MaintainedState V} (success : initializeMaintained I = some state) :
    ForestExact I state ∧ DominanceNested I state ∧
      ∃ result, collapse I = some result ∧ state.headers = result.headers ∧ TypesCountsExact I state result.bodies := by
  have invariant := initializeMaintained_invariant I success
  exact ⟨invariant.1, forest_exact_dominance_nested I registered unique state invariant.1,
    maintained_types_counts_exact I registered unique state invariant⟩

theorem maintained_empty_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state) :
    countersEmpty state.counts = true ↔ ∀ v, state.types v = .nonheader := by
  rw [countersEmpty_exact I.vertices state invariant.2]
  exact ⟨fun empty v => empty v (registered v), fun empty v _ => empty v⟩

end LNF.Reducible