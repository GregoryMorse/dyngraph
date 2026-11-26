module

public import LNF.Reducible.InsertionSourceLoopForest
import LNF.Reducible.DeletionEnclosingLocality
import LNF.Reducible.InsertionRepairTypes

public section

/-!
Full R1/R2/R3 for the ACTUAL post-dispatch insertion forest phases in the
source-loop case. Current HU derives current collapse; exact families derive
canonical immediate headers, and actual insertion type/counter proofs complete
ForestExact and MaintainedInvariant. No current oracle or wanted map is input.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The literal enclosing phase leaves the whole repair payload unchanged
in the source-loop case. This is equality of actual Option programs, including
the rejection branch, rather than a supplied successful phase certificate. -/
theorem insertion_source_loop_adopting_eq_repair (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) :
    adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target =
    rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents := by
  cases repairRun : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents with
  | none =>
    exact adoptingInsertionForestStages_none old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target repairRun
  | some repaired =>
    rw [adoptingInsertionForestStages_some old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target repairRun]
    have skipped := insertion_rehangRepair_source_extension_skipped old current oldValid valid oldRegistered oldUnique
      registered state forest moved source target adopted subtree parents single reducible repairRun sourceLoop
    dsimp only at skipped
    rw [skipped]
    change some { repaired with overlay := repaired.overlay } = some repaired
    cases repaired
    rfl

/-- Primitive current HU DERIVES accepted current collapse. Actual whole
repair family equality derives EVERY canonical header; existing actual type
proofs derive EVERY type. Thus the committed actual repair satisfies FULL R1
in the source-loop case, without a current oracle/output-state premise. -/
theorem insertion_source_loop_rehangRepair_forest_exact (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    ForestExact current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr reducible
  have families := insertion_source_loop_rehangRepair_members_exact old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single reducible sourceLoop success (fun h => current.edge h h)
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state forest
    moved (Or.inr ⟨target, subtree⟩) parents success (fun h => current.edge h h)
  have oracleStrict := collapse_header_strict current registered unique oracleRun
  have headers : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers = oracle.headers := by
    funext vertex
    apply header_value_ext_of_members current.jungle _ _ geometry.2 (fun v p link => oracleStrict p v link) vertex
    intro outer
    exact (families outer vertex).trans (collapse_members_iff_natural current valid registered unique oracleRun outer vertex).symm
  have types := insertion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state forest moved (Or.inr ⟨target, subtree⟩) parents source target (Ne.symm sourceLoop.1)
    ((subtree target).mpr (ancestor_refl current.jungle target)) single success oracleRun
  exact ⟨oracle, oracleRun, headers, funext types⟩

/-- The actual committed repair preserves R1 and exact loop counters in
the source-loop case, from the primitive old maintained invariant. -/
theorem insertion_source_loop_rehangRepair_maintained (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    MaintainedInvariant current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) :=
  ⟨insertion_source_loop_rehangRepair_forest_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant.1 moved source target adopted subtree parents single reducible sourceLoop success,
   rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1
    oldInvariant.2 moved (Or.inr ⟨target, subtree⟩) parents success⟩

/-- BOTH actual post-dispatch forest phases preserve the FULL maintained
invariant in the source-loop case. The enclosing no-op is a proved program
equality, not an externally supplied body or final-state correction. -/
theorem insertion_source_loop_adopting_maintained (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) {result : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved (Or.inr ⟨target, subtree⟩) parents source target = some result) :
    MaintainedInvariant current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  rw [insertion_source_loop_adopting_eq_repair old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved source target adopted subtree parents single reducible sourceLoop] at success
  exact insertion_source_loop_rehangRepair_maintained old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved source target adopted subtree parents single reducible sourceLoop success

/-- Primitive current HU DERIVES actual two-phase acceptance and FULL
R1/R2/R3 at the actual commit, including current canonical headers, vertex
types, exact counters, augmented dominance and proper interval nesting.
The other insertion case and complete preceding driver remain separate. -/
theorem insertion_source_loop_adopting_hu_r1_r2_r3 (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) :
    ∃ result, adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target = some result ∧
      let final := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      MaintainedInvariant current final ∧ DominanceNested current final ∧
        ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧
          TypesCountsExact current final oracle.bodies := by
  obtain ⟨result, actionRun, _⟩ := insertion_source_loop_adopting_hu_members_exact old current oldValid valid oldRegistered oldUnique
    registered state oldInvariant.1 moved source target adopted subtree parents single reducible sourceLoop
  have invariant := insertion_source_loop_adopting_maintained old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved source target adopted subtree parents single reducible sourceLoop actionRun
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have dominance := forest_exact_dominance_nested current registered unique _ invariant.1
  obtain ⟨oracle, oracleRun, headers, typesCounts⟩ := maintained_types_counts_exact current registered unique _ invariant
  exact ⟨result, actionRun, invariant, dominance, oracle, oracleRun, headers, typesCounts⟩

end LNF.Reducible
