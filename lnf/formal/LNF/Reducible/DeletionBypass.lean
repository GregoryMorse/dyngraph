module

public import LNF.Reducible.DeletionContributions
import LNF.Reducible.CommitHeaders
import LNF.Reducible.DeletionRepairTypes
import LNF.Reducible.Parent

public section

/-! Surviving real paths replace the deleted edge in an old-real/current-
subtree return. This supplies exact repaired families for a local bypass
and whole repair R1--R3 when x remains a current DFS ancestor of y.
No unchanged-jungle or correct repaired forest premise is used. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- Replace every deleted-edge occurrence with the supplied CURRENT local path. -/
theorem deletion_inside_return_bypass (old current : CollapseInputs V) (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (region : V → Prop)
    (bypass : Reach (inside (fun x y => current.edge x y = true) region) source target)
    {a b : V} (walk : Reach (inside (fun x y => old.edge x y = true) region) a b) :
    Reach (inside (fun x y => current.edge x y = true) region) a b := by
  induction walk with
  | refl => exact Reach.refl
  | @tail left right history edge ih =>
    by_cases removed : left = source ∧ right = target
    · rcases removed with ⟨rfl, rfl⟩
      exact reach_trans ih bypass
    · have currentEdge : current.edge left right = true := by
        rw [single, if_neg removed]
        exact edge.2.2
      exact Reach.tail ih ⟨edge.1, edge.2.1, currentEdge⟩

/-- A current DFS ancestry relation supplies the required real path at each
old use, including when the old and current jungles differ. -/
theorem deletion_inside_return_forward (old current : CollapseInputs V) (valid : ValidInput current)
    (source target : V) (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (head : V) {a b : V}
    (walk : Reach (inside (fun x y => old.edge x y = true) (current.jungle.Anc head)) a b) :
    Reach (inside (fun x y => current.edge x y = true) (current.jungle.Anc head)) a b := by
  induction walk with
  | refl => exact Reach.refl
  | @tail left right history edge ih =>
    by_cases removed : left = source ∧ right = target
    · rcases removed with ⟨rfl, rfl⟩
      exact reach_trans ih (tree_path_inside (configurationOfInput current valid) edge.1 forward)
    · have currentEdge : current.edge left right = true := by
        rw [single, if_neg removed]
        exact edge.2.2
      exact Reach.tail ih ⟨edge.1, edge.2.1, currentEdge⟩

/-- A local current bypass gives exactness at h, not merely no missing members. -/
theorem deletion_rehangRepair_bypass_members_iff (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) (head : V)
    (bypass : Reach (inside (fun x y => current.edge x y = true) (current.jungle.Anc head)) source target) (v : V) :
    TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v ↔
      NaturalMembers current head v := by
  constructor
  · intro member
    have natural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents (single_deletion_edge_subset old current source target single) success selfEdge member
    exact ⟨natural.1, natural.2.1, deletion_inside_return_bypass old current source target single
      (current.jungle.Anc head) bypass natural.2.2⟩
  · exact deletion_rehangRepair_natural_lower old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents (single_deletion_edge_subset old current source target single) success selfEdge

/-- Exact simultaneous repaired families under CURRENT x-to-y ancestry. -/
theorem deletion_rehangRepair_forward_members_iff (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) (head v : V) :
    TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v ↔
      NaturalMembers current head v := by
  constructor
  · intro member
    have natural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents (single_deletion_edge_subset old current source target single) success selfEdge member
    exact ⟨natural.1, natural.2.1, deletion_inside_return_forward old current valid source target forward single head natural.2.2⟩
  · exact deletion_rehangRepair_natural_lower old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents (single_deletion_edge_subset old current source target single) success selfEdge

/-- Family equality determines the actual whole committed header function. -/
theorem deletion_rehangRepair_forward_headers (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (unique : current.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) {oracle : CollapseState V} (oracleRun : collapse current = some oracle) :
    (commitOverlay result.overlay result.demotions selfEdge state).headers = oracle.headers := by
  apply header_family_ext current.jungle _ _
    (fun p v link => (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered
      state forest moved region parents success selfEdge).2 v p link)
    (collapse_header_strict current registered unique oracleRun)
  intro head v
  exact (deletion_rehangRepair_forward_members_iff old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents source target forward single success selfEdge head v).trans
      (collapse_members_iff_natural current valid registered unique oracleRun head v).symm

/-- Actual repair R1--R3 in this surviving-path case; current acceptance is
derived from actual repair success, not supplied as a desired oracle. -/
theorem deletion_rehangRepair_forward_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (different : source ≠ target) (targetMoved : target ∈ moved)
    (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result) :
    MaintainedInvariant current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  refine ⟨⟨oracle, oracleRun, deletion_rehangRepair_forward_headers old current oldValid valid oldRegistered oldUnique registered unique
    state oldInvariant.1 moved region parents source target forward single success _ oracleRun, ?_⟩, ?_⟩
  · funext head
    exact deletion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant.1 moved region parents source target different targetMoved single success oracleRun head
  · exact rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1 oldInvariant.2
      moved region parents success

end LNF.Reducible
