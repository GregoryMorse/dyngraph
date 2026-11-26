module

public import LNF.Reducible.DeletionDispatch
public import LNF.Reducible.DeletionSweep
public import LNF.Reducible.DeletionSweepClosure
import LNF.Reducible.DeletionSweepGroups

public section

/-! Whole inherited-group correctness for the initial common-header sweep
of a non-tree deletion. The computed nearest common header localizes every
old loop contribution of the deleted edge. Proper inner groups therefore
have their exact current natural families, derived from the old execution.
Tree re-hang repair, outer ascent, shortcut/release and full driver remain
separate; no current group correctness or new oracle is an input premise. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- A proper inner header cannot itself be a common ancestor of the deleted
endpoints: that would contradict the actual common-header minimality. -/
theorem nearestCommonHeader_inner_not_common (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (source target head : V)
    (found : nearestCommonHeader J headers strict source target = some head)
    {inner : V} (nested : TransitiveMembers headers head inner) :
    ¬ (Reach (HeaderEdge headers) inner source ∧ Reach (HeaderEdge headers) inner target) := by
  intro common
  have above := nearestCommonHeader_nearest J headers strict source target head found common.1 common.2
  have weak := header_reach_pre J headers (fun p v edge => strict v p edge) above
  have lower := transitive_members_strict J headers (fun p v edge => strict v p edge) nested
  omega

/-- Every entire proper inner old group is already current-natural exact.
This is derived from computed NCA and old return paths, not assumed. -/
theorem common_header_inner_members_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    {inner : V} (nested : TransitiveMembers state.headers head inner) (v : V) :
    TransitiveMembers state.headers inner v ↔ NaturalMembers (withBackEdge I source target false) inner v := by
  have natural := header_not_common_natural_remove I registered unique success source target inner
    (nearestCommonHeader_inner_not_common I.jungle state.headers strict source target head found nested) v
  exact ⟨fun member => natural.mpr (collapse_members_return I valid registered unique success member),
    fun current => natural_members_captured I registered unique success (natural.mp current)⟩

/-- Old static entry closure and back-source saturation remain valid after
a fixed-jungle deletion, even while some old families contain stale members. -/
theorem fixedDeletion_entries_back (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (source target : V) :
    FamilyEntries (withBackEdge I source target false) state.headers ∧
      SaturatedBackMembers (withBackEdge I source target false) state.headers := by
  constructor
  · intro head predecessor vertex edge different member
    have oldEdge := withEdge_remove_mono I source target predecessor vertex edge
    have graph : collapseGraph I (some predecessor) (some vertex) := Or.inl ⟨predecessor, vertex, rfl, rfl, oldEdge⟩
    have entry := collapse_member_augmented_entry I valid registered unique success head (some predecessor) (some vertex) graph
      ⟨vertex, rfl, member⟩
    rcases entry with same | ⟨key, same, inherited⟩
    · exact False.elim (different (Option.some.inj same))
    · have equal : predecessor = key := Option.some.inj same
      subst key
      exact inherited
  · intro predecessor head edge back
    have classification := (staticBack_iff (withBackEdge I source target false) predecessor head).mp back
    exact natural_members_captured I registered unique success
      ⟨classification.1, classification.2, reach_edge
        ⟨classification.2, ancestor_refl I.jungle head, withEdge_remove_mono I source target predecessor head edge⟩⟩

/-- Whole inherited groups owned by a specified computed captured set. -/
@[expose] def DeletionSweepGroupMembership (headers : V → Option V) (captured : V → Prop) (v : V) : Prop :=
  ∃ key, captured key ∧ (v = key ∨ TransitiveMembers headers key v)

/-- The initial source representative closure, together with ALL its
inherited groups, is exactly the current natural family at the computed
common header. No desired group or current-oracle map is supplied. -/
theorem common_header_initial_sweep_groups_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (notTree : ¬ I.jungle.realTreeEdge source target) (remaining : List V) (v : V) :
    let current := withBackEdge I source target false
    let query := fun key => findLoopHead I.jungle state.headers strict key head
    let initial := initializeDeletionSweep current query head head state.headers [] remaining
    DeletionSweepGroupMembership state.headers (DeletionSweepClosure current query head head initial) v ↔
      NaturalMembers current head v := by
  dsimp only
  let current := withBackEdge I source target false
  let query := fun key => findLoopHead I.jungle state.headers strict key head
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  have boundary := fixedDeletion_entries_back I valid registered unique success source target
  have proper := (collapse_stage_invariant I registered unique success).links
  constructor
  · rintro ⟨key, captured, group⟩
    have keyNatural := (deletionInitialSweepClosure_iff current currentValid registered query head state.headers proper strict
      boundary.1 boundary.2 (fun _ => rfl) remaining key).mp captured
    rcases group with same | member
    · subst v
      exact keyNatural.2
    · have innerNatural := (common_header_inner_members_exact I valid registered unique success strict source target head found
        (TransitiveMembers.direct keyNatural.1) v).mp member
      exact natural_members_nested current keyNatural.2 innerNatural
  · intro natural
    have captured := deletionInitialSweepClosure_covers_natural current registered query head state.headers strict
      boundary.1 boundary.2 (fun _ => rfl) remaining natural
    have group := findLoopHead_owns_source I.jungle state.headers strict v head
    refine ⟨query v, captured, ?_⟩
    exact group.elim (fun same => Or.inl same.symm) Or.inr

/-- Any completed actual pop order has the same exact WHOLE current group
union, with correctness of inherited members derived above. -/
theorem common_header_initial_sweep_run_groups_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (notTree : ¬ I.jungle.realTreeEdge source target) (remaining : List V)
    {final : DeletionSweepState V} {n : Nat}
    (run : DeletionSweepRun (withBackEdge I source target false)
      (fun key => findLoopHead I.jungle state.headers strict key head) head head
      (initializeDeletionSweep (withBackEdge I source target false)
        (fun key => findLoopHead I.jungle state.headers strict key head) head head state.headers [] remaining) final n)
    (empty : final.queue = []) (v : V) :
    DeletionSweepGroupMembership state.headers (fun key => key ∈ final.body) v ↔
      NaturalMembers (withBackEdge I source target false) head v := by
  have exactClosure := common_header_initial_sweep_groups_exact I valid registered unique success strict source target head found notTree remaining v
  constructor
  · rintro ⟨key, visited, group⟩
    rcases (deletionSweepRun_body_exact (by intro key _; exact List.not_mem_nil) run empty key).mp visited with old | captured
    · exact False.elim (List.not_mem_nil old)
    · exact exactClosure.mp ⟨key, captured, group⟩
  · intro natural
    obtain ⟨key, captured, group⟩ := exactClosure.mpr natural
    exact ⟨key, deletionSweepRun_closure_complete (by intro key _; exact List.not_mem_nil) run empty captured, group⟩

/-- The total actual initial inner while-loop captures all and only the
current natural family when expanded through its proved-correct inner groups. -/
theorem execute_common_header_initial_sweep_groups_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (notTree : ¬ I.jungle.realTreeEdge source target) (remaining : List V) (v : V) :
    let current := withBackEdge I source target false
    let query := fun key => findLoopHead I.jungle state.headers strict key head
    let proper := (collapse_stage_invariant I registered unique success).links
    let initial := initializeDeletionSweep current query head head state.headers [] remaining
    let shape := initializeDeletionSweep_shape current query head head state.headers [] remaining proper (by simp)
    let final := executeDeletionSweep current registered query head head (ancestor_refl current.jungle head) initial shape
    DeletionSweepGroupMembership state.headers (fun key => key ∈ final.body) v ↔ NaturalMembers current head v := by
  dsimp only
  obtain ⟨n, run, empty⟩ := executeDeletionSweep_run (withBackEdge I source target false) registered
    (fun key => findLoopHead I.jungle state.headers strict key head) head head (ancestor_refl I.jungle head)
    (initializeDeletionSweep (withBackEdge I source target false)
      (fun key => findLoopHead I.jungle state.headers strict key head) head head state.headers [] remaining)
    (initializeDeletionSweep_shape (withBackEdge I source target false)
      (fun key => findLoopHead I.jungle state.headers strict key head) head head state.headers [] remaining
      (collapse_stage_invariant I registered unique success).links (by simp))
  exact common_header_initial_sweep_run_groups_exact I valid registered unique success strict source target head found notTree remaining run empty v

/-- Bind whole initial group correctness to the ACTUAL selected head and
pending singleton, rather than supplying a chosen common-header contract.
This covers non-tree deletion after the early guards. -/
theorem execute_selected_deletion_initial_sweep_groups_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (notTree : ¬ I.jungle.realTreeEdge source target) (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining)) (v : V) :
    let current := withBackEdge I source target false
    let query := fun key => findLoopHead I.jungle state.headers strict key head
    let proper := (collapse_stage_invariant I registered unique success).links
    let initial := initializeDeletionSweep current query head head state.headers [] remaining
    let shape := initializeDeletionSweep_shape current query head head state.headers [] remaining proper (by simp)
    let final := executeDeletionSweep current registered query head head (ancestor_refl current.jungle head) initial shape
    DeletionSweepGroupMembership state.headers (fun key => key ∈ final.body) v ↔ NaturalMembers current head v := by
  have chosen := chooseDeletionHeader_head_common I valid registered unique success strict source target backCross edge crossGeometry
  rw [selected] at chosen
  have found : nearestCommonHeader I.jungle state.headers strict source target = some head := chosen.symm
  exact execute_common_header_initial_sweep_groups_exact I valid registered unique success strict source target head found notTree remaining v

end LNF.Reducible
