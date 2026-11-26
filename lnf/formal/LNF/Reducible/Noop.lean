module

public import LNF.Reducible.ForwardUpdate
import LNF.DominanceUpdate
import LNF.Reducible.Deletion
import LNF.Reducible.NaturalBack
import LNF.Reducible.Parent

public section

/-! Complete loop-free-target no-op semantics for fixed-jungle non-back,
non-tree changes. The body theorem includes self changes; those may change
SELF types but do not change any loop members. Updated acceptance is derived,
not an assumed correct-output contract. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem header_none_no_members (headers : V → Option V) (target : V) (free : headers target = none) (head : V) :
    ¬ TransitiveMembers headers head target := by
  intro member
  obtain ⟨parent, link⟩ := transitive_members_has_parent headers member
  rw [free] at link
  contradiction

/-- A new non-back edge can enter a returning corridor only through an already contained target or a trivial head self-step. -/
theorem loop_free_natural_insert (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (source target : V)
    (nonback : staticBack I source target = false) (free : state.headers target = none) (head v : V) :
    NaturalMembers (withBackEdge I source target true) head v ↔ NaturalMembers I head v := by
  constructor
  · intro member
    refine ⟨member.1, member.2.1, ?_⟩
    have walk : Reach (inside (fun a b => (withBackEdge I source target true).edge a b = true)
      (I.jungle.Anc head)) v head := member.2.2
    rw [withBackEdge_insert_real] at walk
    by_cases sourceInside : I.jungle.Anc head source
    · by_cases targetInside : I.jungle.Anc head target
      · rw [inside_insert_eq _ _ source target sourceInside targetInside] at walk
        rcases reach_insert_decomposition.mp walk with old | ⟨before, after⟩
        · exact old
        · by_cases atHead : target = head
          · subst target
            by_cases self : source = head
            · subst source
              exact before
            · have back := (staticBack_iff I source head).mpr ⟨self, sourceInside⟩
              rw [nonback] at back
              contradiction
          · have oldMember := natural_members_captured I registered unique success
              (show NaturalMembers I head target from ⟨atHead, targetInside, after⟩)
            exact False.elim (header_none_no_members state.headers target free head oldMember)
      · rw [inside_insert_off_target _ _ source target targetInside] at walk
        exact walk
    · rw [inside_insert_off_source _ _ source target sourceInside] at walk
      exact walk
  · exact natural_members_insert_mono I source target head v

/-- Removing a non-back edge into a loop-free target cannot remove a needed return step. -/
theorem loop_free_natural_remove (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (source target : V)
    (nonback : staticBack I source target = false) (free : state.headers target = none) (head v : V) :
    NaturalMembers (withBackEdge I source target false) head v ↔ NaturalMembers I head v := by
  constructor
  · intro member
    exact ⟨member.1, member.2.1, reach_mono (fun a b edge =>
      ⟨edge.1, edge.2.1, withEdge_remove_mono I source target a b edge.2.2⟩) member.2.2⟩
  · intro member
    let E := fun a b => I.edge a b = true
    let region := I.jungle.Anc head
    let corridor := fun w => region w ∧ Reach (inside E region) w head
    have walk : Reach (inside E corridor) v head := reach_inside_of_returns E region corridor head
      (fun w below returns => ⟨below, returns⟩) member.2.2 Reach.refl
    refine ⟨member.1, member.2.1, ?_⟩
    change Reach (inside (fun a b => (withBackEdge I source target false).edge a b = true) region) v head
    rw [withEdge_remove_real]
    apply reach_simulate (walk := walk)
    intro a b edge
    rcases edge with ⟨⟨sourceBelow, _⟩, ⟨targetBelow, returns⟩, old⟩
    by_cases changed : a = source ∧ b = target
    · obtain ⟨sameSource, sameTarget⟩ := changed
      subst a
      subst b
      by_cases atHead : target = head
      · subst target
        by_cases self : source = head
        · subst source
          exact Reach.refl
        · have back := (staticBack_iff I source head).mpr ⟨self, sourceBelow⟩
          rw [nonback] at back
          contradiction
      · have oldMember := natural_members_captured I registered unique success
          (show NaturalMembers I head target from ⟨atHead, targetBelow, returns⟩)
        exact False.elim (header_none_no_members state.headers target free head oldMember)
    · exact reach_edge ⟨sourceBelow, targetBelow, old, changed⟩

/-- A loop-free target preserves every old single-entry loop region after the insertion. -/
theorem loop_free_insert_member_entry (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (source target : V)
    (free : state.headers target = none) (head : V) (a b : Option V)
    (edge : collapseGraph (withBackEdge I source target true) a b)
    (member : ∃ v, b = some v ∧ TransitiveMembers state.headers head v) :
    a = some head ∨ ∃ w, a = some w ∧ TransitiveMembers state.headers head w := by
  rw [withBackEdge_insert_graph] at edge
  rcases edge with old | ⟨rfl, rfl⟩
  · exact collapse_member_augmented_entry I valid registered unique success head a b old member
  · obtain ⟨v, equal, included⟩ := member
    have same : target = v := Option.some.inj equal
    subst v
    exact False.elim (header_none_no_members state.headers target free head included)

/-- D1 supplies validity of the non-adopting updated jungle; no accepted updated oracle is assumed. -/
theorem loop_free_insert_hu (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (source target : V)
    (nonback : staticBack I source target = false) (free : state.headers target = none)
    (currentValid : ValidInput (withBackEdge I source target true)) :
    HUreducible (collapseGraph (withBackEdge I source target true)) none := by
  let current := withBackEdge I source target true
  apply back_dominated_augmented_hu current currentValid
  intro w head edge back
  have classification := (staticBack_iff current w head).mp back
  have oldEdge : I.edge w head = true := by
    by_cases changed : w = source ∧ head = target
    · obtain ⟨sameSource, sameTarget⟩ := changed
      subst w
      subst head
      change staticBack I source target = true at back
      rw [nonback] at back
      contradiction
    · simpa only [current, withBackEdge, if_neg changed] using edge
  have oldMember := natural_members_captured I registered unique success
    (show NaturalMembers I head w from ⟨classification.1, classification.2,
      reach_edge ⟨classification.2, ancestor_refl I.jungle head, oldEdge⟩⟩)
  apply dominates_single_entry_region (collapseGraph current) none (some head)
    (fun node => ∃ v, node = some v ∧ TransitiveMembers state.headers head v)
  · rintro ⟨v, impossible, _⟩
    contradiction
  · exact loop_free_insert_member_entry I valid registered unique success source target free head
  · exact ⟨w, rfl, oldMember⟩

/-- Full no-op corollary: both updated runs are derived and every body and parent is unchanged. -/
theorem loop_free_target_noop (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState) (source target : V)
    (nonback : staticBack I source target = false) (notTree : ¬ I.jungle.realTreeEdge source target)
    (free : oldState.headers target = none)
    (insertValid : ValidInput (withBackEdge I source target true)) :
    (∃ inserted, collapse (withBackEdge I source target true) = some inserted ∧
      oldState.headers = inserted.headers ∧ ∀ head v, v ∈ oldState.bodies head ↔ v ∈ inserted.bodies head) ∧
    (∃ removed, collapse (withBackEdge I source target false) = some removed ∧
      oldState.headers = removed.headers ∧ ∀ head v, v ∈ oldState.bodies head ↔ v ∈ removed.bodies head) := by
  have insertHU := loop_free_insert_hu I valid registered unique oldRun source target nonback free insertValid
  obtain ⟨inserted, insertRun⟩ := (j_reducible_iff_augmented_hu (withBackEdge I source target true)
    insertValid registered unique).mpr insertHU
  have removeValid := withEdge_remove_non_tree_valid I valid source target notTree
  have oldHU := (j_reducible_iff_augmented_hu I valid registered unique).mp ⟨oldState, oldRun⟩
  have removeHU := hu_under_deletion (withEdge_remove_graph_subset I source target) oldHU
  obtain ⟨removed, removeRun⟩ := (j_reducible_iff_augmented_hu (withBackEdge I source target false)
    removeValid registered unique).mpr removeHU
  refine ⟨⟨inserted, insertRun, ?_⟩, ⟨removed, removeRun, ?_⟩⟩
  · exact collapse_header_body_path_frame I (withBackEdge I source target true) valid insertValid
      registered unique registered unique oldRun insertRun
      (fun head v => (loop_free_natural_insert I registered unique oldRun source target nonback free head v).symm)
  · exact collapse_header_body_path_frame I (withBackEdge I source target false) valid removeValid
      registered unique registered unique oldRun removeRun
      (fun head v => (loop_free_natural_remove I registered unique oldRun source target nonback free head v).symm)


/-- Excluding a self update also preserves every type, not just the loop body. -/
theorem loop_free_insert_forest_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState) (source target : V)
    (different : source ≠ target) (nonback : staticBack I source target = false)
    (free : oldState.headers target = none) (currentValid : ValidInput (withBackEdge I source target true)) :
    ∃ newState, collapse (withBackEdge I source target true) = some newState ∧
      oldState.headers = newState.headers ∧ oldState.types = newState.types ∧
      ∀ head v, v ∈ oldState.bodies head ↔ v ∈ newState.bodies head := by
  have reducible := loop_free_insert_hu I valid registered unique oldRun source target nonback free currentValid
  obtain ⟨newState, newRun⟩ := (j_reducible_iff_augmented_hu (withBackEdge I source target true)
    currentValid registered unique).mpr reducible
  refine ⟨newState, newRun, ?_⟩
  exact collapse_path_frame I (withBackEdge I source target true) valid currentValid
    registered unique registered unique oldRun newRun
    (fun head v => (loop_free_natural_insert I registered unique oldRun source target nonback free head v).symm)
    (fun v => (withBackEdge_diagonal I source target true different v).symm)

/-- The loop-free, non-self deletion fast return preserves the complete forest. -/
theorem loop_free_remove_forest_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState) (source target : V)
    (different : source ≠ target) (nonback : staticBack I source target = false)
    (notTree : ¬ I.jungle.realTreeEdge source target) (free : oldState.headers target = none) :
    ∃ newState, collapse (withBackEdge I source target false) = some newState ∧
      oldState.headers = newState.headers ∧ oldState.types = newState.types ∧
      ∀ head v, v ∈ oldState.bodies head ↔ v ∈ newState.bodies head := by
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  have oldHU := (j_reducible_iff_augmented_hu I valid registered unique).mp ⟨oldState, oldRun⟩
  have reducible := hu_under_deletion (withEdge_remove_graph_subset I source target) oldHU
  obtain ⟨newState, newRun⟩ := (j_reducible_iff_augmented_hu (withBackEdge I source target false)
    currentValid registered unique).mpr reducible
  refine ⟨newState, newRun, ?_⟩
  exact collapse_path_frame I (withBackEdge I source target false) valid currentValid
    registered unique registered unique oldRun newRun
    (fun head v => (loop_free_natural_remove I registered unique oldRun source target nonback free head v).symm)
    (fun v => (withBackEdge_diagonal I source target false different v).symm)

/-- The literal unchanged insertion state has the derived new forest and the same exact counts. -/
theorem loop_free_insert_maintained_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state) (source target : V)
    (different : source ≠ target) (nonback : staticBack I source target = false)
    (free : state.headers target = none) (currentValid : ValidInput (withBackEdge I source target true)) :
    MaintainedInvariant (withBackEdge I source target true) state := by
  obtain ⟨oldState, oldRun, headers, types⟩ := invariant.1
  have oldFree : oldState.headers target = none := by simpa only [headers] using free
  obtain ⟨newState, newRun, newHeaders, newTypes, _⟩ := loop_free_insert_forest_exact I valid
    registered unique oldRun source target different nonback oldFree currentValid
  exact ⟨⟨newState, newRun, headers.trans newHeaders, types.trans newTypes⟩, invariant.2⟩

/-- No worklist, promotion or demotion is needed for this deletion branch. -/
theorem loop_free_remove_maintained_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state) (source target : V)
    (different : source ≠ target) (nonback : staticBack I source target = false)
    (notTree : ¬ I.jungle.realTreeEdge source target) (free : state.headers target = none) :
    MaintainedInvariant (withBackEdge I source target false) state := by
  obtain ⟨oldState, oldRun, headers, types⟩ := invariant.1
  have oldFree : oldState.headers target = none := by simpa only [headers] using free
  obtain ⟨newState, newRun, newHeaders, newTypes, _⟩ := loop_free_remove_forest_exact I valid
    registered unique oldRun source target different nonback notTree oldFree
  exact ⟨⟨newState, newRun, headers.trans newHeaders, types.trans newTypes⟩, invariant.2⟩

omit [DecidableEq V] in
/-- The shared source guard accepts a loop-free target without a worklist or a state write. -/
theorem loop_free_fast_return (I : CollapseInputs V) (state : MaintainedState V)
    (source target : V) (free : state.headers target = none) :
    insertForwardMaintained I state source target = some state ∧
      probeForwardMaintained I state source target = true ∧
      forwardPermit I.jungle state.headers source target = true := by
  simp [insertForwardMaintained, probeForwardMaintained, forwardPermit, free]

/-- The same no-write accept funnel and client used for forward edges also handles loop-free cross edges. -/
theorem loop_free_clients_exact (before : ConfigurationState V) (valid : ValidInput before.input)
    (registered : ∀ v, v ∈ before.input.vertices) (unique : before.input.vertices.Nodup)
    (invariant : MaintainedInvariant before.input before.loops) (source target : V)
    (different : source ≠ target) (nonback : staticBack before.input source target = false)
    (notTree : ¬ before.input.jungle.realTreeEdge source target) (free : before.loops.headers target = none)
    (currentValid : ValidInput (withBackEdge before.input source target true)) :
    (forwardInsertClient before source target).accepted = true ∧
    (forwardInsertClient before source target).snapshot.input = withBackEdge before.input source target true ∧
    (forwardInsertClient before source target).snapshot.loops = before.loops ∧
    probeForwardMaintained before.input before.loops source target = true ∧
    MaintainedInvariant (forwardInsertClient before source target).snapshot.input
      (forwardInsertClient before source target).snapshot.loops ∧
    (forwardRemoveClient before source target).accepted = true ∧
    (forwardRemoveClient before source target).snapshot.loops = before.loops ∧
    MaintainedInvariant (forwardRemoveClient before source target).snapshot.input
      (forwardRemoveClient before source target).snapshot.loops := by
  have accepted : (forwardInsertClient before source target).accepted = true := by
    simp [forwardInsertClient, forwardPermit, free]
  have input := forwardInsertClient_input before source target accepted
  have loops := forwardInsertClient_loops before source target
  have inserted := loop_free_insert_maintained_invariant before.input valid registered unique before.loops
    invariant source target different nonback free currentValid
  have removed := loop_free_remove_maintained_invariant before.input valid registered unique before.loops
    invariant source target different nonback notTree free
  refine ⟨accepted, input, loops,
    (loop_free_fast_return before.input before.loops source target free).2.1, ?_, rfl, rfl, removed⟩
  rw [input, loops]
  exact inserted

end LNF.Reducible
