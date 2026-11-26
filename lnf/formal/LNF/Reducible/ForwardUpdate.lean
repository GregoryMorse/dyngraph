module

import LNF.Forward
public import LNF.Reducible.BackCommit
public import LNF.Reducible.Canonical
import LNF.Reducible.Deletion
import LNF.Dominance
import LNF.DominanceUpdate
import LNF.Reducible.NaturalBack
import LNF.Reducible.Parent

public section

/-! Full fixed-jungle forward semantics. Accepted forward shortcuts preserve
all natural loop families; the precise second-entry test determines
acceptance. The maintained branch uses exactly the source's early return. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The direct-header entry test used by the source insertion branch. -/
def ForwardSafe (I : CollapseInputs V) (headers : V → Option V) (source target : V) : Prop :=
  ∀ head, headers target = some head → I.jungle.Anc head source

theorem withEdge_insert_ancestor_valid (I : CollapseInputs V) (valid : ValidInput I)
    (source target : V) (forward : I.jungle.Anc source target) :
    ValidInput (withBackEdge I source target true) := by
  refine ⟨fun a b tree => withBackEdge_insert_mono I source target a b (valid.realTree a b tree), ?_⟩
  intro a b edge
  rcases edge with ⟨w, v, sourceEq, targetEq, real⟩ | virtual
  · cases sourceEq
    cases targetEq
    by_cases changed : w = source ∧ v = target
    · obtain ⟨rfl, rfl⟩ := changed
      exact Or.inl (real_tree_lift forward)
    · have old : I.edge w v = true := by simpa [withBackEdge, changed] using real
      exact valid.dfs _ _ (Or.inl ⟨w, v, rfl, rfl, old⟩)
  · exact valid.dfs a b (Or.inr virtual)

theorem withEdge_remove_mono (I : CollapseInputs V) (source target a b : V)
    (edge : (withBackEdge I source target false).edge a b = true) : I.edge a b = true := by
  by_cases changed : a = source ∧ b = target
  · simp [withBackEdge, changed] at edge
  · simpa only [withBackEdge, if_neg changed] using edge

theorem withEdge_remove_graph_subset (I : CollapseInputs V) (source target : V) :
    ∀ a b, collapseGraph (withBackEdge I source target false) a b → collapseGraph I a b := by
  intro a b edge
  rcases edge with ⟨w, v, sourceEq, targetEq, real⟩ | virtual
  · exact Or.inl ⟨w, v, sourceEq, targetEq, withEdge_remove_mono I source target w v real⟩
  · exact Or.inr virtual

theorem withEdge_remove_non_tree_valid (I : CollapseInputs V) (valid : ValidInput I)
    (source target : V) (notTree : ¬ I.jungle.realTreeEdge source target) :
    ValidInput (withBackEdge I source target false) := by
  refine ⟨?_, fun a b edge => valid.dfs a b (withEdge_remove_graph_subset I source target a b edge)⟩
  intro a b tree
  have different : ¬ (a = source ∧ b = target) := by
    rintro ⟨rfl, rfl⟩
    exact notTree tree
  simpa only [withBackEdge, if_neg different] using valid.realTree a b tree

theorem withEdge_remove_real (I : CollapseInputs V) (source target : V) :
    (fun a b => (withBackEdge I source target false).edge a b = true) =
      removeEdge (fun a b => I.edge a b = true) source target := by
  funext a b
  apply propext
  by_cases changed : a = source ∧ b = target
  · simp [withBackEdge, removeEdge, changed]
  · simp only [withBackEdge, if_neg changed, removeEdge]
    exact ⟨fun edge => ⟨edge, changed⟩, And.left⟩

/-- A forward shortcut preserves every DFS-relative natural loop, including heads above neither endpoint. -/
theorem natural_members_forward_insert (I : CollapseInputs V) (valid : ValidInput I)
    (source target : V) (forward : I.jungle.Anc source target) (head v : V) :
    NaturalMembers (withBackEdge I source target true) head v ↔ NaturalMembers I head v := by
  constructor
  · intro member
    refine ⟨member.1, member.2.1, ?_⟩
    have walk : Reach (inside (fun a b => (withBackEdge I source target true).edge a b = true)
        (I.jungle.Anc head)) v head := member.2.2
    rw [withBackEdge_insert_real] at walk
    by_cases insideSource : I.jungle.Anc head source
    · rw [inside_insert_eq _ _ source target insideSource (ancestor_trans insideSource forward)] at walk
      exact (reach_insert_iff (tree_path_inside (configurationOfInput I valid) insideSource forward)).mp walk
    · rw [inside_insert_off_source _ _ source target insideSource] at walk
      exact walk
  · exact natural_members_insert_mono I source target head v

/-- Every non-tree forward edge is replaceable by the surviving real DFS tree path. -/
theorem natural_members_forward_remove (I : CollapseInputs V) (valid : ValidInput I)
    (source target : V) (forward : I.jungle.Anc source target)
    (notTree : ¬ I.jungle.realTreeEdge source target) (head v : V) :
    NaturalMembers (withBackEdge I source target false) head v ↔ NaturalMembers I head v := by
  change (v ≠ head ∧ LocalBody (fun a b => (withBackEdge I source target false).edge a b = true)
    (I.jungle.Anc head) head v) ↔ (v ≠ head ∧ LocalBody (fun a b => I.edge a b = true) (I.jungle.Anc head) head v)
  by_cases insideSource : I.jungle.Anc head source
  · rw [withEdge_remove_real]
    exact and_congr_right (fun _ => forward_remove_localBody (configurationOfInput I valid) insideSource forward notTree)
  · unfold LocalBody
    rw [withEdge_remove_real, inside_remove_off_source _ _ source target insideSource]

/-- Every real edge into an old proper loop member comes from that loop or its header. -/
theorem collapse_member_predecessor (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) {head v w : V}
    (member : TransitiveMembers state.headers head v) (edge : I.edge w v = true) :
    w = head ∨ TransitiveMembers state.headers head w := by
  by_cases atHead : w = head
  · exact Or.inl atHead
  · have natural := collapse_members_return I valid registered unique success member
    have dominated := dominated_real_predecessor I head v w natural.1
      (collapse_header_dominance I registered unique success member) edge
    have below := augmented_dominator_ancestor I valid head w dominated
    exact Or.inr (natural_members_captured I registered unique success
      ⟨atHead, below, reach_trans (reach_edge ⟨below, natural.2.1, edge⟩) natural.2.2⟩)

theorem collapse_member_augmented_entry (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (head : V)
    (a b : Option V) (edge : collapseGraph I a b)
    (member : ∃ v, b = some v ∧ TransitiveMembers state.headers head v) :
    a = some head ∨ ∃ w, a = some w ∧ TransitiveMembers state.headers head w := by
  obtain ⟨v, rfl, included⟩ := member
  cases a with
  | none =>
    have dominated := collapse_header_dominance I registered unique success included
    have natural := collapse_members_return I valid registered unique success included
    rcases (dominates_nonroot_recurrence (Option.some_ne_none v)).mp dominated with same | predecessors
    · exact False.elim (natural.1 (Option.some.inj same).symm)
    · have impossible := (dominates_at_root_iff (collapseGraph I) none (some head)).mp (predecessors none edge)
      contradiction
  | some w =>
    have real := (augmented_real_iff (fun a b => I.edge a b = true) I.jungle w v).mp edge
    rcases collapse_member_predecessor I valid registered unique success included real with same | previous
    · exact Or.inl (congrArg some same)
    · exact Or.inr ⟨w, rfl, previous⟩

/-- If a forward target belongs to a loop, the safe source is in that loop or is its header. -/
theorem forward_member_source (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (source target : V)
    (forward : I.jungle.Anc source target) (safe : ForwardSafe I state.headers source target)
    {head : V} (member : TransitiveMembers state.headers head target) :
    source = head ∨ TransitiveMembers state.headers head source := by
  by_cases atHead : source = head
  · exact Or.inl atHead
  · obtain ⟨parent, link⟩ := transitive_members_has_parent state.headers member
    have parentSource := safe parent link
    have below : I.jungle.Anc head source := by
      rcases transitive_members_parent_cases state.headers link member with same | ancestor
      · simpa [same] using parentSource
      · exact ancestor_trans (augmented_dominator_ancestor I valid head parent
          (collapse_header_dominance I registered unique success ancestor)) parentSource
    have natural := collapse_members_return I valid registered unique success member
    have path := tree_path_inside (configurationOfInput I valid) below forward
    exact Or.inr (natural_members_captured I registered unique success
      ⟨atHead, below, reach_trans path natural.2.2⟩)

/-- The source guard makes the old proper loop region retain its single-entry property. -/
theorem forward_insert_member_entry (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (source target : V)
    (forward : I.jungle.Anc source target) (safe : ForwardSafe I state.headers source target)
    (head : V) (a b : Option V) (edge : collapseGraph (withBackEdge I source target true) a b)
    (member : ∃ v, b = some v ∧ TransitiveMembers state.headers head v) :
    a = some head ∨ ∃ w, a = some w ∧ TransitiveMembers state.headers head w := by
  rw [withBackEdge_insert_graph] at edge
  rcases edge with old | ⟨rfl, rfl⟩
  · exact collapse_member_augmented_entry I valid registered unique success head a b old member
  · obtain ⟨v, equal, included⟩ := member
    have same : target = v := Option.some.inj equal
    subst v
    rcases forward_member_source I valid registered unique success source target forward safe included with same | previous
    · exact Or.inl (congrArg some same)
    · exact Or.inr ⟨source, rfl, previous⟩

/-- The precise old direct-header entry guard characterizes reducibility after forward insertion. -/
theorem forward_insert_hu_iff_safe (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (source target : V)
    (forward : I.jungle.Anc source target) :
    HUreducible (collapseGraph (withBackEdge I source target true)) none ↔
      ForwardSafe I state.headers source target := by
  let current := withBackEdge I source target true
  have currentValid := withEdge_insert_ancestor_valid I valid source target forward
  constructor
  · intro reducible head link
    obtain ⟨newState, newRun⟩ := (j_reducible_iff_augmented_hu current currentValid registered unique).mpr reducible
    have oldMember : TransitiveMembers state.headers head target := TransitiveMembers.direct link
    have natural := collapse_members_return I valid registered unique success oldMember
    have newMember := natural_members_captured current registered unique newRun
      (natural_members_insert_mono I source target head target natural)
    have dominated := dominated_real_predecessor current head target source natural.1
      (collapse_header_dominance current registered unique newRun newMember) (by simp [current, withBackEdge])
    exact augmented_dominator_ancestor current currentValid head source dominated
  · intro safe
    apply back_dominated_augmented_hu current currentValid
    intro w head edge back
    have classification := (staticBack_iff current w head).mp back
    have oldEdge : I.edge w head = true := by
      by_cases changed : w = source ∧ head = target
      · obtain ⟨rfl, rfl⟩ := changed
        exact False.elim (classification.1 (ancestor_antisymm forward classification.2))
      · simpa [current, withBackEdge, changed] using edge
    have oldMember := natural_members_captured I registered unique success
      (show NaturalMembers I head w from
        ⟨classification.1, classification.2,
         reach_edge ⟨classification.2, ancestor_refl I.jungle head, oldEdge⟩⟩)
    apply dominates_single_entry_region (collapseGraph current) none (some head)
      (fun node => ∃ v, node = some v ∧ TransitiveMembers state.headers head v)
    · rintro ⟨v, impossible, _⟩
      contradiction
    · exact forward_insert_member_entry I valid registered unique success source target forward safe head
    · exact ⟨w, rfl, oldMember⟩

/-- Return-path family agreement recovers headers and direct body sets even when self types may differ. -/
theorem collapse_header_body_path_frame (I K : CollapseInputs V) (validI : ValidInput I) (validK : ValidInput K)
    (registeredI : ∀ v, v ∈ I.vertices) (uniqueI : I.vertices.Nodup)
    (registeredK : ∀ v, v ∈ K.vertices) (uniqueK : K.vertices.Nodup)
    {left right : CollapseState V} (leftRun : collapse I = some left) (rightRun : collapse K = some right)
    (paths : ∀ head v, NaturalMembers I head v ↔ NaturalMembers K head v) :
    left.headers = right.headers ∧ ∀ head v, v ∈ left.bodies head ↔ v ∈ right.bodies head := by
  have families : ∀ head v, TransitiveMembers left.headers head v ↔ TransitiveMembers right.headers head v := by
    intro head v
    exact (collapse_members_iff_natural I validI registeredI uniqueI leftRun head v).trans
      ((paths head v).trans (collapse_members_iff_natural K validK registeredK uniqueK rightRun head v).symm)
  have headers := header_family_ext_any_order I.jungle left.headers right.headers
    (collapse_header_strict I registeredI uniqueI leftRun) families
  have bodies : ∀ head v, v ∈ left.bodies head ↔ v ∈ right.bodies head := by
    intro head v
    rw [collapse_direct_members_exact I registeredI uniqueI leftRun,
      collapse_direct_members_exact K registeredK uniqueK rightRun, headers]
  exact ⟨headers, bodies⟩

/-- Primitive graph/path family agreement reconstructs the complete static maps. -/
theorem collapse_path_frame (I K : CollapseInputs V) (validI : ValidInput I) (validK : ValidInput K)
    (registeredI : ∀ v, v ∈ I.vertices) (uniqueI : I.vertices.Nodup)
    (registeredK : ∀ v, v ∈ K.vertices) (uniqueK : K.vertices.Nodup)
    {left right : CollapseState V} (leftRun : collapse I = some left) (rightRun : collapse K = some right)
    (paths : ∀ head v, NaturalMembers I head v ↔ NaturalMembers K head v)
    (diagonal : ∀ v, I.edge v v = K.edge v v) :
    left.headers = right.headers ∧ left.types = right.types ∧
      ∀ head v, v ∈ left.bodies head ↔ v ∈ right.bodies head := by
  obtain ⟨headers, bodies⟩ := collapse_header_body_path_frame I K validI validK registeredI uniqueI
    registeredK uniqueK leftRun rightRun paths
  refine ⟨headers, ?_, bodies⟩
  funext head
  have sameEmpty : (left.bodies head).isEmpty = (right.bodies head).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isEmpty_iff, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
    exact ⟨fun empty v member => empty v ((bodies head v).mpr member),
      fun empty v member => empty v ((bodies head v).mp member)⟩
  rw [collapse_types_exact I registeredI uniqueI leftRun head,
    collapse_types_exact K registeredK uniqueK rightRun head, sameEmpty, diagonal head]

/-- Forward insertion derives an accepted complete updated oracle with all forest data unchanged. -/
theorem forward_insert_forest_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState) (source target : V)
    (different : source ≠ target) (forward : I.jungle.Anc source target)
    (safe : ForwardSafe I oldState.headers source target) :
    ∃ newState, collapse (withBackEdge I source target true) = some newState ∧
      oldState.headers = newState.headers ∧ oldState.types = newState.types ∧
      ∀ head v, v ∈ oldState.bodies head ↔ v ∈ newState.bodies head := by
  let current := withBackEdge I source target true
  have currentValid := withEdge_insert_ancestor_valid I valid source target forward
  have reducible := (forward_insert_hu_iff_safe I valid registered unique oldRun source target forward).mpr safe
  obtain ⟨newState, newRun⟩ := (j_reducible_iff_augmented_hu current currentValid registered unique).mpr reducible
  refine ⟨newState, newRun, ?_⟩
  exact collapse_path_frame I current valid currentValid registered unique registered unique oldRun newRun
    (fun head v => (natural_members_forward_insert I valid source target forward head v).symm)
    (fun v => (withBackEdge_diagonal I source target true different v).symm)

/-- Non-tree forward removal always derives a successful updated oracle and unchanged complete forest. -/
theorem forward_remove_forest_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState) (source target : V)
    (different : source ≠ target) (forward : I.jungle.Anc source target)
    (notTree : ¬ I.jungle.realTreeEdge source target) :
    ∃ newState, collapse (withBackEdge I source target false) = some newState ∧
      oldState.headers = newState.headers ∧ oldState.types = newState.types ∧
      ∀ head v, v ∈ oldState.bodies head ↔ v ∈ newState.bodies head := by
  let current := withBackEdge I source target false
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  have oldReducible := (j_reducible_iff_augmented_hu I valid registered unique).mp ⟨oldState, oldRun⟩
  have reducible := hu_under_deletion (withEdge_remove_graph_subset I source target) oldReducible
  obtain ⟨newState, newRun⟩ := (j_reducible_iff_augmented_hu current currentValid registered unique).mpr reducible
  refine ⟨newState, newRun, ?_⟩
  exact collapse_path_frame I current valid currentValid registered unique registered unique oldRun newRun
    (fun head v => (natural_members_forward_remove I valid source target forward notTree head v).symm)
    (fun v => (withBackEdge_diagonal I source target false different v).symm)

/-- This agrees with the classifier's non-self, non-tree forward branch. -/
theorem classify_forward_ancestry (J : Jungle V) (source target : V) :
    classify J source target = .forward ↔
      source ≠ target ∧ J.Anc source target ∧ ¬ J.realTreeEdge source target := by
  rw [classify_forward_interval]
  constructor
  · rintro ⟨notTree, pre, post⟩
    have different : source ≠ target := by intro same; subst target; exact Nat.lt_irrefl _ pre
    exact ⟨different, (proper_ancestor_interval J different).mpr ⟨pre, post⟩, notTree⟩
  · rintro ⟨different, forward, notTree⟩
    exact ⟨notTree, (proper_ancestor_interval J different).mp forward⟩

@[expose] def forwardPermit (J : Jungle V) (headers : V → Option V) (source target : V) : Bool :=
  match headers target with
  | none => true
  | some head => decide (intervalAncestor J head source)

@[expose] def insertForwardMaintained (I : CollapseInputs V) (state : MaintainedState V)
    (source target : V) : Option (MaintainedState V) :=
  if forwardPermit I.jungle state.headers source target then some state else none

@[expose] def probeForwardMaintained (I : CollapseInputs V) (state : MaintainedState V)
    (source target : V) : Bool := forwardPermit I.jungle state.headers source target

/-- Forward deletion is the source's literal no-write return. -/
@[expose] def removeForwardMaintained (state : MaintainedState V) : MaintainedState V := state

omit [DecidableEq V] in
theorem forwardPermit_true_iff (I : CollapseInputs V) (headers : V → Option V) (source target : V) :
    forwardPermit I.jungle headers source target = true ↔ ForwardSafe I headers source target := by
  cases current : headers target with
  | none => simp [forwardPermit, ForwardSafe, current]
  | some head =>
    simp only [forwardPermit, current, decide_eq_true_eq]
    simp only [intervalAncestor]
    rw [← ancestor_iff_interval]
    constructor
    · intro below other link
      have same : head = other := Option.some.inj (current.symm.trans link)
      simpa [same] using below
    · intro safe
      exact safe head current

omit [DecidableEq V] in
theorem not_forward_safe_iff (I : CollapseInputs V) (headers : V → Option V) (source target : V) :
    ¬ ForwardSafe I headers source target ↔ ∃ head, headers target = some head ∧ ¬ I.jungle.Anc head source := by
  constructor
  · intro notSafe
    cases current : headers target with
    | none =>
      apply False.elim
      apply notSafe
      intro head link
      rw [current] at link
      contradiction
    | some head =>
      refine ⟨head, rfl, ?_⟩
      intro below
      apply notSafe
      intro other link
      have same : head = other := Option.some.inj (current.symm.trans link)
      simpa [same] using below
  · rintro ⟨head, link, outside⟩ safe
    exact outside (safe head link)

omit [DecidableEq V] in
theorem insertForwardMaintained_none_iff (I : CollapseInputs V) (state : MaintainedState V) (source target : V) :
    insertForwardMaintained I state source target = none ↔ ¬ ForwardSafe I state.headers source target := by
  by_cases permit : forwardPermit I.jungle state.headers source target = true
  · have safe := (forwardPermit_true_iff I state.headers source target).mp permit
    simp [insertForwardMaintained, permit, safe]
  · have denied : ¬ ForwardSafe I state.headers source target :=
      fun safe => permit ((forwardPermit_true_iff I state.headers source target).mpr safe)
    simp [insertForwardMaintained, permit, denied]

omit [DecidableEq V] in
theorem insertForwardMaintained_unchanged (I : CollapseInputs V) (state result : MaintainedState V)
    (source target : V) (executed : insertForwardMaintained I state source target = some result) : result = state := by
  unfold insertForwardMaintained at executed
  split at executed
  · exact (Option.some.inj executed).symm
  · contradiction

omit [DecidableEq V] in
theorem probeForwardMaintained_apply (I : CollapseInputs V) (state : MaintainedState V) (source target : V) :
    probeForwardMaintained I state source target = (insertForwardMaintained I state source target).isSome := by
  unfold probeForwardMaintained insertForwardMaintained
  cases forwardPermit I.jungle state.headers source target <;> rfl

/-- The actual maintained-header test rejects precisely the irreducible forward update. -/
theorem insertForwardMaintained_rejection_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (source target : V)
    (forward : I.jungle.Anc source target) :
    insertForwardMaintained I state source target = none ↔
      ¬ HUreducible (collapseGraph (withBackEdge I source target true)) none := by
  obtain ⟨oldState, oldRun, headers, _⟩ := forest
  rw [insertForwardMaintained_none_iff]
  unfold ForwardSafe
  rw [headers]
  exact not_congr (forward_insert_hu_iff_safe I valid registered unique oldRun source target forward).symm

theorem insertForwardMaintained_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state) (source target : V)
    (different : source ≠ target) (forward : I.jungle.Anc source target) (result : MaintainedState V)
    (executed : insertForwardMaintained I state source target = some result) :
    MaintainedInvariant (withBackEdge I source target true) result := by
  have same := insertForwardMaintained_unchanged I state result source target executed
  subst result
  have permit : forwardPermit I.jungle state.headers source target = true := by
    unfold insertForwardMaintained at executed
    split at executed
    · assumption
    · contradiction
  have safe := (forwardPermit_true_iff I state.headers source target).mp permit
  obtain ⟨oldState, oldRun, headers, types⟩ := invariant.1
  have oldSafe : ForwardSafe I oldState.headers source target := by
    simpa only [← headers] using safe
  obtain ⟨newState, newRun, newHeaders, newTypes, _⟩ :=
    forward_insert_forest_exact I valid registered unique oldRun source target different forward oldSafe
  exact ⟨⟨newState, newRun, headers.trans newHeaders, types.trans newTypes⟩, invariant.2⟩

theorem removeForwardMaintained_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state) (source target : V)
    (different : source ≠ target) (forward : I.jungle.Anc source target)
    (notTree : ¬ I.jungle.realTreeEdge source target) :
    MaintainedInvariant (withBackEdge I source target false) (removeForwardMaintained state) := by
  obtain ⟨oldState, oldRun, headers, types⟩ := invariant.1
  obtain ⟨newState, newRun, newHeaders, newTypes, _⟩ :=
    forward_remove_forest_exact I valid registered unique oldRun source target different forward notTree
  exact ⟨⟨newState, newRun, headers.trans newHeaders, types.trans newTypes⟩, invariant.2⟩

/-- On a forward tree path, a failed entry test is exactly a header properly below the source. -/
theorem forward_rejected_descendant (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (source target : V)
    (forward : I.jungle.Anc source target) :
    ¬ ForwardSafe I state.headers source target ↔
      ∃ head, state.headers target = some head ∧ source ≠ head ∧ I.jungle.Anc source head := by
  rw [not_forward_safe_iff]
  constructor
  · rintro ⟨head, link, outside⟩
    have headTarget := (collapse_stage_invariant I registered unique success).links target head link |>.1
    have below : I.jungle.Anc source head := by
      rcases ancestor_comparable I.jungle forward headTarget with below | above
      · exact below
      · exact False.elim (outside above)
    have different : source ≠ head := by
      intro same
      subst head
      exact outside (ancestor_refl I.jungle source)
    exact ⟨head, link, different, below⟩
  · rintro ⟨head, link, different, below⟩
    exact ⟨head, link, fun above => different (ancestor_antisymm below above)⟩

/-- Complete mathematical forward theorem, with accepted new runs derived rather than assumed. -/
theorem forward_update_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState) (source target : V)
    (classified : classify I.jungle source target = .forward) :
    (∃ newState, collapse (withBackEdge I source target false) = some newState ∧
      oldState.headers = newState.headers ∧ oldState.types = newState.types ∧
      ∀ head v, v ∈ oldState.bodies head ↔ v ∈ newState.bodies head) ∧
    (¬ ForwardSafe I oldState.headers source target ↔
      ∃ head, oldState.headers target = some head ∧ source ≠ head ∧ I.jungle.Anc source head) ∧
    (HUreducible (collapseGraph (withBackEdge I source target true)) none ↔ ForwardSafe I oldState.headers source target) ∧
    (ForwardSafe I oldState.headers source target →
      ∃ newState, collapse (withBackEdge I source target true) = some newState ∧
        oldState.headers = newState.headers ∧ oldState.types = newState.types ∧
        ∀ head v, v ∈ oldState.bodies head ↔ v ∈ newState.bodies head) ∧
    (¬ ForwardSafe I oldState.headers source target → collapse (withBackEdge I source target true) = none) := by
  obtain ⟨different, forward, notTree⟩ := (classify_forward_ancestry I.jungle source target).mp classified
  have verdict := forward_insert_hu_iff_safe I valid registered unique oldRun source target forward
  refine ⟨forward_remove_forest_exact I valid registered unique oldRun source target different forward notTree,
    forward_rejected_descendant I registered unique oldRun source target forward, verdict,
    forward_insert_forest_exact I valid registered unique oldRun source target different forward, ?_⟩
  intro denied
  cases executed : collapse (withBackEdge I source target true) with
  | none => rfl
  | some newState =>
    have reducible := (j_reducible_iff_augmented_hu (withBackEdge I source target true)
      (withEdge_insert_ancestor_valid I valid source target forward) registered unique).mp ⟨newState, executed⟩
    exact False.elim (denied (verdict.mp reducible))

/-- The abstract client snapshot includes the full graph/jungle input and all maintained arrays. -/
structure ConfigurationState (V : Type u) where
  input : CollapseInputs V
  loops : MaintainedState V

structure OperationResult (V : Type u) where
  accepted : Bool
  snapshot : ConfigurationState V

/-- Tentative fixed-jungle graph mutation is published only after the actual forward guard accepts. -/
@[expose] def forwardInsertClient (before : ConfigurationState V) (source target : V) : OperationResult V :=
  if forwardPermit before.input.jungle before.loops.headers source target then
    ⟨true, ⟨withBackEdge before.input source target true, before.loops⟩⟩
  else ⟨false, before⟩

@[expose] def forwardRemoveClient (before : ConfigurationState V) (source target : V) : OperationResult V :=
  ⟨true, ⟨withBackEdge before.input source target false, removeForwardMaintained before.loops⟩⟩

theorem forwardInsertClient_probe (before : ConfigurationState V) (source target : V) :
    (forwardInsertClient before source target).accepted = probeForwardMaintained before.input before.loops source target := by
  unfold forwardInsertClient probeForwardMaintained
  cases forwardPermit before.input.jungle before.loops.headers source target <;> rfl

/-- Every rejected forward operation returns the literal complete old snapshot. -/
theorem forwardInsertClient_rollback (before : ConfigurationState V) (source target : V)
    (rejected : (forwardInsertClient before source target).accepted = false) :
    (forwardInsertClient before source target).snapshot = before := by
  by_cases permit : forwardPermit before.input.jungle before.loops.headers source target = true
  · simp [forwardInsertClient, permit] at rejected
  · simp [forwardInsertClient, permit]

theorem forwardInsertClient_loops (before : ConfigurationState V) (source target : V) :
    (forwardInsertClient before source target).snapshot.loops = before.loops := by
  unfold forwardInsertClient
  split <;> rfl

theorem forwardInsertClient_input (before : ConfigurationState V) (source target : V)
    (accepted : (forwardInsertClient before source target).accepted = true) :
    (forwardInsertClient before source target).snapshot.input = withBackEdge before.input source target true := by
  by_cases permit : forwardPermit before.input.jungle before.loops.headers source target = true
  · simp [forwardInsertClient, permit]
  · simp [forwardInsertClient, permit] at accepted

theorem forwardInsertClient_verdict (before : ConfigurationState V) (valid : ValidInput before.input)
    (registered : ∀ v, v ∈ before.input.vertices) (unique : before.input.vertices.Nodup)
    (forest : ForestExact before.input before.loops) (source target : V)
    (forward : before.input.jungle.Anc source target) :
    (forwardInsertClient before source target).accepted = true ↔
      HUreducible (collapseGraph (withBackEdge before.input source target true)) none := by
  rw [forwardInsertClient_probe]
  change forwardPermit before.input.jungle before.loops.headers source target = true ↔ _
  rw [forwardPermit_true_iff]
  obtain ⟨oldState, oldRun, headers, _⟩ := forest
  unfold ForwardSafe
  rw [headers]
  exact (forward_insert_hu_iff_safe before.input valid registered unique oldRun source target forward).symm

theorem forwardInsertClient_invariant (before : ConfigurationState V) (valid : ValidInput before.input)
    (registered : ∀ v, v ∈ before.input.vertices) (unique : before.input.vertices.Nodup)
    (invariant : MaintainedInvariant before.input before.loops) (source target : V)
    (different : source ≠ target) (forward : before.input.jungle.Anc source target)
    (accepted : (forwardInsertClient before source target).accepted = true) :
    MaintainedInvariant (forwardInsertClient before source target).snapshot.input
      (forwardInsertClient before source target).snapshot.loops := by
  rw [forwardInsertClient_input before source target accepted, forwardInsertClient_loops]
  have permit : forwardPermit before.input.jungle before.loops.headers source target = true :=
    (forwardInsertClient_probe before source target).symm.trans accepted
  have executed : insertForwardMaintained before.input before.loops source target = some before.loops := by
    simp [insertForwardMaintained, permit]
  exact insertForwardMaintained_invariant before.input valid registered unique before.loops invariant source target
    different forward before.loops executed

theorem forwardRemoveClient_invariant (before : ConfigurationState V) (valid : ValidInput before.input)
    (registered : ∀ v, v ∈ before.input.vertices) (unique : before.input.vertices.Nodup)
    (invariant : MaintainedInvariant before.input before.loops) (source target : V)
    (different : source ≠ target) (forward : before.input.jungle.Anc source target)
    (notTree : ¬ before.input.jungle.realTreeEdge source target) :
    MaintainedInvariant (forwardRemoveClient before source target).snapshot.input
      (forwardRemoveClient before source target).snapshot.loops :=
  removeForwardMaintained_invariant before.input valid registered unique before.loops invariant source target different forward notTree

/-- Both actual forward clients preserve R1--R3; rejection and unchanged arrays are literal equalities. -/
theorem forward_clients_exact (before : ConfigurationState V) (valid : ValidInput before.input)
    (registered : ∀ v, v ∈ before.input.vertices) (unique : before.input.vertices.Nodup)
    (invariant : MaintainedInvariant before.input before.loops) (source target : V)
    (classified : classify before.input.jungle source target = .forward) :
    (forwardRemoveClient before source target).accepted = true ∧
    (forwardRemoveClient before source target).snapshot.loops = before.loops ∧
    MaintainedInvariant (forwardRemoveClient before source target).snapshot.input
      (forwardRemoveClient before source target).snapshot.loops ∧
    (forwardInsertClient before source target).snapshot.loops = before.loops ∧
    ((forwardInsertClient before source target).accepted = true ↔
      HUreducible (collapseGraph (withBackEdge before.input source target true)) none) ∧
    ((forwardInsertClient before source target).accepted = false →
      (forwardInsertClient before source target).snapshot = before) ∧
    ((forwardInsertClient before source target).accepted = true →
      MaintainedInvariant (forwardInsertClient before source target).snapshot.input
        (forwardInsertClient before source target).snapshot.loops) := by
  obtain ⟨different, forward, notTree⟩ := (classify_forward_ancestry before.input.jungle source target).mp classified
  exact ⟨rfl, rfl,
    forwardRemoveClient_invariant before valid registered unique invariant source target different forward notTree,
    forwardInsertClient_loops before source target,
    forwardInsertClient_verdict before valid registered unique invariant.1 source target forward,
    forwardInsertClient_rollback before source target,
    forwardInsertClient_invariant before valid registered unique invariant source target different forward⟩

/-- The source accept funnel performs an empty overlay commit in the forward branch. -/
theorem forward_empty_commit (I : CollapseInputs V) (state : MaintainedState V) :
    commitOverlay emptyOverlay [] (fun v => I.edge v v) state = state := rfl

theorem insertForwardMaintained_empty_commit (I : CollapseInputs V) (state : MaintainedState V)
    (source target : V) :
    insertForwardMaintained I state source target =
      if forwardPermit I.jungle state.headers source target then
        some (commitOverlay emptyOverlay [] (fun v => (withBackEdge I source target true).edge v v) state)
      else none := rfl

/-- Checking the immediate parent is equivalent to checking every enclosing loop header. -/
theorem forward_safe_all_loops (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (source target : V) :
    ForwardSafe I state.headers source target ↔
      ∀ head, TransitiveMembers state.headers head target → I.jungle.Anc head source := by
  constructor
  · intro safe head member
    obtain ⟨parent, link⟩ := transitive_members_has_parent state.headers member
    have above := safe parent link
    rcases transitive_members_parent_cases state.headers link member with same | outer
    · simpa [same] using above
    · exact ancestor_trans (augmented_dominator_ancestor I valid head parent
        (collapse_header_dominance I registered unique success outer)) above
  · intro safe head link
    exact safe head (TransitiveMembers.direct link)

/-- The exact source wording: some loop containing the target has a header outside the source's ancestor chain. -/
theorem forward_rejected_loop_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (source target : V) :
    ¬ ForwardSafe I state.headers source target ↔
      ∃ head, TransitiveMembers state.headers head target ∧ ¬ I.jungle.Anc head source := by
  constructor
  · intro denied
    obtain ⟨head, link, outside⟩ := (not_forward_safe_iff I state.headers source target).mp denied
    exact ⟨head, TransitiveMembers.direct link, outside⟩
  · rintro ⟨head, member, outside⟩ safe
    exact outside ((forward_safe_all_loops I valid registered unique success source target).mp safe head member)

end LNF.Reducible
