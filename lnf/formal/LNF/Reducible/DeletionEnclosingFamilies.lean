module

public import LNF.Reducible.DeletionRootState
import LNF.Reducible.DeletionSweepGroups

public section

/-! Fixed-jungle enclosing-family semantics beyond the root case. Real
entry closure and first/last deleted-edge occurrences localize every lost
natural member to the computed innermost common-header family. All other
old direct links remain current-natural. Entire proper inner groups and
first-sweep retained groups are certified at enclosing levels; no desired
current forest or accepted current oracle is assumed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- Any real local walk into a represented family either starts in the
family or reaches its single entry header through CURRENT real edges. -/
theorem familyEntries_walk_entry (I : CollapseInputs V) (headers : V → Option V)
    (entries : FamilyEntries I headers) (region : V → Prop) (head : V) {a b : V}
    (walk : Reach (inside (fun x y => I.edge x y = true) region) a b)
    (member : TransitiveMembers headers head b) :
    TransitiveMembers headers head a ∨ Reach (inside (fun x y => I.edge x y = true) region) a head := by
  revert member
  induction walk with
  | refl => intro member; exact Or.inl member
  | @tail left right history edge ih =>
      intro member
      by_cases same : left = head
      · exact Or.inr (by simpa only [same] using history)
      · exact ih (entries head left right edge.2.2 same member)

/-- A vertex above the deleted target cannot lose its old natural return
on a fixed jungle. Bypass to the LAST occurrence's current suffix by the
surviving tree path, including the target-equals-start case. -/
theorem fixedDeletion_tree_ancestor_return (I : CollapseInputs V) (valid : ValidInput I)
    (source target : V) (notTree : ¬ I.jungle.realTreeEdge source target) {outer vertex : V}
    (targetBelow : I.jungle.Anc vertex target) (natural : NaturalMembers I outer vertex) :
    NaturalMembers (withBackEdge I source target false) outer vertex := by
  let current := withBackEdge I source target false
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  rcases deletion_inside_return_last_cases I current source target (by intro a b; rfl)
    (I.jungle.Anc outer) natural.2.2 with survives | ⟨before, deleted, after⟩
  · exact ⟨natural.1, natural.2.1, survives⟩
  · exact ⟨natural.1, natural.2.1,
      reach_trans (tree_path_inside (configurationOfInput current currentValid) natural.2.1 targetBelow) after⟩

/-- EVERY lost natural member, at ANY old enclosing header, belongs to
the computed innermost old common-header family. Real current entry paths
plus the current suffix provide a bypass for every outside vertex. -/
theorem common_header_lost_natural_member (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    {outer vertex : V} (natural : NaturalMembers I outer vertex)
    (lost : ¬ NaturalMembers (withBackEdge I source target false) outer vertex) :
    TransitiveMembers state.headers head vertex := by
  classical
  let current := withBackEdge I source target false
  have proper := (collapse_stage_invariant I registered unique success).links
  have common : Reach (HeaderEdge state.headers) outer source ∧ Reach (HeaderEdge state.headers) outer target := by
    by_cases common : Reach (HeaderEdge state.headers) outer source ∧ Reach (HeaderEdge state.headers) outer target
    · exact common
    · exact False.elim (lost ((header_not_common_natural_remove I registered unique success source target outer common vertex).mpr natural))
  have chain := nearestCommonHeader_nearest I.jungle state.headers strict source target head found common.1 common.2
  have ancestry : ∀ {a b : V}, Reach (HeaderEdge state.headers) a b → I.jungle.Anc a b := by
    intro a b walk
    induction walk with
    | refl => exact ancestor_refl I.jungle _
    | tail history link ih => exact ancestor_trans ih (proper _ _ link).1
  have above : I.jungle.Anc outer head := ancestry chain
  have targetBelow := (nearestCommonHeader_geometry I.jungle state.headers strict (fun v p link => (proper v p link).1)
    source target head found).2
  have sourceMember : TransitiveMembers state.headers head source :=
    (header_members_iff_transitive I.jungle state.headers (fun p v link => strict v p link) head source).mp
      ⟨nearestCommonHeader_not_source_of_outside I.jungle state.headers strict (fun v p link => (proper v p link).1)
        source target head outside found, (nearestCommonHeader_found I.jungle state.headers strict source target head found).1⟩
  have boundary := fixedDeletion_entries_back I valid registered unique success source target
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  rcases deletion_inside_return_first_cases I current source target (by intro a b; rfl)
    (I.jungle.Anc outer) natural.2.2 with survives | ⟨before, deleted, after⟩
  · exact False.elim (lost ⟨natural.1, natural.2.1, survives⟩)
  · rcases familyEntries_walk_entry current state.headers boundary.1 (I.jungle.Anc outer) head before sourceMember with member | entry
    · exact member
    · rcases deletion_inside_return_last_cases I current source target (by intro a b; rfl)
        (I.jungle.Anc outer) natural.2.2 with survives | ⟨earlier, last, suffix⟩
      · exact False.elim (lost ⟨natural.1, natural.2.1, survives⟩)
      · exact False.elim (lost ⟨natural.1, natural.2.1,
          reach_trans entry (reach_trans (tree_path_inside (configurationOfInput current currentValid) above targetBelow) suffix)⟩)

/-- Outside the original innermost family, EVERY natural family is unchanged,
including enclosing heads themselves. This is whole-graph path semantics. -/
theorem common_header_outside_natural_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (outer vertex : V) (notMember : ¬ TransitiveMembers state.headers head vertex) :
    NaturalMembers (withBackEdge I source target false) outer vertex ↔ NaturalMembers I outer vertex := by
  classical
  constructor
  · intro natural
    exact ⟨natural.1, natural.2.1, reach_mono (fun a b edge =>
      ⟨edge.1, edge.2.1, withEdge_remove_mono I source target a b edge.2.2⟩) natural.2.2⟩
  · intro natural
    by_cases current : NaturalMembers (withBackEdge I source target false) outer vertex
    · exact current
    · exact False.elim (notMember (common_header_lost_natural_member I valid registered unique success strict source target head
        found outside notTree natural current))

/-- Every old direct link whose parent is NOT the computed common header
has a genuine current natural return. Proper inner and outside-group cases
are both derived; no all-links-correct postcondition is supplied. -/
theorem common_header_nonhead_link_natural (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    {parent vertex : V} (link : state.headers vertex = some parent) (different : parent ≠ head) :
    NaturalMembers (withBackEdge I source target false) parent vertex := by
  by_cases member : TransitiveMembers state.headers head vertex
  · have nested : TransitiveMembers state.headers head parent := by
      cases member with
      | direct directLink => exact False.elim (different (Option.some.inj (link.symm.trans directLink)))
      | @inner between vertex prior last =>
          have same : parent = between := Option.some.inj (link.symm.trans last)
          subst parent
          exact prior
    exact (common_header_inner_members_exact I valid registered unique success strict source target head found nested vertex).mp
      (TransitiveMembers.direct link)
  · exact (common_header_outside_natural_iff I valid registered unique success strict source target head found outside notTree parent vertex member).mpr
      (collapse_members_return I valid registered unique success (TransitiveMembers.direct link))

/-- The original common head itself keeps its current return to every old
containing header. This certifies shared first-level retained groups above h. -/
theorem common_header_enclosing_anchor_natural (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (notTree : ¬ I.jungle.realTreeEdge source target) {outer : V}
    (nested : TransitiveMembers state.headers outer head) :
    NaturalMembers (withBackEdge I source target false) outer head := by
  have proper := (collapse_stage_invariant I registered unique success).links
  have targetBelow := (nearestCommonHeader_geometry I.jungle state.headers strict (fun v p link => (proper v p link).1)
    source target head found).2
  exact fixedDeletion_tree_ancestor_return I valid source target notTree targetBelow
    (collapse_members_return I valid registered unique success nested)

/-- A whole original member is current-natural at ANY enclosing level
exactly when its frozen original-h representative is. Correct inherited
inner families come from computed NCA and old collapse. -/
theorem common_header_enclosing_query_natural_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (notTree : ¬ I.jungle.realTreeEdge source target) {outer vertex : V}
    (above : I.jungle.Anc outer head) (member : TransitiveMembers state.headers head vertex) :
    NaturalMembers (withBackEdge I source target false) outer vertex ↔
      NaturalMembers (withBackEdge I source target false) outer (findLoopHead I.jungle state.headers strict vertex head) := by
  let current := withBackEdge I source target false
  let key := findLoopHead I.jungle state.headers strict vertex head
  have proper := (collapse_stage_invariant I registered unique success).links
  have headed : state.headers key = some head := findLoopHead_member_parent I.jungle state.headers strict head member
  have geometry := proper key head headed
  have keyNotOuter : key ≠ outer := by
    intro same
    have reverse : I.jungle.Anc key head := by rw [same]; exact above
    exact geometry.2 (ancestor_antisymm geometry.1 reverse)
  constructor
  · intro natural
    obtain ⟨n, run, result⟩ := findLoopHead_run I.jungle state.headers strict vertex head
    have below : I.jungle.Anc key vertex := climbRun_subtree (fun v p link => (proper v p link).1) run
    exact natural_members_tree_ancestor current (withEdge_remove_non_tree_valid I valid source target notTree)
      (ancestor_trans above geometry.1) keyNotOuter below natural
  · intro keyNatural
    rcases findLoopHead_owns_source I.jungle state.headers strict vertex head with same | group
    · simpa only [same] using keyNatural
    · have inherited := (common_header_inner_members_exact I valid registered unique success strict source target head found
        (TransitiveMembers.direct headed) vertex).mp group
      exact natural_members_nested current keyNatural inherited

/-- Every proper original group inherits a representative's current return
at ANY assigned parent, including all old members, not just its raw key. -/
theorem common_header_original_group_at_parent (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    {key parent vertex : V} (headed : state.headers key = some head)
    (natural : NaturalMembers (withBackEdge I source target false) parent key)
    (group : vertex = key ∨ TransitiveMembers state.headers key vertex) :
    NaturalMembers (withBackEdge I source target false) parent vertex := by
  rcases group with same | member
  · subst vertex; exact natural
  · exact natural_members_nested (withBackEdge I source target false) natural
      ((common_header_inner_members_exact I valid registered unique success strict source target head found
        (TransitiveMembers.direct headed) vertex).mp member)

/-- ALL whole groups retained by the ACTUAL first sweep stay natural at
EVERY old enclosing header, even when a shared visited body prevents them
being popped again during ascent. No later current-family promise is needed. -/
theorem common_header_first_body_at_enclosing (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (notTree : ¬ I.jungle.realTreeEdge source target)
    (remaining : List V) {swept : DeletionSweepState V} {n : Nat}
    (run : DeletionSweepRun (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head
      (initializeDeletionSweep (withBackEdge I source target false)
        (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining) swept n)
    (empty : swept.queue = []) {outer vertex : V} (nested : TransitiveMembers state.headers outer head)
    (captured : DeletionSweepGroupMembership state.headers (fun key => key ∈ swept.body) vertex) :
    NaturalMembers (withBackEdge I source target false) outer vertex := by
  have atHead := (common_header_initial_sweep_run_groups_exact I valid registered unique success strict source target head found notTree
    remaining run empty vertex).mp captured
  exact natural_members_nested (withBackEdge I source target false)
    (common_header_enclosing_anchor_natural I valid registered unique success strict source target head found notTree nested) atHead

end LNF.Reducible
