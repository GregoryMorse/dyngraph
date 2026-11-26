module

import LNF.Reducible.DeletionSweepGroups
public import LNF.Reducible.Noop
import LNF.Reducible.Deletion

public section

/-! The deletion dispatcher's actual inclusive header-chain scan and first
matching ascent. Strict ranks prove termination; operational runs count
parent reads. Common-header selection is computed, including both endpoints,
not supplied as a desired NCA or an initial-pending correctness premise. -/

set_option autoImplicit false

namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u}

/-- The source ancX scan includes x itself and stops at NONE. -/
@[expose] def headerChain (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers) (source : V) : List V :=
  match _link : headers source with
  | none => [source]
  | some parent => source :: headerChain J headers strict parent
termination_by J.pre (some source)
decreasing_by exact strict source parent _link

/-- Membership is exactly reflexive header ancestry, with no desired chain premise. -/
theorem headerChain_mem (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source key : V) : key ∈ headerChain J headers strict source ↔ Reach (HeaderEdge headers) key source := by
  cases link : headers source with
  | none =>
    rw [headerChain, link]
    constructor
    · intro included
      have same := List.mem_singleton.mp included
      subst key
      exact Reach.refl
    · intro history
      have same := header_root_ancestor headers link history
      subst key
      exact List.mem_singleton.mpr rfl
  | some parent =>
    rw [headerChain, link]
    constructor
    · intro included
      rcases List.mem_cons.mp included with same | earlier
      · subst key
        exact Reach.refl
      · exact Reach.tail ((headerChain_mem J headers strict parent key).mp earlier) link
    · intro history
      classical
      by_cases same : key = source
      · subst key
        exact List.mem_cons_self
      · obtain ⟨before, edge, previous⟩ := header_reach_step headers key source same history
        have sameParent : before = parent := Option.some.inj (edge.symm.trans link)
        subst before
        exact List.mem_cons.mpr (Or.inr ((headerChain_mem J headers strict parent key).mpr previous))
termination_by J.pre (some source)
decreasing_by all_goals exact strict source parent link

/-- No header entry is read twice by the inclusive chain scan. -/
theorem headerChain_nodup (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source : V) : (headerChain J headers strict source).Nodup := by
  cases link : headers source with
  | none => rw [headerChain, link]; simp
  | some parent =>
    rw [headerChain, link]
    apply List.nodup_cons.mpr
    refine ⟨?_, headerChain_nodup J headers strict parent⟩
    intro repeated
    have history := (headerChain_mem J headers strict parent source).mp repeated
    have weak := header_reach_pre J headers (fun p v edge => strict v p edge) history
    have earlier := strict source parent link
    omega
termination_by J.pre (some source)
decreasing_by all_goals exact strict source parent link

/-- An actual scan-length bound, not an assertion about an efficient backend. -/
theorem headerChain_length_bound (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source : V) : (headerChain J headers strict source).length ≤ J.pre (some source) + 1 := by
  cases link : headers source with
  | none => rw [headerChain, link]; simp
  | some parent =>
    rw [headerChain, link, List.length_cons]
    have bound := headerChain_length_bound J headers strict parent
    have earlier := strict source parent link
    omega
termination_by J.pre (some source)
decreasing_by all_goals exact strict source parent link

@[expose] def HeaderSearchRank (J : Jungle V) : Option V → Nat
  | none => 0
  | some v => J.pre (some v) + 1

theorem headerSearchRank_parent (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (v : V) : HeaderSearchRank J (headers v) < HeaderSearchRank J (some v) := by
  cases link : headers v with
  | none => simp [HeaderSearchRank]
  | some parent =>
    have earlier := strict v parent link
    simp only [HeaderSearchRank]
    omega

/-- Exactly the source first-match ascent, including the final NONE read. -/
@[expose] def seekHeader (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (accepts : V → Prop) [DecidablePred accepts] (current : Option V) : Option V :=
  match current with
  | none => none
  | some v => if accepts v then some v else seekHeader J headers strict accepts (headers v)
termination_by HeaderSearchRank J current
decreasing_by exact headerSearchRank_parent J headers strict v

theorem seekHeader_none (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (accepts : V → Prop) [DecidablePred accepts] : seekHeader J headers strict accepts none = none := by rw [seekHeader]

theorem seekHeader_found (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (accepts : V → Prop) [DecidablePred accepts] (v : V) (good : accepts v) :
    seekHeader J headers strict accepts (some v) = some v := by rw [seekHeader, if_pos good]

theorem seekHeader_step (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (accepts : V → Prop) [DecidablePred accepts] (v : V) (bad : ¬ accepts v) :
    seekHeader J headers strict accepts (some v) = seekHeader J headers strict accepts (headers v) := by
  rw [seekHeader, if_neg bad]

inductive HeaderSeekRun (headers : V → Option V) (accepts : V → Prop) : Option V → Option V → Nat → Prop where
  | empty : HeaderSeekRun headers accepts none none 0
  | found {v : V} : accepts v → HeaderSeekRun headers accepts (some v) (some v) 0
  | step {v : V} {result : Option V} {n : Nat} : ¬ accepts v → HeaderSeekRun headers accepts (headers v) result n →
      HeaderSeekRun headers accepts (some v) result (n + 1)

/-- The total computed search has an actual operational run and parent-read bound. -/
theorem seekHeader_run (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (accepts : V → Prop) [DecidablePred accepts] (current : Option V) :
    ∃ n, HeaderSeekRun headers accepts current (seekHeader J headers strict accepts current) n ∧
      n + HeaderSearchRank J (seekHeader J headers strict accepts current) ≤ HeaderSearchRank J current := by
  cases current with
  | none =>
    rw [seekHeader_none]
    exact ⟨0, HeaderSeekRun.empty, Nat.le_refl _⟩
  | some v =>
    by_cases good : accepts v
    · rw [seekHeader_found J headers strict accepts v good]
      exact ⟨0, HeaderSeekRun.found good, by simp only [Nat.zero_add, Nat.le_refl]⟩
    · rw [seekHeader_step J headers strict accepts v good]
      obtain ⟨n, run, bound⟩ := seekHeader_run J headers strict accepts (headers v)
      have earlier := headerSearchRank_parent J headers strict v
      refine ⟨n + 1, HeaderSeekRun.step good run, ?_⟩
      omega
termination_by HeaderSearchRank J current
decreasing_by exact headerSearchRank_parent J headers strict v

theorem headerSeekRun_none_start {headers : V → Option V} {accepts : V → Prop}
    {result : Option V} {n : Nat} (run : HeaderSeekRun headers accepts none result n) : result = none ∧ n = 0 := by
  cases run
  exact ⟨rfl, rfl⟩

/-- The selected real header passes the actual test and lies on the scanned chain. -/
theorem headerSeekRun_found {headers : V → Option V} {accepts : V → Prop}
    {current result : Option V} {n : Nat} (run : HeaderSeekRun headers accepts current result n)
    (source head : V) (initial : current = some source) (final : result = some head) :
    accepts head ∧ Reach (HeaderEdge headers) head source := by
  induction run generalizing source with
  | empty => contradiction
  | @found key good =>
    have sameSource : key = source := Option.some.inj initial
    have sameHead : key = head := Option.some.inj final
    subst source
    subst head
    exact ⟨good, Reach.refl⟩
  | @step key outcome count bad before ih =>
    have same : key = source := Option.some.inj initial
    subst source
    cases link : headers key with
    | none =>
      rw [link] at before
      have empty := (headerSeekRun_none_start before).1
      rw [empty] at final
      contradiction
    | some parent =>
      obtain ⟨good, history⟩ := ih parent link final
      exact ⟨good, Reach.tail history link⟩

/-- Any acceptable ancestor is retained above the first selected header.
This proves minimality as well as existence, without an NCA premise. -/
theorem headerSeekRun_preserves_anchor {headers : V → Option V} {accepts : V → Prop}
    {current result : Option V} {n : Nat} (run : HeaderSeekRun headers accepts current result n)
    (anchor source : V) (initial : current = some source)
    (history : Reach (HeaderEdge headers) anchor source) (good : accepts anchor) :
    ∃ selected, result = some selected ∧ Reach (HeaderEdge headers) anchor selected := by
  induction run generalizing source with
  | empty => contradiction
  | @found key _ =>
    have same : key = source := Option.some.inj initial
    subst source
    exact ⟨key, rfl, history⟩
  | @step key outcome count bad before ih =>
    have same : key = source := Option.some.inj initial
    subst source
    have different : anchor ≠ key := by
      intro same
      subst anchor
      exact bad good
    obtain ⟨parent, link, earlier⟩ := header_reach_step headers anchor key different history
    exact ih parent link earlier

variable [DecidableEq V]

/-- Source nearest-common-header computation: inclusive ancX, then ascend y. -/
@[expose] def nearestCommonHeader (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) : Option V :=
  seekHeader J headers strict (fun key => key ∈ headerChain J headers strict source) (some target)

/-- The actual result is a common header ancestor of both endpoints. -/
theorem nearestCommonHeader_found (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target head : V) (found : nearestCommonHeader J headers strict source target = some head) :
    Reach (HeaderEdge headers) head source ∧ Reach (HeaderEdge headers) head target := by
  obtain ⟨n, run, _⟩ := seekHeader_run J headers strict (fun key => key ∈ headerChain J headers strict source) (some target)
  obtain ⟨member, history⟩ := headerSeekRun_found run target head rfl found
  exact ⟨(headerChain_mem J headers strict source head).mp member, history⟩

/-- Every common header is an ancestor of the computed nearest common header. -/
theorem nearestCommonHeader_nearest (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target head : V) (found : nearestCommonHeader J headers strict source target = some head)
    {anchor : V} (left : Reach (HeaderEdge headers) anchor source) (right : Reach (HeaderEdge headers) anchor target) :
    Reach (HeaderEdge headers) anchor head := by
  obtain ⟨n, run, _⟩ := seekHeader_run J headers strict (fun key => key ∈ headerChain J headers strict source) (some target)
  obtain ⟨selected, present, history⟩ := headerSeekRun_preserves_anchor run anchor target rfl right
    ((headerChain_mem J headers strict source anchor).mpr left)
  have same : selected = head := Option.some.inj (present.symm.trans found)
  subst selected
  exact history

/-- NONE is exactly absence of any common inclusive header ancestor. -/
theorem nearestCommonHeader_none_iff (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) : nearestCommonHeader J headers strict source target = none ↔
      ∀ anchor, ¬ (Reach (HeaderEdge headers) anchor source ∧ Reach (HeaderEdge headers) anchor target) := by
  constructor
  · intro empty anchor common
    obtain ⟨n, run, _⟩ := seekHeader_run J headers strict (fun key => key ∈ headerChain J headers strict source) (some target)
    obtain ⟨selected, present, _⟩ := headerSeekRun_preserves_anchor run anchor target rfl common.2
      ((headerChain_mem J headers strict source anchor).mpr common.1)
    change nearestCommonHeader J headers strict source target = some selected at present
    rw [empty] at present
    contradiction
  · intro absent
    cases result : nearestCommonHeader J headers strict source target with
    | none => rfl
    | some head => exact False.elim (absent head (nearestCommonHeader_found J headers strict source target head result))

/-- Proper source links give the computed header's actual current DFS geometry. -/
theorem nearestCommonHeader_geometry (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (proper : ∀ v p, headers v = some p → J.Anc p v) (source target head : V)
    (found : nearestCommonHeader J headers strict source target = some head) : J.Anc head source ∧ J.Anc head target := by
  have paths := nearestCommonHeader_found J headers strict source target head found
  exact ⟨reach_simulate (fun a b edge => proper b a edge) paths.1,
    reach_simulate (fun a b edge => proper b a edge) paths.2⟩

/-- At a proper common header the frozen source representative is actually
headed there. The h=x endpoint case requires a reachable-caller proof. -/
theorem nearestCommonHeader_pending_guard (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target head : V) (found : nearestCommonHeader J headers strict source target = some head) :
    head = source ∨ headers (findLoopHead J headers strict source head) = some head := by
  by_cases same : head = source
  · exact Or.inl same
  · have member := (header_members_iff_transitive J headers (fun p v edge => strict v p edge) head source).mp
      ⟨same, (nearestCommonHeader_found J headers strict source target head found).1⟩
    exact Or.inr (findLoopHead_member_parent J headers strict head member)

/-- Equal committed maps give the same computed inclusive common header. -/
theorem nearestCommonHeader_headers_congr (J : Jungle V) (left right : V → Option V)
    (strict : StrictHeaders J left) (otherStrict : StrictHeaders J right) (same : left = right)
    (source target : V) : nearestCommonHeader J left strict source target = nearestCommonHeader J right otherStrict source target := by
  cases same
  rfl

/-- An inclusive scan can return NONE only for distinct endpoints. -/
theorem nearestCommonHeader_none_ne (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (source target : V)
    (empty : nearestCommonHeader J headers strict source target = none) : source ≠ target := by
  intro same
  subst target
  exact (nearestCommonHeader_none_iff J headers strict source source).mp empty source ⟨Reach.refl, Reach.refl⟩

/-- A head outside the endpoints' common header ancestry has no old natural
return using the deleted edge. The proof tracks both actual return suffixes. -/
theorem header_not_common_natural_remove (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (source target : V)
    (head : V) (notCommon : ¬ (Reach (HeaderEdge state.headers) head source ∧ Reach (HeaderEdge state.headers) head target))
    (v : V) :
    NaturalMembers (withBackEdge I source target false) head v ↔ NaturalMembers I head v := by
  constructor
  · intro member
    exact ⟨member.1, member.2.1, reach_mono (fun a b edge =>
      ⟨edge.1, edge.2.1, withEdge_remove_mono I source target a b edge.2.2⟩) member.2.2⟩
  · intro member
    let E := fun a b => I.edge a b = true
    let region := I.jungle.Anc head
    let corridor := fun w => region w ∧ Reach (inside E region) w head
    have toHeader : ∀ key, region key → Reach (inside E region) key head → Reach (HeaderEdge state.headers) head key := by
      intro key below returns
      by_cases same : key = head
      · subst key
        exact Reach.refl
      · exact transitive_members_reach (natural_members_captured I registered unique success
          (⟨same, below, returns⟩ : NaturalMembers I head key))
    have walk : Reach (inside E corridor) v head := reach_inside_of_returns E region corridor head
      (fun w below returns => ⟨below, returns⟩) member.2.2 Reach.refl
    refine ⟨member.1, member.2.1, ?_⟩
    change Reach (inside (fun a b => (withBackEdge I source target false).edge a b = true) region) v head
    rw [withEdge_remove_real]
    apply reach_simulate (walk := walk)
    intro a b edge
    rcases edge with ⟨⟨sourceBelow, sourceReturns⟩, ⟨targetBelow, targetReturns⟩, old⟩
    by_cases changed : a = source ∧ b = target
    · obtain ⟨sameSource, sameTarget⟩ := changed
      subst a
      subst b
      exact False.elim (notCommon ⟨toHeader source sourceBelow sourceReturns, toHeader target targetBelow targetReturns⟩)
    · exact reach_edge ⟨sourceBelow, targetBelow, old, changed⟩

/-- The actual no-common-header dispatch return preserves all natural
families for a fixed-jungle deletion. No updated oracle is assumed. -/
theorem common_header_none_natural_remove (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V)
    (empty : nearestCommonHeader I.jungle state.headers strict source target = none) (head v : V) :
    NaturalMembers (withBackEdge I source target false) head v ↔ NaturalMembers I head v :=
  header_not_common_natural_remove I registered unique success source target head
    ((nearestCommonHeader_none_iff I.jungle state.headers strict source target).mp empty head) v

/-- The source no-common-header early return preserves the entire actual
forest for non-tree deletion. Updated acceptance is derived from old HU. -/
theorem common_header_none_remove_forest_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState)
    (strict : StrictHeaders I.jungle oldState.headers) (source target : V)
    (empty : nearestCommonHeader I.jungle oldState.headers strict source target = none)
    (notTree : ¬ I.jungle.realTreeEdge source target) :
    ∃ newState, collapse (withBackEdge I source target false) = some newState ∧
      oldState.headers = newState.headers ∧ oldState.types = newState.types ∧
      ∀ head v, v ∈ oldState.bodies head ↔ v ∈ newState.bodies head := by
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  have oldHU := (j_reducible_iff_augmented_hu I valid registered unique).mp ⟨oldState, oldRun⟩
  have reducible := hu_under_deletion (withEdge_remove_graph_subset I source target) oldHU
  obtain ⟨newState, newRun⟩ := (j_reducible_iff_augmented_hu (withBackEdge I source target false)
    currentValid registered unique).mpr reducible
  have different := nearestCommonHeader_none_ne I.jungle oldState.headers strict source target empty
  refine ⟨newState, newRun, ?_⟩
  exact collapse_path_frame I (withBackEdge I source target false) valid currentValid
    registered unique registered unique oldRun newRun
    (fun head v => (common_header_none_natural_remove I registered unique oldRun strict source target empty head v).symm)
    (fun v => (withBackEdge_diagonal I source target false different v).symm)

/-- The literal unchanged state has full current R1--R3 and exact counters
in this dispatcher return branch, with no new-oracle acceptance premise. -/
theorem common_header_none_remove_maintained_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (source target : V)
    (empty : nearestCommonHeader I.jungle state.headers
      (maintained_strict_headers I registered unique state invariant.1) source target = none)
    (notTree : ¬ I.jungle.realTreeEdge source target) :
    MaintainedInvariant (withBackEdge I source target false) state := by
  obtain ⟨oldState, oldRun, headers, types⟩ := invariant.1
  have oldStrict : StrictHeaders I.jungle oldState.headers := fun v p edge => collapse_header_strict I registered unique oldRun p v edge
  have same := nearestCommonHeader_headers_congr I.jungle state.headers oldState.headers
    (maintained_strict_headers I registered unique state invariant.1) oldStrict headers source target
  have oldEmpty := same.symm.trans empty
  obtain ⟨newState, newRun, newHeaders, newTypes, _⟩ := common_header_none_remove_forest_exact I valid registered unique
    oldRun oldStrict source target oldEmpty notTree
  exact ⟨⟨newState, newRun, headers.trans newHeaders, types.trans newTypes⟩, invariant.2⟩

/-- The back-cross branch starts at y's parent and seeks the first header
whose current DFS subtree contains x. Equality is included in the test. -/
@[expose] def firstAncestorHeader (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) : Option V :=
  seekHeader J headers strict (fun head => intervalAncestor J head source) (headers target)

omit [DecidableEq V] in
/-- The actual back-cross selection is a proper target header and a current
DFS ancestor of the source. It does not assume a source pending guard. -/
theorem firstAncestorHeader_found (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target head : V) (found : firstAncestorHeader J headers strict source target = some head) :
    TransitiveMembers headers head target ∧ J.Anc head source := by
  cases link : headers target with
  | none =>
    simp only [firstAncestorHeader, link, seekHeader_none] at found
    contradiction
  | some parent =>
    have selected : seekHeader J headers strict (fun key => intervalAncestor J key source) (some parent) = some head := by
      simpa only [firstAncestorHeader, link] using found
    obtain ⟨n, run, _⟩ := seekHeader_run J headers strict (fun key => intervalAncestor J key source) (some parent)
    obtain ⟨accepted, history⟩ := headerSeekRun_found run parent head rfl selected
    have member : TransitiveMembers headers head target := by
      have path := Reach.tail history link
      have order := header_reach_pre J headers (fun p v edge => strict v p edge) history
      have last := strict target parent link
      apply (header_members_iff_transitive J headers (fun p v edge => strict v p edge) head target).mp
      refine ⟨?_, path⟩
      intro same
      subst head
      omega
    exact ⟨member, (ancestor_iff_interval J head source).mpr accepted⟩

omit [DecidableEq V] in
/-- Every acceptable proper target header lies above the computed first match. -/
theorem firstAncestorHeader_nearest (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target head : V) (found : firstAncestorHeader J headers strict source target = some head)
    {anchor : V} (member : TransitiveMembers headers anchor target) (ancestor : J.Anc anchor source) :
    Reach (HeaderEdge headers) anchor head := by
  have rank := transitive_members_strict J headers (fun p v edge => strict v p edge) member
  have different : anchor ≠ target := by intro same; subst anchor; omega
  obtain ⟨parent, link, before⟩ := header_reach_step headers anchor target different (transitive_members_reach member)
  have selected : seekHeader J headers strict (fun key => intervalAncestor J key source) (some parent) = some head := by
    simpa only [firstAncestorHeader, link] using found
  obtain ⟨n, run, _⟩ := seekHeader_run J headers strict (fun key => intervalAncestor J key source) (some parent)
  obtain ⟨answer, present, history⟩ := headerSeekRun_preserves_anchor run anchor parent rfl before
    ((ancestor_iff_interval J anchor source).mp ancestor)
  have same : answer = head := Option.some.inj (present.symm.trans selected)
  subst answer
  exact history

omit [DecidableEq V] in
/-- NONE is exactly absence of a proper target header containing x's DFS position. -/
theorem firstAncestorHeader_none_iff (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) : firstAncestorHeader J headers strict source target = none ↔
      ∀ anchor, ¬ (TransitiveMembers headers anchor target ∧ J.Anc anchor source) := by
  constructor
  · intro empty anchor acceptable
    have rank := transitive_members_strict J headers (fun p v edge => strict v p edge) acceptable.1
    have different : anchor ≠ target := by intro same; subst anchor; omega
    obtain ⟨parent, link, before⟩ := header_reach_step headers anchor target different (transitive_members_reach acceptable.1)
    obtain ⟨n, run, _⟩ := seekHeader_run J headers strict (fun key => intervalAncestor J key source) (some parent)
    obtain ⟨answer, present, _⟩ := headerSeekRun_preserves_anchor run anchor parent rfl before
      ((ancestor_iff_interval J anchor source).mp acceptable.2)
    have selected : seekHeader J headers strict (fun key => intervalAncestor J key source) (some parent) = none := by
      simpa only [firstAncestorHeader, link] using empty
    rw [selected] at present
    contradiction
  · intro absent
    cases result : firstAncestorHeader J headers strict source target with
    | none => rfl
    | some head => exact False.elim (absent head (firstAncestorHeader_found J headers strict source target head result))

/-- Literal header selection after the paper's early return guards. The
current back-cross classification bit is a primitive DFS read; its backend
binding and reachable-state case exclusions remain caller obligations. -/
@[expose] def chooseDeletionHeader (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) (backCross : Bool) : Option (V × List V) :=
  if backCross = true then
    (firstAncestorHeader J headers strict source target).map (fun head => (head, [findLoopHead J headers strict source head]))
  else if headers source = some target then some (target, [source])
  else if headers target = some source then some (source, [target])
  else (nearestCommonHeader J headers strict source target).map (fun head => (head, [findLoopHead J headers strict source head]))

theorem chooseDeletionHeader_backcross (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) : chooseDeletionHeader J headers strict source target true =
      (firstAncestorHeader J headers strict source target).map (fun head => (head, [findLoopHead J headers strict source head])) := by
  simp [chooseDeletionHeader]

/-- The direct back-parent branch derives its actual singleton pending guard. -/
theorem chooseDeletionHeader_source_parent (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) (parent : headers source = some target) :
    chooseDeletionHeader J headers strict source target false = some (target, [source]) ∧
      ∀ key, key ∈ [source] → headers key = some target := by
  constructor
  · simp [chooseDeletionHeader, parent]
  · intro key included
    have same := List.mem_singleton.mp included
    subst key
    exact parent

/-- The direct tree-parent branch also derives its singleton pending guard. -/
theorem chooseDeletionHeader_target_parent (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) (notSource : headers source ≠ some target) (parent : headers target = some source) :
    chooseDeletionHeader J headers strict source target false = some (source, [target]) ∧
      ∀ key, key ∈ [target] → headers key = some source := by
  constructor
  · simp [chooseDeletionHeader, notSource, parent]
  · intro key included
    have same := List.mem_singleton.mp included
    subst key
    exact parent

theorem chooseDeletionHeader_common (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) (notSource : headers source ≠ some target) (notTarget : headers target ≠ some source) :
    chooseDeletionHeader J headers strict source target false =
      (nearestCommonHeader J headers strict source target).map (fun head => (head, [findLoopHead J headers strict source head])) := by
  simp [chooseDeletionHeader, notSource, notTarget]

/-- Direct source-parent selection agrees with the computed inclusive common header. -/
theorem nearestCommonHeader_source_parent (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (source target : V) (parent : headers source = some target) :
    nearestCommonHeader J headers strict source target = some target :=
  seekHeader_found J headers strict (fun key => key ∈ headerChain J headers strict source) target
    ((headerChain_mem J headers strict source target).mpr (reach_edge parent))

/-- Direct target-parent selection agrees with that same common-header computation. -/
theorem nearestCommonHeader_target_parent (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (source target : V) (parent : headers target = some source) :
    nearestCommonHeader J headers strict source target = some source := by
  have bad : target ∉ headerChain J headers strict source := by
    intro included
    have history := (headerChain_mem J headers strict source target).mp included
    have weak := header_reach_pre J headers (fun p v edge => strict v p edge) history
    have earlier := strict target source parent
    omega
  rw [nearestCommonHeader, seekHeader_step J headers strict (fun key => key ∈ headerChain J headers strict source) target bad, parent]
  exact seekHeader_found J headers strict (fun key => key ∈ headerChain J headers strict source) source
    ((headerChain_mem J headers strict source source).mpr Reach.refl)

/-- On an old real edge outside the target subtree, the back-cross first
ancestor search equals the computed nearest common HEADER ancestor. Old
entry/return correctness derives its source-chain membership; none is assumed. -/
theorem firstAncestorHeader_eq_common_on_edge (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V)
    (edge : I.edge source target = true) (outside : ¬ I.jungle.Anc target source) :
    firstAncestorHeader I.jungle state.headers strict source target = nearestCommonHeader I.jungle state.headers strict source target := by
  have links := (collapse_stage_invariant I registered unique success).links
  have toDFS : ∀ {a b}, Reach (HeaderEdge state.headers) a b → I.jungle.Anc a b :=
    fun history => reach_simulate (fun a b link => (links b a link).1) history
  have properCommon : ∀ anchor, Reach (HeaderEdge state.headers) anchor source ∧ Reach (HeaderEdge state.headers) anchor target →
      TransitiveMembers state.headers anchor target ∧ I.jungle.Anc anchor source := by
    intro anchor common
    have different : anchor ≠ target := by
      intro same
      subst anchor
      exact outside (toDFS common.1)
    exact ⟨(header_members_iff_transitive I.jungle state.headers (fun p v link => strict v p link) anchor target).mp
      ⟨different, common.2⟩, toDFS common.1⟩
  have selectedCommon : ∀ head, firstAncestorHeader I.jungle state.headers strict source target = some head →
      Reach (HeaderEdge state.headers) head source ∧ Reach (HeaderEdge state.headers) head target := by
    intro head found
    have facts := firstAncestorHeader_found I.jungle state.headers strict source target head found
    have targetNatural := collapse_members_return I valid registered unique success facts.1
    have sourceHistory : Reach (HeaderEdge state.headers) head source := by
      by_cases same : source = head
      · subst source
        exact Reach.refl
      · have returned := reach_trans (reach_edge ⟨facts.2, targetNatural.2.1, edge⟩) targetNatural.2.2
        exact transitive_members_reach (natural_members_captured I registered unique success ⟨same, facts.2, returned⟩)
    exact ⟨sourceHistory, transitive_members_reach facts.1⟩
  cases first : firstAncestorHeader I.jungle state.headers strict source target with
  | none =>
    have empty : nearestCommonHeader I.jungle state.headers strict source target = none := by
      apply (nearestCommonHeader_none_iff I.jungle state.headers strict source target).mpr
      intro anchor common
      exact (firstAncestorHeader_none_iff I.jungle state.headers strict source target).mp first anchor (properCommon anchor common)
    exact empty.symm
  | some head =>
    have common := selectedCommon head first
    cases result : nearestCommonHeader I.jungle state.headers strict source target with
    | none => exact False.elim ((nearestCommonHeader_none_iff I.jungle state.headers strict source target).mp result head common)
    | some nearest =>
      have below := nearestCommonHeader_nearest I.jungle state.headers strict source target nearest result common.1 common.2
      have proper := properCommon nearest (nearestCommonHeader_found I.jungle state.headers strict source target nearest result)
      have above := firstAncestorHeader_nearest I.jungle state.headers strict source target head first proper.1 proper.2
      exact congrArg some (header_reach_antisymm I.jungle state.headers (fun p v link => strict v p link) below above)

/-- All actual header-selection cases choose the computed nearest common
header on an old edge. Pending singleton choices remain exactly those in the
source; the back-cross flag's geometric meaning is a primitive DFS obligation. -/
theorem chooseDeletionHeader_head_common (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source) :
    (chooseDeletionHeader I.jungle state.headers strict source target backCross).map Prod.fst =
      nearestCommonHeader I.jungle state.headers strict source target := by
  by_cases cross : backCross = true
  · rw [← firstAncestorHeader_eq_common_on_edge I valid registered unique success strict source target edge (crossGeometry cross)]
    cases result : firstAncestorHeader I.jungle state.headers strict source target <;>
      simp [chooseDeletionHeader, cross, result]
  · by_cases sourceParent : state.headers source = some target
    · rw [nearestCommonHeader_source_parent I.jungle state.headers strict source target sourceParent]
      simp [chooseDeletionHeader, cross, sourceParent]
    · by_cases targetParent : state.headers target = some source
      · rw [nearestCommonHeader_target_parent I.jungle state.headers strict source target targetParent]
        simp [chooseDeletionHeader, cross, sourceParent, targetParent]
      · cases result : nearestCommonHeader I.jungle state.headers strict source target <;>
          simp [chooseDeletionHeader, cross, sourceParent, targetParent, result]

end LNF.Reducible
