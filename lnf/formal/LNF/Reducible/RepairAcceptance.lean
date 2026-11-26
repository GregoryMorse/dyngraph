module

public import LNF.Reducible.NaturalLoop
public import LNF.Reducible.SeedOrder
import LNF.Reducible.Repair
public import LNF.Reducible.Provenance

public section

/-! Return-path soundness and absence of spurious repair rejection.
The HU criterion, current valid DFS jungle, and proper effective links
suffice for every raw validation in every candidate order. Full forest
reconstruction and the updated edge's separate contribution remain distinct. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- The endpoint of a parent climb is a real tree ancestor of its starting vertex. -/
theorem climbRun_result_ancestor (J : Jungle V) (headers : V → Option V)
    (links : ∀ v p, headers v = some p → J.Anc p v) (head : V)
    {source result : V} {n : Nat} (run : ClimbRun J headers head source result n) : J.Anc result source := by
  induction run with
  | stop _ => exact ancestor_refl J _
  | @step v p result n link _ _ ih => exact ancestor_trans ih (links v p link)

omit [DecidableEq V] in
theorem findLoopHead_result_ancestor (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (links : ∀ v p, headers v = some p → J.Anc p v) (source head : V) :
    J.Anc (findLoopHead J headers strict source head) source := by
  obtain ⟨n, run, _⟩ := findLoopHead_run J headers strict source head
  exact climbRun_result_ancestor J headers links head run

/-- Even an arbitrary proper overlay query has a current real tree path down to its raw source. -/
theorem repair_lift_ancestor (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head source : V) :
    I.jungle.Anc ((repairCollection I headers overlay proper head).lift source) source :=
  findLoopHead_result_ancestor I.jungle (effectiveHeaders headers overlay.heads)
    (properEffective_strict I.jungle headers overlay proper) (fun v p link => (proper v p link).1) source head

/-- Inside a header subtree, domination propagates backwards through every return step of an HU graph. -/
theorem hu_subtree_walk_dominated (I : CollapseInputs V) (valid : ValidInput I)
    (reducible : HUreducible (collapseGraph I) none) (head : V) {a b : V}
    (walk : Reach (inside (fun x y => I.edge x y = true) (I.jungle.Anc head)) a b)
    (dominated : Dominates (collapseGraph I) none (some head) (some b)) :
    Dominates (collapseGraph I) none (some head) (some a) := by
  revert dominated
  induction walk with
  | refl => exact fun dominated => dominated
  | @tail p q _ edge ih =>
    intro dominated
    apply ih
    by_cases atHead : q = head
    · subst q
      by_cases self : p = head
      · subst p
        exact Or.inr (Or.inl rfl)
      · exact augmented_hu_back_dominated I valid reducible p head edge.2.2
          ((staticBack_iff I p head).mpr ⟨self, edge.1⟩)
    · exact dominated_real_predecessor I head q p atHead dominated edge.2.2

/-- Natural family domination is derived directly from HU, without a presumed new collapse output. -/
theorem hu_natural_member_dominated (I : CollapseInputs V) (valid : ValidInput I)
    (reducible : HUreducible (collapseGraph I) none) {head v : V} (member : NaturalMembers I head v) :
    Dominates (collapseGraph I) none (some head) (some v) :=
  hu_subtree_walk_dominated I valid reducible head member.2.2 (Or.inr (Or.inl rfl))

/-- The live raw back edge and the current tree path witness every lifted repair seed's return. -/
theorem repair_seed_natural (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head key : V) (selected : (repairCollection I headers overlay proper head).seeds key = true) :
    NaturalMembers I head key := by
  let C := repairCollection I headers overlay proper head
  obtain ⟨z, _, edge, back, lifted, different, _⟩ := (repairSeeds_iff I headers overlay proper head key).mp selected
  have sourceBelow := ((staticBack_iff I z head).mp back).2
  have keyBelow := findLoopHeadOverlay_of_subtree I headers overlay proper z head sourceBelow
  rw [lifted] at keyBelow
  have ancestor := repair_lift_ancestor I headers overlay proper head z
  change I.jungle.Anc (C.lift z) z at ancestor
  have equal : C.lift z = key := lifted
  rw [equal] at ancestor
  have tree := tree_path_inside (configurationOfInput I valid) keyBelow ancestor
  exact ⟨different, keyBelow, Reach.tail tree ⟨sourceBelow, ancestor_refl I.jungle head, edge⟩⟩

/-- Each admitted expansion has a real return path: tree descent to the raw predecessor, then its edge and old return. -/
theorem repair_expand_natural (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head key v : V) (expansion : expand (repairCollection I headers overlay proper head) key v = true)
    (allowed : (repairCollection I headers overlay proper head).allowed key = true)
    (previous : NaturalMembers I head v) : NaturalMembers I head key := by
  let C := repairCollection I headers overlay proper head
  obtain ⟨read, different, _⟩ := (expand_iff C key v).mp expansion
  obtain ⟨w, _, candidate, lifted⟩ := (liftedRead_iff C key v).mp read
  have raw := (rawCandidate_iff C w v).mp candidate
  have below : I.jungle.Anc head key := (ancestor_iff_interval I.jungle head key).mpr (of_decide_eq_true allowed)
  have ancestor := repair_lift_ancestor I headers overlay proper head w
  rw [lifted] at ancestor
  have sourceBelow := ancestor_trans below ancestor
  have tree := tree_path_inside (configurationOfInput I valid) below ancestor
  exact ⟨different, below, reach_trans (Reach.tail tree ⟨sourceBelow, previous.2.1, raw.1⟩) previous.2.2⟩

/-- Every actual successful repair capture writes only genuine current return-path members. -/
theorem repair_collected_natural (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) {body : List V}
    (success : collectValidate (repairCollection I headers overlay proper head) = some body)
    {key : V} (included : key ∈ body) : NaturalMembers I head key := by
  let C := repairCollection I headers overlay proper head
  have closure := (collected_body_exact C registered success key).mp included
  induction closure with
  | seed selected => exact repair_seed_natural I valid headers overlay proper head _ selected
  | @pred k v expansion previous ih =>
    have member := (collected_body_exact C registered success k).mpr (PredClosure.pred expansion previous)
    exact repair_expand_natural I valid headers overlay proper head k v expansion
      (collected_body_allowed C registered success member)
      (ih ((collected_body_exact C registered success v).mpr previous))

/-- All raw reads at a genuine member pass validation under HU, before either expansion exclusion is consulted. -/
theorem repair_raw_allowed_under_hu (I : CollapseInputs V) (valid : ValidInput I)
    (reducible : HUreducible (collapseGraph I) none) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head v w : V) (member : NaturalMembers I head v)
    (read : rawCandidate (repairCollection I headers overlay proper head) w v = true) :
    (repairCollection I headers overlay proper head).allowed
      ((repairCollection I headers overlay proper head).lift w) = true := by
  let C := repairCollection I headers overlay proper head
  have edge := (rawCandidate_iff C w v).mp read |>.1
  have dominated := dominated_real_predecessor I head v w member.1
    (hu_natural_member_dominated I valid reducible member) edge
  have sourceBelow := augmented_dominator_ancestor I valid head w dominated
  have keyBelow := findLoopHeadOverlay_of_subtree I headers overlay proper w head sourceBelow
  exact decide_eq_true ((ancestor_iff_interval I.jungle head _).mp keyBelow)

/-- The unvalidated least closure already consists of genuine members when the graph is HU reducible. -/
theorem repair_closure_natural_under_hu (I : CollapseInputs V) (valid : ValidInput I)
    (reducible : HUreducible (collapseGraph I) none) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head key : V)
    (closure : PredClosure (fun k v => expand (repairCollection I headers overlay proper head) k v = true)
      (fun k => (repairCollection I headers overlay proper head).seeds k = true) key) : NaturalMembers I head key := by
  induction closure with
  | seed selected => exact repair_seed_natural I valid headers overlay proper head _ selected
  | @pred k v expansion _ ih =>
    let C := repairCollection I headers overlay proper head
    obtain ⟨read, _, _⟩ := (expand_iff C k v).mp expansion
    obtain ⟨w, _, raw, lifted⟩ := (liftedRead_iff C k v).mp read
    have allowed := repair_raw_allowed_under_hu I valid reducible headers overlay proper head v w ih raw
    rw [lifted] at allowed
    exact repair_expand_natural I valid headers overlay proper head k v expansion allowed ih

/-- Every proper-overlay header collection succeeds on an HU graph, independent of candidate order or registry duplication. -/
theorem repair_collect_hu_accepts (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (reducible : HUreducible (collapseGraph I) none)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V) :
    ∃ body, collectValidate (repairCollection I headers overlay proper head) = some body := by
  let C := repairCollection I headers overlay proper head
  let body := worklist (expand C) C.vertices C.seeds
  have natural : ∀ key, key ∈ body → NaturalMembers I head key := by
    intro key included
    exact repair_closure_natural_under_hu I valid reducible headers overlay proper head key
      ((worklist_exact_registered (expand C) C.vertices registered C.seeds key).mp included)
  refine ⟨body, (collect_success C registered body).mpr ⟨?_, rfl, ?_⟩⟩
  · intro key selected
    have member := repair_seed_natural I valid headers overlay proper head key selected
    exact decide_eq_true ((ancestor_iff_interval I.jungle head key).mp member.2.1)
  · intro v included w read
    exact repair_raw_allowed_under_hu I valid reducible headers overlay proper head v w (natural v included) read

/-- A raw repair-collector abort certifies that the current augmented graph is not HU reducible. -/
theorem repair_collect_rejection_not_hu (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V)
    (rejected : collectValidate (repairCollection I headers overlay proper head) = none) :
    ¬ HUreducible (collapseGraph I) none := by
  intro reducible
  obtain ⟨body, success⟩ := repair_collect_hu_accepts I valid registered reducible headers overlay proper head
  rw [rejected] at success
  contradiction


/-- Every candidate sequence, including arbitrary late descendants and repeats, succeeds on an HU graph. -/
theorem repairStages_hu_accepts (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (reducible : HUreducible (collapseGraph I) none)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    ∃ result, repairStages I registered headers candidates overlay proper = some result := by
  induction candidates generalizing overlay with
  | nil => exact ⟨overlay, rfl⟩
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · obtain ⟨body, collected⟩ := repair_collect_hu_accepts I valid registered reducible headers overlay proper head
      obtain ⟨result, completed⟩ := ih (writeBody overlay head body)
        (dynamic_collect_preserves_proper I registered headers overlay proper head collected)
      exact ⟨result, (repairStages_collected I registered headers head rest overlay proper seeded body collected).trans completed⟩
    · obtain ⟨result, completed⟩ := ih overlay proper
      exact ⟨result, (repairStages_seedless I registered headers head rest overlay proper
        (Bool.eq_false_iff.mpr seeded)).trans completed⟩

theorem repairStages_rejection_not_hu (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (candidates : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (rejected : repairStages I registered headers candidates overlay proper = none) :
    ¬ HUreducible (collapseGraph I) none := by
  intro reducible
  obtain ⟨result, completed⟩ := repairStages_hu_accepts I valid registered reducible headers candidates overlay proper
  rw [rejected] at completed
  contradiction

/-- The actual computed clearing and both candidate phases inherit the no-spurious-abort theorem. -/
theorem rehangStages_hu_accepts (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (reducible : HUreducible (collapseGraph current) none) :
    ∃ result, rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result := by
  unfold rehangStages
  dsimp only
  apply repairStages_hu_accepts current valid registered reducible

/-- The actual total repair result, with computed demotions, is derived without a correct final-forest premise. -/
theorem rehangRepair_hu_accepts (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (reducible : HUreducible (collapseGraph current) none) :
    ∃ result, rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result := by
  obtain ⟨overlay, completed⟩ := rehangStages_hu_accepts old current valid oldRegistered oldUnique registered state forest moved region parents reducible
  unfold rehangRepair
  dsimp only
  rw [completed]
  exact ⟨_, rfl⟩

/-- A failure of the actual clear/candidate/demotion program is never a false rejection of the current HU graph. -/
theorem rehangRepair_rejection_not_hu (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (rejected : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = none) :
    ¬ HUreducible (collapseGraph current) none := by
  intro reducible
  obtain ⟨result, completed⟩ := rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered state forest moved region parents reducible
  rw [rejected] at completed
  contradiction


omit [DecidableEq V] in
/-- Return paths compose through a properly nested natural header. -/
theorem natural_members_nested (I : CollapseInputs V) {outer inner v : V}
    (parent : NaturalMembers I outer inner) (child : NaturalMembers I inner v) : NaturalMembers I outer v := by
  have different : v ≠ outer := by
    intro same
    subst v
    exact parent.1 (ancestor_antisymm child.2.1 parent.2.1)
  have innerPath : Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc outer)) v inner :=
    reach_mono (fun a b edge => ⟨ancestor_trans parent.2.1 edge.1,
      ancestor_trans parent.2.1 edge.2.1, edge.2.2⟩) child.2.2
  exact ⟨different, ancestor_trans parent.2.1 child.2.1, reach_trans innerPath parent.2.2⟩

omit [DecidableEq V] in
/-- A returning outer member forces each intervening proper DFS ancestor to return to that outer header. -/
theorem natural_members_tree_ancestor (I : CollapseInputs V) (valid : ValidInput I) {outer inner v : V}
    (below : I.jungle.Anc outer inner) (different : inner ≠ outer)
    (inside : I.jungle.Anc inner v) (member : NaturalMembers I outer v) : NaturalMembers I outer inner := by
  exact ⟨different, below, reach_trans (tree_path_inside (configurationOfInput I valid) below inside) member.2.2⟩

omit [DecidableEq V] in
/-- Primitive current-return witnesses for direct links suffice for all inherited members. -/
theorem transitive_members_natural_of_links (I : CollapseInputs V) (headers : V → Option V)
    (returned : ∀ v head, headers v = some head → NaturalMembers I head v)
    {head v : V} (member : TransitiveMembers headers head v) : NaturalMembers I head v := by
  induction member with
  | direct link => exact returned _ _ link
  | inner _ link ih => exact natural_members_nested I ih (returned _ _ link)

/-- Completed record certificates now carry actual current graph return paths for every body key. -/
theorem validated_records_natural (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (validated : ValidatedRealRecords I headers overlay) (head : V) (body : List V)
    (recorded : (some head, body) ∈ overlay.records) {v : V} (included : v ∈ body) : NaturalMembers I head v := by
  obtain ⟨before, proper, _, collected⟩ := validated head body recorded
  exact repair_collected_natural I valid registered headers before proper head collected included

/-- Bind the return witnesses to every real-headed record returned by the actual repair program. -/
theorem rehangRepair_records_natural (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (head : V) (body : List V) (recorded : (some head, body) ∈ result.overlay.records)
    {v : V} (included : v ∈ body) : NaturalMembers current head v := by
  have records := (rehangRepair_provenance old current oldRegistered oldUnique registered state forest moved region parents result success).2
  exact validated_records_natural current valid registered state.headers result.overlay records head body recorded included


/-- Under HU, each validated real-headed capture record also has the paper's header domination. -/
theorem validated_records_dominated (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (reducible : HUreducible (collapseGraph I) none)
    (headers : V → Option V) (overlay : Overlay V) (validated : ValidatedRealRecords I headers overlay)
    (head : V) (body : List V) (recorded : (some head, body) ∈ overlay.records)
    {v : V} (included : v ∈ body) : Dominates (collapseGraph I) none (some head) (some v) :=
  hu_natural_member_dominated I valid reducible
    (validated_records_natural I valid registered headers overlay validated head body recorded included)

end LNF.Reducible
