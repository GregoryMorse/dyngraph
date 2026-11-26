module

public import LNF.Reducible.FinalQuery
import LNF.WorklistCongruence

public section

/-! Collector locality from the actual reads below a header. Validation of
lifted predecessors is equivalent to validation of their raw sources, and
successful collection is transported using only reads on its reached body. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev repairQuery (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head x : V) : V :=
  findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) x head

variable [DecidableEq V]

abbrev repairCollection (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) : CollectInputs V :=
  dynamicCollection I headers overlay proper head (repairSeeds I headers overlay proper head)

structure SubtreeReads (I : CollapseInputs V) (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head : V) : Prop where
  lifts : ∀ x, I.jungle.Anc head x → repairQuery I headers left leftProper head x = repairQuery I headers right rightProper head x
  links : ∀ x, I.jungle.Anc head x → effectiveHeaders headers left.heads x = effectiveHeaders headers right.heads x

omit [DecidableEq V] in
theorem subtreeReads_symm (I : CollapseInputs V) (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head : V)
    (reads : SubtreeReads I headers left right leftProper rightProper head) :
    SubtreeReads I headers right left rightProper leftProper head :=
  ⟨fun x below => (reads.lifts x below).symm, fun x below => (reads.links x below).symm⟩

theorem repair_allowed_key_iff (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head key : V) :
    (repairCollection I headers overlay proper head).allowed key = true ↔ I.jungle.Anc head key := by
  change decide (intervalAncestor I.jungle head key) = true ↔ I.jungle.Anc head key
  rw [decide_eq_true_eq]
  exact (ancestor_iff_interval I.jungle head key).symm

/-- Validation cannot be changed by regrouping proper header chains. -/
theorem repair_allowed_lift_iff (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head w : V) :
    (repairCollection I headers overlay proper head).allowed ((repairCollection I headers overlay proper head).lift w) = true ↔
      I.jungle.Anc head w := by
  rw [repair_allowed_key_iff]
  exact findLoopHead_subtree_iff I.jungle (effectiveHeaders headers overlay.heads)
    (properEffective_strict I.jungle headers overlay proper) (fun v p edge => (proper v p edge).1) w head

theorem repair_seed_allowed (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head key : V)
    (seed : repairSeeds I headers overlay proper head key = true) :
    (repairCollection I headers overlay proper head).allowed key = true := by
  obtain ⟨z, _, _, back, equal, _, _⟩ := (repairSeeds_iff I headers overlay proper head key).mp seed
  apply (repair_allowed_key_iff I headers overlay proper head key).mpr
  have below := findLoopHeadOverlay_of_subtree I headers overlay proper z head ((staticBack_iff I z head).mp back).2
  rwa [equal] at below

theorem repair_allowed_reads_equal (I : CollapseInputs V) (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head w : V) :
    (repairCollection I headers left leftProper head).allowed ((repairCollection I headers left leftProper head).lift w) =
    (repairCollection I headers right rightProper head).allowed ((repairCollection I headers right rightProper head).lift w) :=
  Bool.eq_iff_iff.mpr ((repair_allowed_lift_iff I headers left leftProper head w).trans
    (repair_allowed_lift_iff I headers right rightProper head w).symm)

theorem repair_checkAt_equal (I : CollapseInputs V) (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head v : V) :
    checkAt (repairCollection I headers left leftProper head) v = checkAt (repairCollection I headers right rightProper head) v := by
  unfold checkAt
  have values : (fun w => (repairCollection I headers left leftProper head).allowed
      ((repairCollection I headers left leftProper head).lift w)) =
      (fun w => (repairCollection I headers right rightProper head).allowed
        ((repairCollection I headers right rightProper head).lift w)) :=
    funext (repair_allowed_reads_equal I headers left right leftProper rightProper head)
  rw [values]
  rfl

theorem repair_seeds_equal (I : CollapseInputs V) (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head : V)
    (reads : SubtreeReads I headers left right leftProper rightProper head) (key : V) :
    repairSeeds I headers left leftProper head key = repairSeeds I headers right rightProper head key := by
  apply Bool.eq_iff_iff.mpr
  rw [repairSeeds_iff, repairSeeds_iff]
  constructor
  · rintro ⟨z, registered, edge, back, equal, different, unabsorbed⟩
    have below := ((staticBack_iff I z head).mp back).2
    have keyBelow := findLoopHeadOverlay_of_subtree I headers left leftProper z head below
    rw [equal] at keyBelow
    refine ⟨z, registered, edge, back, (reads.lifts z below).symm.trans equal, different, ?_⟩
    rw [← reads.links key keyBelow]
    exact unabsorbed
  · rintro ⟨z, registered, edge, back, equal, different, unabsorbed⟩
    have below := ((staticBack_iff I z head).mp back).2
    have keyBelow := findLoopHeadOverlay_of_subtree I headers right rightProper z head below
    rw [equal] at keyBelow
    refine ⟨z, registered, edge, back, (reads.lifts z below).trans equal, different, ?_⟩
    rw [reads.links key keyBelow]
    exact unabsorbed

/-- All expansion reads at a validated reached vertex stay within the frame. -/
theorem repair_expand_equal_on_body (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head : V)
    (reads : SubtreeReads I headers left right leftProper rightProper head) {body : List V}
    (success : collectValidate (repairCollection I headers left leftProper head) = some body)
    (v : V) (included : v ∈ body) (key : V) :
    expand (repairCollection I headers left leftProper head) key v =
      expand (repairCollection I headers right rightProper head) key v := by
  let L := repairCollection I headers left leftProper head
  let R := repairCollection I headers right rightProper head
  have checked := (collect_success L registered body).mp success
  have rawInside : ∀ w, rawCandidate L w v = true → I.jungle.Anc head w := by
    intro w candidate
    exact (repair_allowed_lift_iff I headers left leftProper head w).mp (checked.2.2 v included w candidate)
  have sameRead : ∀ k, liftedRead L k v = liftedRead R k v := by
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [liftedRead_iff, liftedRead_iff]
    constructor
    · rintro ⟨w, member, candidate, equal⟩
      have below := rawInside w candidate
      exact ⟨w, member, candidate, (reads.lifts w below).symm.trans equal⟩
    · rintro ⟨w, member, candidate, equal⟩
      have below := rawInside w candidate
      exact ⟨w, member, candidate, (reads.lifts w below).trans equal⟩
  by_cases read : liftedRead L key v = true
  · obtain ⟨w, _, candidate, equal⟩ := (liftedRead_iff L key v).mp read
    have keyBelow := findLoopHeadOverlay_of_subtree I headers left leftProper w head (rawInside w candidate)
    change I.jungle.Anc head (L.lift w) at keyBelow
    rw [equal] at keyBelow
    change (liftedRead L key v && decide (key ≠ head) && decide (effectiveHeaders headers left.heads key ≠ some head)) =
      (liftedRead R key v && decide (key ≠ head) && decide (effectiveHeaders headers right.heads key ≠ some head))
    rw [sameRead key, reads.links key keyBelow]
  · have oldFalse := Bool.eq_false_iff.mpr read
    have newFalse := (sameRead key).symm.trans oldFalse
    change expand L key v = expand R key v
    simp only [expand, oldFalse, newFalse, Bool.false_and]

/-- Exact body list and verdict transport, not merely closure-set agreement. -/
theorem repair_collection_transport (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head : V)
    (reads : SubtreeReads I headers left right leftProper rightProper head) {body : List V}
    (success : collectValidate (repairCollection I headers left leftProper head) = some body) :
    collectValidate (repairCollection I headers right rightProper head) = some body := by
  let L := repairCollection I headers left leftProper head
  let R := repairCollection I headers right rightProper head
  have checked := (collect_success L registered body).mp success
  apply (collect_success R registered body).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro key seed
    have oldSeed : L.seeds key = true := (repair_seeds_equal I headers left right leftProper rightProper head reads key).trans seed
    exact checked.1 key oldSeed
  · apply checked.2.1.trans
    apply worklist_congr_reached (expand L) (expand R) I.vertices L.seeds R.seeds
    · intro key _
      exact repair_seeds_equal I headers left right leftProper rightProper head reads key
    · intro v member key
      have inBody : v ∈ body := by rw [checked.2.1]; exact member
      exact repair_expand_equal_on_body I registered headers left right leftProper rightProper head reads success v inBody key
  · intro v included w candidate
    have oldAllowed := checked.2.2 v included w candidate
    exact (repair_allowed_reads_equal I headers left right leftProper rightProper head w).symm.trans oldAllowed

theorem repair_collection_equal (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head : V)
    (reads : SubtreeReads I headers left right leftProper rightProper head) :
    collectValidate (repairCollection I headers left leftProper head) = collectValidate (repairCollection I headers right rightProper head) := by
  cases oldRun : collectValidate (repairCollection I headers left leftProper head) with
  | some body => exact (repair_collection_transport I registered headers left right leftProper rightProper head reads oldRun).symm
  | none =>
    cases newRun : collectValidate (repairCollection I headers right rightProper head) with
    | none => rfl
    | some body =>
      have impossible := repair_collection_transport I registered headers right left rightProper leftProper head
        (subtreeReads_symm I headers left right leftProper rightProper head reads) newRun
      rw [oldRun] at impossible
      contradiction

omit [DecidableEq V] in
/-- A query trace below h reads only links whose sources are below h. -/
theorem climbRun_subtree_frame (J : Jungle V) (headers updated : V → Option V)
    (links : ∀ v p, headers v = some p → J.Anc p v) (head : V)
    (agreement : ∀ v, J.Anc head v → headers v = updated v)
    {x result : V} {n : Nat} (run : ClimbRun J headers head x result n) (below : J.Anc head x) :
    ClimbRun J updated head x result n := by
  revert below
  induction run with
  | @stop v stopped =>
    intro below
    apply ClimbRun.stop
    rcases stopped with terminal | ⟨p, current, contains⟩
    · exact Or.inl ((agreement v below).symm.trans terminal)
    · exact Or.inr ⟨p, (agreement v below).symm.trans current, contains⟩
  | @step v p result n current continues previous ih =>
    intro below
    have next := climb_next_subtree J headers links v head p below current continues
    exact ClimbRun.step ((agreement v below).symm.trans current) continues (ih next.1)

omit [DecidableEq V] in
theorem repair_queries_subtree_frame (I : CollapseInputs V) (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head : V)
    (agreement : ∀ v, I.jungle.Anc head v → effectiveHeaders headers left.heads v = effectiveHeaders headers right.heads v)
    (x : V) (below : I.jungle.Anc head x) : repairQuery I headers left leftProper head x = repairQuery I headers right rightProper head x := by
  obtain ⟨n, run, _⟩ := findLoopHead_run I.jungle (effectiveHeaders headers left.heads)
    (properEffective_strict I.jungle headers left leftProper) x head
  have transferred := climbRun_subtree_frame I.jungle (effectiveHeaders headers left.heads)
    (effectiveHeaders headers right.heads) (fun v p edge => (leftProper v p edge).1) head agreement run below
  exact (findLoopHead_correct I.jungle (effectiveHeaders headers right.heads)
    (properEffective_strict I.jungle headers right rightProper) x head).2 _ n transferred

omit [DecidableEq V] in
/-- Query-read agreement is derived from primitive link equality inside the subtree. -/
theorem subtreeReads_of_links (I : CollapseInputs V) (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head : V)
    (agreement : ∀ v, I.jungle.Anc head v → effectiveHeaders headers left.heads v = effectiveHeaders headers right.heads v) :
    SubtreeReads I headers left right leftProper rightProper head :=
  ⟨repair_queries_subtree_frame I headers left right leftProper rightProper head agreement, agreement⟩

end LNF.Reducible