module

public import LNF.Reducible.State

public section

/-! Static self-edge locality, proved by bisimulation of the actual collapse.
Diagonal edges are excluded before predecessor lifting and never supply
back seeds. Types at the changed vertex are treated separately. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

/-- Change exactly one self edge, retaining the chosen jungle and registry. -/
@[expose] def withSelfEdge (I : CollapseInputs V) (x : V) (present : Bool) : CollapseInputs V :=
  { I with edge := fun a b => if a = x ∧ b = x then present else I.edge a b }

theorem withSelfEdge_off_diagonal (I : CollapseInputs V) (x : V) (present : Bool) (a b : V)
    (different : a ≠ b) : (withSelfEdge I x present).edge a b = I.edge a b := by
  have notBoth : ¬ (a = x ∧ b = x) := fun both => different (both.1.trans both.2.symm)
  simp [withSelfEdge, notBoth]

theorem withSelfEdge_other_vertex (I : CollapseInputs V) (x : V) (present : Bool) (v : V)
    (different : v ≠ x) : (withSelfEdge I x present).edge v v = I.edge v v := by
  simp [withSelfEdge, different]

/-- A self arc is never a tree arc and always satisfies the DFS edge condition. -/
theorem withSelfEdge_valid (I : CollapseInputs V) (valid : ValidInput I) (x : V) (present : Bool) :
    ValidInput (withSelfEdge I x present) := by
  refine ⟨?_, ?_⟩
  · intro a b tree
    have different : a ≠ b := by
      intro same
      subst b
      exact real_tree_irreflexive I.jungle a tree
    rw [withSelfEdge_off_diagonal I x present a b different]
    exact valid.realTree a b tree
  · intro a b edge
    rcases edge with ⟨w, v, source, target, real⟩ | virtual
    · cases source
      cases target
      by_cases same : w = v
      · subst v
        exact Or.inl ReducibleFlow.Formal.Reach.refl
      · have old : I.edge w v = true := by
          rwa [withSelfEdge_off_diagonal I x present w v same] at real
        exact valid.dfs _ _ (Or.inl ⟨w, v, rfl, rfl, old⟩)
    · exact valid.dfs a b (Or.inr virtual)

theorem collect_query_ext (I K : CollectInputs V) (vertices : I.vertices = K.vertices)
    (head : I.head = K.head) (lift : I.lift = K.lift) (eff : I.eff = K.eff)
    (allowed : I.allowed = K.allowed) (seeds : I.seeds = K.seeds)
    (raw : rawCandidate I = rawCandidate K) : collectValidate I = collectValidate K := by
  have reads : liftedRead I = liftedRead K := by
    funext k v
    simp only [liftedRead]
    rw [vertices, raw, lift]
  have expansions : expand I = expand K := by
    funext k v
    simp only [expand]
    rw [reads, head, eff]
  have checks : checkAt I = checkAt K := by
    funext v
    simp only [checkAt]
    rw [vertices, raw, allowed, lift]
  unfold collectValidate
  rw [vertices, seeds, allowed, expansions, checks]

structure SelfEquivalent (x : V) (left right : CollapseState V) : Prop where
  owner : left.owner = right.owner
  headers : left.headers = right.headers
  bodies : left.bodies = right.bodies
  types : ∀ v, v ≠ x → left.types v = right.types v

omit [DecidableEq V] in
theorem selfEquivalent_refl (x : V) (state : CollapseState V) : SelfEquivalent x state state :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem staticSeeds_self_equal (I : CollapseInputs V) (x : V) (present : Bool)
    (left right : CollapseState V) (equivalent : SelfEquivalent x left right) (head : V) :
    staticSeeds I left head = staticSeeds (withSelfEdge I x present) right head := by
  funext k
  unfold staticSeeds
  apply congrArg (fun test => I.vertices.any test)
  funext v
  by_cases same : v = head
  · subst v
    simp [staticBack, withSelfEdge]
  · rw [withSelfEdge_off_diagonal I x present v head same, equivalent.owner]
    rfl

theorem static_raw_self_equal (I : CollapseInputs V) (x : V) (present : Bool)
    (left right : CollapseState V) (head : V) :
    rawCandidate (staticCollection I left head) = rawCandidate (staticCollection (withSelfEdge I x present) right head) := by
  funext w v
  by_cases same : w = v
  · subst w
    simp [rawCandidate]
  · simp only [rawCandidate, staticCollection]
    rw [withSelfEdge_off_diagonal I x present w v same]
    rfl

theorem static_collect_self_equal (I : CollapseInputs V) (x : V) (present : Bool)
    (left right : CollapseState V) (equivalent : SelfEquivalent x left right) (head : V) :
    collectValidate (staticCollection I left head) =
      collectValidate (staticCollection (withSelfEdge I x present) right head) :=
  collect_query_ext _ _ rfl rfl equivalent.owner rfl rfl
    (staticSeeds_self_equal I x present left right equivalent head)
    (static_raw_self_equal I x present left right head)

theorem capture_self_equivalent (x head : V) (left right : CollapseState V)
    (equivalent : SelfEquivalent x left right) (body : List V) :
    SelfEquivalent x (captureBody left head body) (captureBody right head body) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext v
    simp only [captureBody]
    rw [equivalent.owner]
  · funext v
    simp only [captureBody]
    rw [equivalent.headers]
  · funext v
    simp only [captureBody]
    rw [equivalent.bodies]
  · intro v different
    simp only [captureBody]
    rw [equivalent.types v different]

theorem seedless_self_equivalent (I : CollapseInputs V) (x : V) (present : Bool) (head : V)
    (left right : CollapseState V) (equivalent : SelfEquivalent x left right) :
    SelfEquivalent x (markSeedless I left head) (markSeedless (withSelfEdge I x present) right head) := by
  refine ⟨equivalent.owner, equivalent.headers, equivalent.bodies, ?_⟩
  intro v different
  by_cases current : v = head
  · subst v
    simp [markSeedless, withSelfEdge, different]
  · simp only [markSeedless, if_neg current]
    exact equivalent.types v different

def SelfOutcome (x : V) : Option (CollapseState V) → Option (CollapseState V) → Prop
  | none, none => True
  | some left, some right => SelfEquivalent x left right
  | _, _ => False

theorem collapseStep_self_equivalent (I : CollapseInputs V) (x : V) (present : Bool) (head : V)
    (left right : CollapseState V) (equivalent : SelfEquivalent x left right) :
    SelfOutcome x (collapseStep I left head) (collapseStep (withSelfEdge I x present) right head) := by
  have seeds := staticSeeds_self_equal I x present left right equivalent head
  have collected := static_collect_self_equal I x present left right equivalent head
  unfold collapseStep
  change SelfOutcome x
    (if I.vertices.any (staticSeeds I left head) then
      (collectValidate (staticCollection I left head)).map (captureBody left head) else some (markSeedless I left head))
    (if I.vertices.any (staticSeeds (withSelfEdge I x present) right head) then
      (collectValidate (staticCollection (withSelfEdge I x present) right head)).map (captureBody right head)
      else some (markSeedless (withSelfEdge I x present) right head))
  rw [← seeds, ← collected]
  by_cases seeded : I.vertices.any (staticSeeds I left head) = true
  · simp only [if_pos seeded]
    cases executed : collectValidate (staticCollection I left head) with
    | none => simp [SelfOutcome]
    | some body => exact capture_self_equivalent x head left right equivalent body
  · simp only [if_neg seeded]
    exact seedless_self_equivalent I x present head left right equivalent

theorem collapseStages_self_equivalent (I : CollapseInputs V) (x : V) (present : Bool)
    (order : List V) (left right : CollapseState V) (equivalent : SelfEquivalent x left right) :
    SelfOutcome x (collapseStages I order left) (collapseStages (withSelfEdge I x present) order right) := by
  induction order generalizing left right with
  | nil => exact equivalent
  | cons head rest ih =>
    have step := collapseStep_self_equivalent I x present head left right equivalent
    cases oldStep : collapseStep I left head with
    | none =>
      cases newStep : collapseStep (withSelfEdge I x present) right head with
      | none => simp [collapseStages, oldStep, newStep, SelfOutcome]
      | some next => simp only [oldStep, newStep, SelfOutcome] at step
    | some nextLeft =>
      cases newStep : collapseStep (withSelfEdge I x present) right head with
      | none => simp only [oldStep, newStep, SelfOutcome] at step
      | some nextRight =>
        simp only [oldStep, newStep, SelfOutcome] at step
        simpa only [collapseStages, oldStep, newStep] using ih nextLeft nextRight step

theorem collapse_self_equivalent (I : CollapseInputs V) (x : V) (present : Bool) :
    SelfOutcome x (collapse I) (collapse (withSelfEdge I x present)) :=
  collapseStages_self_equivalent I x present (reversePreorder I) initialState initialState
    (selfEquivalent_refl x initialState)

/-- A diagonal update cannot change the oracle's acceptance or rejection. -/
theorem self_edge_rejection_iff (I : CollapseInputs V) (x : V) (present : Bool) :
    collapse (withSelfEdge I x present) = none ↔ collapse I = none := by
  have coupled := collapse_self_equivalent I x present
  cases old : collapse I <;> cases new : collapse (withSelfEdge I x present) <;> simp_all [SelfOutcome]

/-- Bodies, owners, headers, and all other types are preserved on the complete run. -/
theorem self_edge_structure_exact (I : CollapseInputs V) (x : V) (present : Bool)
    {state : CollapseState V} (success : collapse I = some state) :
    ∃ next, collapse (withSelfEdge I x present) = some next ∧ SelfEquivalent x state next := by
  have coupled := collapse_self_equivalent I x present
  rw [success] at coupled
  cases nextRun : collapse (withSelfEdge I x present) with
  | none => rw [nextRun] at coupled; exact False.elim coupled
  | some next => rw [nextRun] at coupled; exact ⟨next, rfl, coupled⟩

def selfEdgeType (present : Bool) (oldType : LoopType) : LoopType :=
  if oldType = .reducible then .reducible else if present then .self else .nonheader

theorem self_edge_type_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (x : V) (present : Bool) {state next : CollapseState V}
    (oldRun : collapse I = some state) (newRun : collapse (withSelfEdge I x present) = some next)
    (equivalent : SelfEquivalent x state next) : next.types x = selfEdgeType present (state.types x) := by
  have oldType := collapse_types_exact I registered unique oldRun x
  have newType := collapse_types_exact (withSelfEdge I x present) registered unique newRun x
  have sameBody := congrFun equivalent.bodies x
  rw [← sameBody] at newType
  have self : (withSelfEdge I x present).edge x x = present := by simp [withSelfEdge]
  rw [self] at newType
  rw [newType, oldType]
  cases state.bodies x <;> cases I.edge x x <;> cases present <;> simp [selfEdgeType]

theorem self_edge_types_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (x : V) (present : Bool) {state next : CollapseState V}
    (oldRun : collapse I = some state) (newRun : collapse (withSelfEdge I x present) = some next)
    (equivalent : SelfEquivalent x state next) :
    next.types = setType state.types x (selfEdgeType present (state.types x)) := by
  funext v
  by_cases same : v = x
  · subst v
    rw [setType_at]
    exact self_edge_type_exact I registered unique x present oldRun newRun equivalent
  · rw [setType_elsewhere state.types x v _ same]
    exact (equivalent.types v same).symm

/-- The exact SELF insertion/deletion branches of the source driver. -/
@[expose] def maintainSelfEdge (state : MaintainedState V) (x : V) (present : Bool) : MaintainedState V :=
  if present then insertSelf state x else removeSelf state x

theorem maintainSelfEdge_counts_exact (vertices : List V) (unique : vertices.Nodup)
    (state : MaintainedState V) (exactCounts : CountsExact vertices state) (x : V)
    (included : x ∈ vertices) (present : Bool) : CountsExact vertices (maintainSelfEdge state x present) := by
  cases present
  · exact removeSelf_counts_exact vertices unique state exactCounts x included
  · exact insertSelf_counts_exact vertices unique state exactCounts x included

theorem maintainSelfEdge_header_frame (state : MaintainedState V) (x : V) (present : Bool) :
    (maintainSelfEdge state x present).headers = state.headers := by
  cases present
  · change (removeSelf state x).headers = state.headers
    unfold removeSelf; split <;> rfl
  · change (insertSelf state x).headers = state.headers
    unfold insertSelf; split <;> rfl

theorem maintainSelfEdge_types_exact (state : MaintainedState V) (x : V) (present : Bool) :
    (maintainSelfEdge state x present).types = setType state.types x (selfEdgeType present (state.types x)) := by
  funext v
  by_cases same : v = x
  · subst v
    cases present <;> cases old : state.types x <;>
      simp [maintainSelfEdge, insertSelf, removeSelf, selfEdgeType, setLoopType, setType, old]
  · rw [setType_elsewhere state.types x v _ same]
    cases present
    · change (removeSelf state x).types v = state.types v
      unfold removeSelf
      split
      · exact setLoopType_type_frame state x v .nonheader same
      · rfl
    · change (insertSelf state x).types v = state.types v
      unfold insertSelf
      split
      · exact setLoopType_type_frame state x v .self same
      · rfl

theorem self_edge_counter_changes (state : MaintainedState V) (x : V) (present : Bool) :
    (maintainSelfEdge state x present).counts.reducibleCount = state.counts.reducibleCount ∧
    (maintainSelfEdge state x present).counts.selfCount =
      if present then (if state.types x = .nonheader then state.counts.selfCount + 1 else state.counts.selfCount)
      else (if state.types x = .self then state.counts.selfCount - 1 else state.counts.selfCount) := by
  cases present <;> cases old : state.types x <;>
    simp [maintainSelfEdge, insertSelf, removeSelf, setLoopType, transitionCounts, typeIndicator, old]

/-- Complete R1--R3 preservation for a self-edge update with the jungle fixed. -/
theorem self_edge_maintained_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (x : V) (present : Bool) : MaintainedInvariant (withSelfEdge I x present) (maintainSelfEdge state x present) := by
  obtain ⟨result, oldRun, headers, types⟩ := invariant.1
  obtain ⟨next, newRun, equivalent⟩ := self_edge_structure_exact I x present oldRun
  refine ⟨⟨next, newRun, ?_, ?_⟩,
    maintainSelfEdge_counts_exact I.vertices unique state invariant.2 x (registered x) present⟩
  · exact (maintainSelfEdge_header_frame state x present).trans (headers.trans equivalent.headers)
  · rw [maintainSelfEdge_types_exact, types]
    exact (self_edge_types_exact I registered unique x present oldRun newRun equivalent).symm

/-- The whole self branch's semantic and frame conclusions in one source-level bundle. -/
theorem self_transitions (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (x : V) (present : Bool) :
    MaintainedInvariant (withSelfEdge I x present) (maintainSelfEdge state x present) ∧
    (maintainSelfEdge state x present).headers = state.headers ∧
    (∀ v, v ≠ x → (maintainSelfEdge state x present).types v = state.types v) ∧
    (collapse (withSelfEdge I x present) = none ↔ collapse I = none) ∧
    ∀ result, collapse I = some result → ∃ next,
      collapse (withSelfEdge I x present) = some next ∧ next.bodies = result.bodies ∧ next.owner = result.owner := by
  refine ⟨self_edge_maintained_invariant I registered unique state invariant x present,
    maintainSelfEdge_header_frame state x present, ?_, self_edge_rejection_iff I x present, ?_⟩
  · intro v different
    rw [maintainSelfEdge_types_exact]
    exact setType_elsewhere state.types x v _ different
  · intro result oldRun
    obtain ⟨next, newRun, equivalent⟩ := self_edge_structure_exact I x present oldRun
    exact ⟨next, newRun, equivalent.bodies.symm, equivalent.owner.symm⟩

end LNF.Reducible