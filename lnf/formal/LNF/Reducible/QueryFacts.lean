module

public import LNF.Reducible.RepairOverlay

public section

/-! Operational representative facts used by repair: idempotent frozen
queries, subtree preservation of live back sources, exact admitted seeds,
and stability of all queries after a completed write at the same header. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem findLoopHead_idempotent (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (x head : V) :
    findLoopHead J headers strict (findLoopHead J headers strict x head) head = findLoopHead J headers strict x head := by
  rcases (findLoopHead_correct J headers strict x head).1 with terminal | ⟨p, link, contains⟩
  · exact findLoopHead_none J headers strict _ head terminal
  · exact findLoopHead_stop J headers strict _ head p link contains

/-- A climb starting below the prospective header cannot escape that subtree. -/
theorem findLoopHead_of_subtree (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (links : ∀ v p, headers v = some p → J.Anc p v) (x head : V) (below : J.Anc head x) :
    J.Anc head (findLoopHead J headers strict x head) := by
  cases current : headers x with
  | none => rw [findLoopHead_none J headers strict x head current]; exact below
  | some p =>
    by_cases contains : intervalAncestor J p head
    · rw [findLoopHead_stop J headers strict x head p current contains]; exact below
    · have nextBelow : J.Anc head p := by
        rcases ancestor_comparable J below (links x p current) with inner | outer
        · exact inner
        · exact False.elim (contains ((ancestor_iff_interval J p head).mp outer))
      rw [findLoopHead_step J headers strict x head p current contains]
      exact findLoopHead_of_subtree J headers strict links p head nextBelow
termination_by J.pre (some x)
decreasing_by exact strict x p current

theorem findLoopHeadOverlay_idempotent (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (x head : V) :
    findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper)
      (findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) x head) head =
    findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) x head :=
  findLoopHead_idempotent I.jungle (effectiveHeaders headers overlay.heads) _ x head

theorem findLoopHeadOverlay_of_subtree (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (x head : V) (below : I.jungle.Anc head x) :
    I.jungle.Anc head (findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) x head) :=
  findLoopHead_of_subtree I.jungle (effectiveHeaders headers overlay.heads) _
    (fun v p edge => (proper v p edge).1) x head below

variable [DecidableEq V]

theorem repairSeeds_raw_iff (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head key : V) :
    repairSeeds I headers overlay proper head key = true ↔
      ∃ z, z ∈ I.vertices ∧ I.edge z head = true ∧ staticBack I z head = true ∧
        (effectiveHeaders headers overlay.heads z = none ∨
          intervalAncestor I.jungle head (findLoopHeadOverlay I.jungle headers overlay.heads
            (properEffective_strict I.jungle headers overlay proper) z head)) ∧
        effectiveHeaders headers overlay.heads (findLoopHeadOverlay I.jungle headers overlay.heads
          (properEffective_strict I.jungle headers overlay proper) z head) ≠ some head ∧
        findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) z head ≠ head ∧
        findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) z head = key := by
  simp [repairSeeds, and_assoc]

/-- The admissibility disjunction cannot remove a live back seed from a proper overlay. -/
theorem repairSeeds_iff (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head key : V) :
    repairSeeds I headers overlay proper head key = true ↔
      ∃ z, z ∈ I.vertices ∧ I.edge z head = true ∧ staticBack I z head = true ∧
        findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) z head = key ∧
        key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head := by
  rw [repairSeeds_raw_iff]
  constructor
  · rintro ⟨z, registered, edge, back, _, unabsorbed, different, equal⟩
    rw [equal] at unabsorbed different
    exact ⟨z, registered, edge, back, equal, different, unabsorbed⟩
  · rintro ⟨z, registered, edge, back, equal, different, unabsorbed⟩
    have ancestor := findLoopHeadOverlay_of_subtree I headers overlay proper z head ((staticBack_iff I z head).mp back).2
    rw [← equal] at different unabsorbed
    exact ⟨z, registered, edge, back, Or.inr ((ancestor_iff_interval I.jungle head _).mp ancestor), unabsorbed, different, equal⟩

theorem repairSeeds_fixed (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head key : V)
    (seed : repairSeeds I headers overlay proper head key = true) :
    findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) key head = key := by
  obtain ⟨z, _, _, _, equal, _, _⟩ := (repairSeeds_iff I headers overlay proper head key).mp seed
  rw [← equal]
  exact findLoopHeadOverlay_idempotent I headers overlay proper z head

/-- The actual least closure contains only fixed points of its frozen header query. -/
theorem dynamic_collect_fixed (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    {body : List V} (collected : collectValidate (dynamicCollection I headers overlay proper head
      (repairSeeds I headers overlay proper head)) = some body) (key : V) (included : key ∈ body) :
    findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) key head = key := by
  have closure := (collected_body_exact _ registered collected key).mp included
  apply closure_least (P := fun k => findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) k head = k) ?_ ?_ closure
  · intro k seed
    exact repairSeeds_fixed I headers overlay proper head k seed
  · intro k v expansion _
    have lifted := (expand_iff _ k v).mp expansion |>.1
    obtain ⟨w, _, _, equal⟩ := (liftedRead_iff _ k v).mp lifted
    change findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) w head = k at equal
    rw [← equal]
    exact findLoopHeadOverlay_idempotent I headers overlay proper w head

/-- A completed body write preserves the entire old query trace at this header. -/
theorem dynamic_collect_climb_run (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    {body : List V} (collected : collectValidate (dynamicCollection I headers overlay proper head
      (repairSeeds I headers overlay proper head)) = some body) {x result : V} {n : Nat}
    (run : ClimbRun I.jungle (effectiveHeaders headers overlay.heads) head x result n) :
    ClimbRun I.jungle (effectiveHeaders headers (writeBody overlay head body).heads) head x result n := by
  induction run with
  | @stop v stopped =>
    apply ClimbRun.stop
    by_cases included : v ∈ body
    · exact Or.inr ⟨head, by rw [effectiveHeaders, body_write_member overlay head body v included],
        (ancestor_iff_interval I.jungle head head).mp (ancestor_refl I.jungle head)⟩
    · have same : effectiveHeaders headers (writeBody overlay head body).heads v = effectiveHeaders headers overlay.heads v := by
        rw [effectiveHeaders, body_write_frame overlay head body v included]
        rfl
      rcases stopped with terminal | ⟨p, link, contains⟩
      · exact Or.inl (same.trans terminal)
      · exact Or.inr ⟨p, same.trans link, contains⟩
  | @step v p result n link continues previous ih =>
    have outside : v ∉ body := by
      intro included
      have fixed := dynamic_collect_fixed I registered headers overlay proper head collected v included
      have stopped := (findLoopHead_correct I.jungle (effectiveHeaders headers overlay.heads)
        (properEffective_strict I.jungle headers overlay proper) v head).1
      change ClimbStopped I.jungle (effectiveHeaders headers overlay.heads) head
        (findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) v head) at stopped
      rw [fixed] at stopped
      exact climb_stop_disjoint stopped link continues
    apply ClimbRun.step (p := p) _ continues ih
    rw [effectiveHeaders, body_write_frame overlay head body v outside]
    exact link

/-- Equality is derived after the actual validated write, for every query source. -/
theorem dynamic_collect_query_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    {body : List V} (collected : collectValidate (dynamicCollection I headers overlay proper head
      (repairSeeds I headers overlay proper head)) = some body) (x : V) :
    findLoopHeadOverlay I.jungle headers (writeBody overlay head body).heads
      (properEffective_strict I.jungle headers (writeBody overlay head body)
        (dynamic_collect_preserves_proper I registered headers overlay proper head collected)) x head =
    findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) x head := by
  obtain ⟨n, run, _⟩ := findLoopHead_run I.jungle (effectiveHeaders headers overlay.heads)
    (properEffective_strict I.jungle headers overlay proper) x head
  have newRun := dynamic_collect_climb_run I registered headers overlay proper head collected run
  exact ((findLoopHead_correct I.jungle (effectiveHeaders headers (writeBody overlay head body).heads)
    (properEffective_strict I.jungle headers (writeBody overlay head body)
      (dynamic_collect_preserves_proper I registered headers overlay proper head collected)) x head).2 _ n newRun).symm

/-- Existing direct membership in h survives h's own completed body write. -/
theorem writeBody_keeps_headed (headers : V → Option V) (overlay : Overlay V) (head : V) (body : List V) (v : V)
    (headed : effectiveHeaders headers overlay.heads v = some head) :
    effectiveHeaders headers (writeBody overlay head body).heads v = some head := by
  by_cases included : v ∈ body
  · rw [effectiveHeaders, body_write_member overlay head body v included]
  · rw [effectiveHeaders, body_write_frame overlay head body v included]
    exact headed

/-- Every source is already absorbed after the actual validated closure at h. -/
theorem dynamic_collect_seed_false (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    {body : List V} (collected : collectValidate (dynamicCollection I headers overlay proper head
      (repairSeeds I headers overlay proper head)) = some body) (key : V) :
    repairSeeds I headers (writeBody overlay head body)
      (dynamic_collect_preserves_proper I registered headers overlay proper head collected) head key = false := by
  apply Bool.eq_false_iff.mpr
  intro seed
  obtain ⟨z, inRegistry, edge, back, newQuery, different, unabsorbed⟩ :=
    (repairSeeds_iff I headers (writeBody overlay head body)
      (dynamic_collect_preserves_proper I registered headers overlay proper head collected) head key).mp seed
  have sameQuery := dynamic_collect_query_frame I registered headers overlay proper head collected z
  have oldQuery : findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) z head = key := sameQuery.symm.trans newQuery
  by_cases already : effectiveHeaders headers overlay.heads key = some head
  · exact unabsorbed (writeBody_keeps_headed headers overlay head body key already)
  · have oldSeed : repairSeeds I headers overlay proper head key = true :=
      (repairSeeds_iff I headers overlay proper head key).mpr ⟨z, inRegistry, edge, back, oldQuery, different, already⟩
    have included := (collected_body_exact _ registered collected key).mpr (PredClosure.seed oldSeed)
    apply unabsorbed
    rw [effectiveHeaders, body_write_member overlay head body key included]

theorem dynamic_collect_seeds_empty (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    {body : List V} (collected : collectValidate (dynamicCollection I headers overlay proper head
      (repairSeeds I headers overlay proper head)) = some body) :
    I.vertices.any (repairSeeds I headers (writeBody overlay head body)
      (dynamic_collect_preserves_proper I registered headers overlay proper head collected) head) = false := by
  apply List.any_eq_false.mpr
  intro key _
  exact Bool.eq_false_iff.mp (dynamic_collect_seed_false I registered headers overlay proper head collected key)

end LNF.Reducible