module

public import LNF.Reducible.DeletionSweepClosure

public section

/-! Current-natural completeness of the initial deletion sweep's direct
representatives. The entry and back-source hypotheses are structural facts
proved for the actual repair; no correct current family or oracle is assumed.
Whole inherited groups and the outer caller require separate arguments. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- A header member's climb stops at a direct child of that header. -/
theorem findLoopHead_member_parent (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (head : V) {v : V}
    (member : TransitiveMembers headers head v) :
    headers (findLoopHead J headers strict v head) = some head := by
  induction member with
  | @direct v edge =>
    rw [findLoopHead_equal_parent_stops J headers strict v head edge]
    exact edge
  | @inner parent v previous edge ih =>
    have rank := transitive_members_strict J headers (fun p v link => strict v p link) previous
    have outside : ¬ intervalAncestor J parent head := fun inside => by
      have weak := inside.1
      omega
    rw [findLoopHead_step J headers strict v head parent edge outside]
    exact ih

omit [DecidableEq V] in
/-- A direct child's entire transitive group has one frozen representative. -/
theorem findLoopHead_direct_group (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (head key : V) (headed : headers key = some head)
    {v : V} (group : v = key ∨ TransitiveMembers headers key v) :
    findLoopHead J headers strict v head = key := by
  rcases group with same | member
  · subst v
    exact findLoopHead_equal_parent_stops J headers strict key head headed
  · have keyRank := strict key head headed
    induction member with
    | @direct v edge =>
      have outside : ¬ intervalAncestor J key head := fun inside => by
        have weak := inside.1
        omega
      rw [findLoopHead_step J headers strict v head key edge outside]
      exact findLoopHead_equal_parent_stops J headers strict key head headed
    | @inner parent v previous edge ih =>
      have rank := transitive_members_strict J headers (fun p v link => strict v p link) previous
      have outside : ¬ intervalAncestor J parent head := fun inside => by
        have weak := inside.1
        omega
      rw [findLoopHead_step J headers strict v head parent edge outside]
      exact ih

/-- Every actual climb result owns its source in the frozen header forest. -/
theorem findLoopHead_owns_source (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (source head : V) :
    findLoopHead J headers strict source head = source ∨
      TransitiveMembers headers (findLoopHead J headers strict source head) source := by
  obtain ⟨n, run, _⟩ := findLoopHead_run J headers strict source head
  by_cases same : findLoopHead J headers strict source head = source
  · exact Or.inl same
  · exact Or.inr ((header_members_iff_transitive J headers (fun p v edge => strict v p edge) _ source).mp
      ⟨same, climbRun_header_path run⟩)

/-- Every initial closure key is a direct representative of the original head. -/
theorem deletionInitialSweepClosure_headed (I : CollapseInputs V) (query : V → V)
    (head : V) (headers : V → Option V) (remaining : List V) {key : V}
    (captured : DeletionSweepClosure I query head head
      (initializeDeletionSweep I query head head headers [] remaining) key) : headers key = some head := by
  apply closure_least (P := fun key => headers key = some head) ?_ ?_ captured
  · intro key seed
    have guard := (deletionSweepSeeds_mem I query head head headers [] key).mp seed |>.2.1
    exact guard.elim id id
  · intro candidate target edge _
    have guard := (deletionSweepPredKeys_mem I query head head headers [] target candidate).mp edge |>.2.1
    exact guard.elim id id

/-- Follow a real return backward. Internal entries preserve the frozen
representative; back sources seed or stay in a group; external nonback edges
are actual expansion reads. This derives completeness from repair structure. -/
theorem deletionInitialSweepClosure_covers_natural (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (query : V → V) (head : V)
    (headers : V → Option V) (strict : StrictHeaders I.jungle headers)
    (entries : FamilyEntries I headers) (backs : SaturatedBackMembers I headers)
    (queries : ∀ v, query v = findLoopHead I.jungle headers strict v head)
    (remaining : List V) {v : V} (natural : NaturalMembers I head v) :
    DeletionSweepClosure I query head head (initializeDeletionSweep I query head head headers [] remaining) (query v) := by
  let initial := initializeDeletionSweep I query head head headers [] remaining
  have headed : ∀ {v}, NaturalMembers I head v → headers (query v) = some head := by
    intro v natural
    rw [queries v]
    exact findLoopHead_member_parent I.jungle headers strict head (entries_natural_members_lower I headers entries backs natural)
  have propagate : ∀ {a b}, Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc head)) a b →
      Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc head)) b head →
      (b = head ∨ DeletionSweepClosure I query head head initial (query b)) →
      (a = head ∨ DeletionSweepClosure I query head head initial (query a)) := by
    intro a b walk
    induction walk with
    | refl => exact fun _ covered => covered
    | @tail source target history step ih =>
      intro suffix covered
      have sourceReturns := reach_trans (reach_edge step) suffix
      apply ih sourceReturns
      by_cases atHead : source = head
      · exact Or.inl atHead
      · right
        have sourceNatural : NaturalMembers I head source := ⟨atHead, step.1, sourceReturns⟩
        have sourceHeaded := headed sourceNatural
        rcases covered with targetHead | targetCovered
        · subst target
          have back := (staticBack_iff I source head).mpr ⟨atHead, step.1⟩
          exact PredClosure.seed ((deletionSweepSeeds_mem I query head head headers [] (query source)).mpr
            ⟨by simp, Or.inl sourceHeaded, source, registered source, step.2.2, atHead, back, rfl⟩)
        · by_cases targetHead : target = head
          · subst target
            have back := (staticBack_iff I source head).mpr ⟨atHead, step.1⟩
            exact PredClosure.seed ((deletionSweepSeeds_mem I query head head headers [] (query source)).mpr
              ⟨by simp, Or.inl sourceHeaded, source, registered source, step.2.2, atHead, back, rfl⟩)
          · have targetHeaded := headed (⟨targetHead, step.2.1, suffix⟩ : NaturalMembers I head target)
            by_cases representative : target = query target
            · have targetCaptured : DeletionSweepClosure I query head head initial target := representative ▸ targetCovered
              have targetParent : headers target = some head := representative ▸ targetHeaded
              by_cases self : source = target
              · subst source
                exact targetCovered
              · by_cases back : staticBack I source target = true
                · have member := backs source target step.2.2 back
                  have same : query source = target := (queries source).trans
                    (findLoopHead_direct_group I.jungle headers strict head target targetParent (Or.inr member))
                  rw [same]
                  exact targetCaptured
                · have nonback : staticBack I source target = false := by
                    cases value : staticBack I source target with
                    | false => rfl
                    | true => exact False.elim (back value)
                  have expansion : DeletionSweepExpansion I query head head initial (query source) target :=
                    (deletionSweepPredKeys_mem I query head head headers [] target (query source)).mpr
                      ⟨by simp, Or.inl sourceHeaded, source, registered source, step.2.2, self, nonback, rfl⟩
                  exact PredClosure.pred expansion targetCaptured
            · have owned := findLoopHead_owns_source I.jungle headers strict target head
              rw [← queries target] at owned
              have member := owned.resolve_left (Ne.symm representative)
              have sourceGroup : source = query target ∨ TransitiveMembers headers (query target) source := by
                by_cases same : source = query target
                · exact Or.inl same
                · exact Or.inr (entries (query target) source target step.2.2 same member)
              have same : query source = query target := (queries source).trans
                (findLoopHead_direct_group I.jungle headers strict head (query target) targetHeaded sourceGroup)
              rw [same]
              exact targetCovered
  exact (propagate natural.2.2 Reach.refl (Or.inl rfl)).resolve_left natural.1

/-- The first sweep closure is exactly the direct representatives with
surviving real returns. No correct current transitive groups are assumed. -/
theorem deletionInitialSweepClosure_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (query : V → V) (head : V)
    (headers : V → Option V) (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (strict : StrictHeaders I.jungle headers) (entries : FamilyEntries I headers)
    (backs : SaturatedBackMembers I headers)
    (queries : ∀ v, query v = findLoopHead I.jungle headers strict v head)
    (remaining : List V) (key : V) :
    DeletionSweepClosure I query head head (initializeDeletionSweep I query head head headers [] remaining) key ↔
      headers key = some head ∧ NaturalMembers I head key := by
  constructor
  · intro captured
    refine ⟨deletionInitialSweepClosure_headed I query head headers remaining captured, ?_⟩
    exact deletionSeededSweepClosure_natural I valid query head head headers [] remaining proper (by simp)
      (ancestor_refl I.jungle head) queries captured
  · rintro ⟨headed, natural⟩
    have captured := deletionInitialSweepClosure_covers_natural I registered query head headers strict entries backs queries remaining natural
    have same : query key = key := (queries key).trans (findLoopHead_equal_parent_stops I.jungle headers strict key head headed)
    simpa only [same] using captured

/-- Every completed first sweep, under any legal pop order, captures exactly
those current-natural direct representatives. -/
theorem deletionInitialSweepRun_body_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (query : V → V) (head : V)
    (headers : V → Option V) (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (strict : StrictHeaders I.jungle headers) (entries : FamilyEntries I headers)
    (backs : SaturatedBackMembers I headers)
    (queries : ∀ v, query v = findLoopHead I.jungle headers strict v head)
    (remaining : List V) {final : DeletionSweepState V} {n : Nat}
    (run : DeletionSweepRun I query head head (initializeDeletionSweep I query head head headers [] remaining) final n)
    (empty : final.queue = []) (key : V) :
    key ∈ final.body ↔ headers key = some head ∧ NaturalMembers I head key := by
  rw [deletionSweepRun_body_exact (by intro key _; exact List.not_mem_nil) run empty key]
  change key ∈ ([] : List V) ∨ _ ↔ _
  simp only [List.not_mem_nil, false_or]
  exact deletionInitialSweepClosure_iff I valid registered query head headers proper strict entries backs queries remaining key

/-- Guarded pending representatives survive the first sweep precisely when
they lack a real current return to its head. The guard is still a dispatcher obligation. -/
theorem deletionInitialSweepRun_remaining_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (query : V → V) (head : V)
    (headers : V → Option V) (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (strict : StrictHeaders I.jungle headers) (entries : FamilyEntries I headers)
    (backs : SaturatedBackMembers I headers)
    (queries : ∀ v, query v = findLoopHead I.jungle headers strict v head)
    (remaining : List V) (guarded : ∀ key, key ∈ remaining → headers key = some head)
    {final : DeletionSweepState V} {n : Nat}
    (run : DeletionSweepRun I query head head (initializeDeletionSweep I query head head headers [] remaining) final n)
    (empty : final.queue = []) (key : V) :
    key ∈ final.remaining ↔ key ∈ remaining ∧ ¬ NaturalMembers I head key := by
  rw [deletionSweepRun_remaining_closure (by intro key _; exact List.not_mem_nil)
    (by intro key _; exact List.not_mem_nil) run empty key,
    deletionInitialSweepClosure_iff I valid registered query head headers proper strict entries backs queries remaining key]
  change key ∈ remaining ∧ ¬ (headers key = some head ∧ NaturalMembers I head key) ↔ _
  exact ⟨fun member => ⟨member.1, fun natural => member.2 ⟨guarded key member.1, natural⟩⟩,
    fun member => ⟨member.1, fun both => member.2 both.2⟩⟩

/-- First-level writes preserve the whole header map, even though visited and
pending sets change. This is derived from actual closure guards. -/
theorem deletionInitialSweepRun_headers_frame (I : CollapseInputs V) (query : V → V)
    (head : V) (headers : V → Option V) (remaining : List V)
    (shape : DeletionSweepShape I.jungle head head (initializeDeletionSweep I query head head headers [] remaining))
    {final : DeletionSweepState V} {n : Nat}
    (run : DeletionSweepRun I query head head (initializeDeletionSweep I query head head headers [] remaining) final n)
    (empty : final.queue = []) : final.headers = headers := by
  funext key
  have result := deletionSweepRun_headers_exact (ancestor_refl I.jungle head) shape run empty key
  by_cases captured : DeletionSweepClosure I query head head (initializeDeletionSweep I query head head headers [] remaining) key
  · exact (result.1 captured).trans (deletionInitialSweepClosure_headed I query head headers remaining captured).symm
  · exact result.2 captured

/-- Empty surviving seed scans mean no non-head natural member remains.
This supplies the mathematical test used before source head demotion. -/
theorem deletionInitialSweepSeeds_empty_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (query : V → V) (head : V)
    (headers : V → Option V) (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (strict : StrictHeaders I.jungle headers) (entries : FamilyEntries I headers)
    (backs : SaturatedBackMembers I headers)
    (queries : ∀ v, query v = findLoopHead I.jungle headers strict v head) :
    deletionSweepSeeds I query head head headers [] = [] ↔ ∀ v, ¬ NaturalMembers I head v := by
  constructor
  · intro empty v natural
    have captured := deletionInitialSweepClosure_covers_natural I registered query head headers strict entries backs queries [] natural
    exact closure_least (P := fun _ => False)
      (fun key seed => by change key ∈ deletionSweepSeeds I query head head headers [] at seed; rw [empty] at seed; exact List.not_mem_nil seed)
      (fun _ _ _ impossible => impossible) captured
  · intro absent
    have noSeed : ∀ key, key ∉ deletionSweepSeeds I query head head headers [] := by
      intro key seed
      exact absent key (deletionSweepSeeds_natural I valid headers strict proper query head head []
        (ancestor_refl I.jungle head) queries key seed)
    cases scan : deletionSweepSeeds I query head head headers [] with
    | nil => rfl
    | cons key rest =>
      exact False.elim (noSeed key (by rw [scan]; exact List.mem_cons_self))

/-- The actual total first sweep realizes the current-natural representative
characterization; completion is supplied by the executable, not a premise. -/
theorem executeDeletionInitialSweep_body_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (query : V → V) (head : V)
    (headers : V → Option V) (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (strict : StrictHeaders I.jungle headers) (entries : FamilyEntries I headers)
    (backs : SaturatedBackMembers I headers)
    (queries : ∀ v, query v = findLoopHead I.jungle headers strict v head)
    (remaining : List V) (key : V) :
    let initial := initializeDeletionSweep I query head head headers [] remaining
    let shape := initializeDeletionSweep_shape I query head head headers [] remaining proper (by simp)
    key ∈ (executeDeletionSweep I registered query head head (ancestor_refl I.jungle head) initial shape).body ↔
      headers key = some head ∧ NaturalMembers I head key := by
  dsimp only
  obtain ⟨n, run, empty⟩ := executeDeletionSweep_run I registered query head head (ancestor_refl I.jungle head)
    (initializeDeletionSweep I query head head headers [] remaining)
    (initializeDeletionSweep_shape I query head head headers [] remaining proper (by simp))
  exact deletionInitialSweepRun_body_exact I valid registered query head headers proper strict entries backs queries remaining run empty key

/-- Bind representative completeness to the actual successful deletion
repair commit. Old validity, D2 and edge inclusion derive its entry/back facts;
no desired current forest or accepted current oracle is supplied. -/
theorem deletion_rehangRepair_initial_sweep_body_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) (head : V) (remaining : List V) (key : V) :
    let committed := commitOverlay result.overlay result.demotions selfEdge state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state forest moved region parents success selfEdge
    let query := fun source => findLoopHead current.jungle committed.headers geometry.2 source head
    let initial := initializeDeletionSweep current query head head committed.headers [] remaining
    let shape := initializeDeletionSweep_shape current query head head committed.headers [] remaining geometry.1 (by simp)
    let final := executeDeletionSweep current registered query head head (ancestor_refl current.jungle head) initial shape
    key ∈ final.body ↔ committed.headers key = some head ∧ NaturalMembers current head key := by
  dsimp only
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state forest moved region parents success selfEdge
  have boundaries := deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state forest moved region parents inclusion success
  have frame := rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved region parents success selfEdge
  rw [← frame] at boundaries
  exact executeDeletionInitialSweep_body_exact current valid registered _ head _ geometry.1 geometry.2 boundaries.1 boundaries.2 (fun _ => rfl) remaining key

end LNF.Reducible
