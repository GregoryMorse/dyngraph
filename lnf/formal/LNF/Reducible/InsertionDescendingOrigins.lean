module

public import LNF.Reducible.InsertionFamilyOrigins

public section

/-!
Decreasing repair steps preserve real entry/member/provenance invariants.
Current HU, a current oracle and per-capture anchors are not premises.
The initial arriving entry/return/moved-lower/retention/provenance invariants
remain explicit here; the actual early-prefix binding is separate.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- Every query no later than the adopted source lies outside M. -/
theorem insertion_bounded_query_outside_moved (J : Jungle V) (moved : List V) (source target head : V)
    (adopted : J.realTreeEdge source target) (subtree : ∀ v, v ∈ moved ↔ J.Anc target v)
    (bounded : J.pre (some head) ≤ J.pre (some source)) : head ∉ moved := by
  intro movedHead
  have later := J.parent_strict target
  rw [adopted] at later
  have above := ((ancestor_iff_interval J target head).mp ((subtree head).mp movedHead)).1
  omega

omit [DecidableEq V] in
/-- A bounded query outside source's ancestor chain has NO natural key
in the target subtree. Actual tree ancestry comparability derives this
endpoint exclusion, without current domination or HU. -/
theorem insertion_nonancestor_bounded_natural_outside_target (I : CollapseInputs V) (source target head : V)
    (adopted : I.jungle.realTreeEdge source target)
    (bounded : I.jungle.pre (some head) ≤ I.jungle.pre (some source))
    (nonancestor : ¬ I.jungle.Anc head source) :
    ∀ v, NaturalMembers I head v → ¬ I.jungle.Anc target v := by
  intro v natural movedBelow
  have later := I.jungle.parent_strict target
  rw [adopted] at later
  have different : head ≠ target := by intro same; subst head; omega
  have belowTarget : I.jungle.Anc head target := by
    rcases ancestor_comparable I.jungle natural.2.1 movedBelow with below | reverse
    · exact below
    · have above := ((ancestor_iff_interval I.jungle target head).mp reverse).1
      omega
  exact nonancestor (real_tree_proper_ancestor_parent I.jungle adopted belowTarget different)

/-- A literal bounded singleton preserves ALL unchanged-edge entries,
ALL arriving members, actual initial/processed-query origins, current
returns and complete M lower families. Source-chain captures derive anchors
from old initial or later processed outside-M origins; every other query
derives endpoint exclusion geometrically. All real seeded/skip/reject cases
are handled. Initial induction invariants remain explicit, with no HU,
current oracle or per-capture anchor certificate. -/
theorem repair_step_entries_members_origins_without_hu (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    (processed : List V) (overlay : Overlay V) (proper : ProperEffective current.jungle state.headers overlay)
    (returned : OldReturnLinks current current state.headers overlay)
    (entries : NonbackEntriesExcept current (effectiveHeaders state.headers overlay.heads) source target)
    (movedLower : ∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) h v)
    (retainedInitial :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v)
    (origins :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      RepairFamilyOrigins current (effectiveHeaders state.headers initial.heads)
        (effectiveHeaders state.headers overlay.heads) (current.jungle.pre (some source) + 1) processed)
    (processedOutside : ∀ previous, previous ∈ processed → previous ∉ moved)
    (head : V) (bounded : current.jungle.pre (some head) ≤ current.jungle.pre (some source))
    (processedLater : ∀ previous, previous ∈ processed →
      current.jungle.pre (some head) < current.jungle.pre (some previous))
    {result : Overlay V} (success : repairStages current registered state.headers [head] overlay proper = some result) :
    NonbackEntriesExcept current (effectiveHeaders state.headers result.heads) source target ∧
      (∀ outer v, TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers result.heads) outer v) ∧
      (let strict := maintained_strict_headers old oldRegistered oldUnique state forest
       let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
       let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
       RepairFamilyOrigins current (effectiveHeaders state.headers initial.heads)
         (effectiveHeaders state.headers result.heads) (current.jungle.pre (some source) + 1) (head :: processed)) ∧
      OldReturnLinks current current state.headers result ∧
      (∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
        TransitiveMembers (effectiveHeaders state.headers result.heads) h v) := by
  dsimp only at retainedInitial origins ⊢
  have step : NonbackEntriesExcept current (effectiveHeaders state.headers result.heads) source target ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers result.heads) outer v := by
    by_cases headSource : current.jungle.Anc head source
    · by_cases seeded : current.vertices.any (repairSeeds current state.headers overlay proper head) = true
      · cases collected : collectValidate (repairCollection current state.headers overlay proper head) with
        | none =>
          rw [repairStages_rejected current registered state.headers head [] overlay proper seeded collected] at success
          contradiction
        | some body =>
          have localOrigins :
              let strict := maintained_strict_headers old oldRegistered oldUnique state forest
              let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
              let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
              ∀ outer key, current.jungle.pre (some outer) < current.jungle.pre (some head) →
                TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer key →
                  TransitiveMembers (effectiveHeaders state.headers initial.heads) outer key ∨
                  ∃ previous, previous ∉ moved ∧ current.jungle.pre (some head) < current.jungle.pre (some previous) ∧
                    current.jungle.Anc previous key ∧
                    (outer = previous ∨ TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer previous) := by
            dsimp only
            intro outer key earlier member
            have outerBound : current.jungle.pre (some outer) < current.jungle.pre (some source) + 1 := by omega
            rcases origins outer key outerBound member with initialMember | ⟨previous, recorded, carried, below⟩
            · exact Or.inl initialMember
            · exact Or.inr ⟨previous, processedOutside previous recorded, processedLater previous recorded, below, carried⟩
          have captured := repair_collect_entries_members_of_initial_or_processed_origin old current oldValid valid oldRegistered
            oldUnique registered state forest moved source target adopted subtree parents inclusion overlay proper returned
            head headSource entries movedLower retainedInitial localOrigins collected
          rw [repairStages_collected current registered state.headers head [] overlay proper seeded body collected] at success
          have same : writeBody overlay head body = result := Option.some.inj success
          exact same ▸ captured
      · have same : overlay = result := Option.some.inj (by
          simpa only [repairStages, if_neg seeded] using success)
        subst result
        exact ⟨entries, fun _ _ member => member⟩
    · exact repair_step_entries_except_of_natural_outside_target current valid source target registered state.headers overlay proper
        head entries (insertion_nonancestor_bounded_natural_outside_target current source target head adopted bounded headSource) success
  have nextOrigins := repair_step_family_origins current valid registered state.headers overlay proper returned _
    (current.jungle.pre (some source) + 1) processed origins head success step.2
  have nextReturns := deletion_repairStages_old_return_links current current valid registered state.headers [head]
    overlay proper returned (fun _ _ edge => edge) success
  refine ⟨step.1, step.2, nextOrigins, nextReturns, ?_⟩
  intro h movedH v natural
  have targetLater := current.jungle.parent_strict target
  rw [adopted] at targetLater
  have movedLater := ((ancestor_iff_interval current.jungle target h).mp ((subtree h).mp movedH)).1
  have headEarlier : current.jungle.pre (some head) < current.jungle.pre (some h) := by omega
  have earlier : ∀ query, query ∈ [head] → current.jungle.pre (some query) < current.jungle.pre (some h) := by
    intro query included
    have same := List.mem_singleton.mp included
    subst query
    exact headEarlier
  exact (repairStages_later_family_frame current registered state.headers h [head] overlay proper earlier success v).mp
    (movedLower h movedH v natural)

/-- The ENTIRE actual strictly decreasing bounded sequence preserves
entry/member/provenance/return/moved-lower invariants simultaneously. Every
passed capture DERIVES its anchors from real initial/processed origins.
Orders and bounds are explicit; no HU, oracle or stage-output certificate
is input. The initial arriving invariants are still separate obligations. -/
theorem repairStages_descending_origins_without_hu (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    (candidates : List V)
    (ordered : candidates.Pairwise (fun a b => current.jungle.pre (some b) < current.jungle.pre (some a)))
    (bounded : ∀ head, head ∈ candidates → current.jungle.pre (some head) ≤ current.jungle.pre (some source))
    (processed : List V) (overlay : Overlay V) (proper : ProperEffective current.jungle state.headers overlay)
    (returned : OldReturnLinks current current state.headers overlay)
    (entries : NonbackEntriesExcept current (effectiveHeaders state.headers overlay.heads) source target)
    (movedLower : ∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) h v)
    (retainedInitial :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v)
    (origins :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      RepairFamilyOrigins current (effectiveHeaders state.headers initial.heads)
        (effectiveHeaders state.headers overlay.heads) (current.jungle.pre (some source) + 1) processed)
    (processedOutside : ∀ previous, previous ∈ processed → previous ∉ moved)
    (processedLater : ∀ head, head ∈ candidates → ∀ previous, previous ∈ processed →
      current.jungle.pre (some head) < current.jungle.pre (some previous))
    {result : Overlay V}
    (success : repairStages current registered state.headers candidates overlay proper = some result) :
    NonbackEntriesExcept current (effectiveHeaders state.headers result.heads) source target ∧
      (∀ outer v, TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers result.heads) outer v) ∧
      (let strict := maintained_strict_headers old oldRegistered oldUnique state forest
       let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
       let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
       RepairFamilyOrigins current (effectiveHeaders state.headers initial.heads)
         (effectiveHeaders state.headers result.heads) (current.jungle.pre (some source) + 1) (candidates.reverse ++ processed)) ∧
      OldReturnLinks current current state.headers result ∧
      (∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
        TransitiveMembers (effectiveHeaders state.headers result.heads) h v) := by
  dsimp only at retainedInitial origins ⊢
  induction candidates generalizing overlay processed with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact ⟨entries, fun _ _ member => member, by simpa using origins, returned, movedLower⟩
  | cons head rest ih =>
    have tailOrdered := (List.pairwise_cons.mp ordered).2
    have tailEarlier := (List.pairwise_cons.mp ordered).1
    have headBound := bounded head (List.mem_cons_self ..)
    have tailBound : ∀ query, query ∈ rest → current.jungle.pre (some query) ≤ current.jungle.pre (some source) :=
      fun query member => bounded query (List.mem_cons_of_mem head member)
    have firstRun : repairStages current registered state.headers ([head] ++ rest) overlay proper = some result := success
    obtain ⟨middle, middleProper, stepped, continued⟩ := repairStages_split_success current registered state.headers
      [head] rest overlay proper firstRun
    obtain ⟨nextEntries, kept, nextOrigins, nextReturns, nextMoved⟩ := repair_step_entries_members_origins_without_hu
      old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents inclusion
      processed overlay proper returned entries movedLower retainedInitial origins processedOutside head headBound
      (processedLater head (List.mem_cons_self ..)) stepped
    have nextRetained : ∀ outer v,
        TransitiveMembers (effectiveHeaders state.headers
          (clearingOverlay old.jungle current.jungle state.headers
            (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved
            (affectedSet old.jungle current.jungle state.headers
              (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved)).heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v :=
      fun outer v member => kept outer v (retainedInitial outer v member)
    have nextOutside : ∀ previous, previous ∈ head :: processed → previous ∉ moved := by
      intro previous included
      rcases List.mem_cons.mp included with same | before
      · subst previous
        exact insertion_bounded_query_outside_moved current.jungle moved source target head adopted subtree headBound
      · exact processedOutside previous before
    have nextLater : ∀ query, query ∈ rest → ∀ previous, previous ∈ head :: processed →
        current.jungle.pre (some query) < current.jungle.pre (some previous) := by
      intro query included previous recorded
      rcases List.mem_cons.mp recorded with same | before
      · subst previous
        exact tailEarlier query included
      · exact processedLater query (List.mem_cons_of_mem head included) previous before
    have final := ih (ordered := tailOrdered) (bounded := tailBound) (processed := head :: processed)
      (overlay := middle) (proper := middleProper) (returned := nextReturns) (entries := nextEntries)
      (movedLower := nextMoved) (retainedInitial := nextRetained) (origins := nextOrigins)
      (processedOutside := nextOutside) (processedLater := nextLater) continued
    obtain ⟨finalEntries, finalKept, finalOrigins, finalReturns, finalMoved⟩ := final
    refine ⟨finalEntries, fun outer v member => finalKept outer v (kept outer v member), ?_, finalReturns, finalMoved⟩
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using finalOrigins

end LNF.Reducible
