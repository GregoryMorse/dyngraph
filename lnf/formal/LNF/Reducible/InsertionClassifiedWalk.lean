module

public import LNF.Reducible.InsertionWalkCaptureExclusion

public section

/-!
The whole source-ancestor walk preserves unchanged-edge entries and all
arriving members, including interleaved repeated queries. Query classes,
rather than a global rank order across the source restart, close the proof.
The real before invariants are explicit in this compositional module.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- A literal source-ancestor singleton preserves all entries and members.
Recomputation repeats reuse baseline back saturation; unaffected old target
ancestors reuse computed-clearing back saturation; every other passed
capture derives moved-key exclusion. No current HU, capture anchor, complete
query family or desired output certificate is supplied. Real before
entry/return/lower and baseline retention invariants remain explicit. -/
theorem insertion_walk_classified_step_entries_members (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (headed :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∃ outer, effectiveHeaders state.headers initial.heads target = some outer)
    (baseline : Overlay V)
    (baselineBack :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let recompute := recomputeCandidates current.jungle old.vertices moved affected
      ∀ h, h ∈ recompute → ∀ a, current.edge a h = true → staticBack current a h = true →
        TransitiveMembers (effectiveHeaders state.headers baseline.heads) h a)
    (overlay : Overlay V) (proper : ProperEffective current.jungle state.headers overlay)
    (returned : OldReturnLinks current current state.headers overlay)
    (entries : NonbackEntriesExcept current (effectiveHeaders state.headers overlay.heads) source target)
    (movedLower : ∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) h v)
    (retainedBaseline : ∀ outer v, TransitiveMembers (effectiveHeaders state.headers baseline.heads) outer v →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v)
    (retainedInitial :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v)
    (head : V) (headSource : current.jungle.Anc head source)
    {result : Overlay V} (success : repairStages current registered state.headers [head] overlay proper = some result) :
    NonbackEntriesExcept current (effectiveHeaders state.headers result.heads) source target ∧
      (∀ outer v, TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers result.heads) outer v) ∧
      OldReturnLinks current current state.headers result ∧
      (∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
        TransitiveMembers (effectiveHeaders state.headers result.heads) h v) := by
  dsimp only at baselineBack retainedInitial
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  have step : NonbackEntriesExcept current (effectiveHeaders state.headers result.heads) source target ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers result.heads) outer v := by
    by_cases repeated : head ∈ recompute
    · have backs : ∀ a, current.edge a head = true → staticBack current a head = true →
          TransitiveMembers (effectiveHeaders state.headers overlay.heads) head a :=
        fun a edge back => retainedBaseline head a (baselineBack head repeated a edge back)
      have noop := repairStages_all_back_members_noop current registered state.headers overlay proper [head]
        (fun query included => by
          have same := List.mem_singleton.mp included
          subst query
          exact backs)
      have same : overlay = result := Option.some.inj (noop.symm.trans success)
      subst result
      exact ⟨entries, fun _ _ member => member⟩
    · by_cases oldTarget : old.jungle.Anc head target
      · have untouched : head ∉ affected := by
          intro affectedHead
          exact repeated ((recomputeCandidates_mem current.jungle old.vertices moved affected oldRegistered head).mpr (Or.inr affectedHead))
        have clearingBack := insertion_clearing_old_target_ancestor_back_members old current oldValid valid oldRegistered oldUnique
          state forest moved source target adopted subtree parents single head headSource oldTarget untouched
        dsimp only at clearingBack
        have backs : ∀ a, current.edge a head = true → staticBack current a head = true →
            TransitiveMembers (effectiveHeaders state.headers overlay.heads) head a :=
          fun a edge back => retainedInitial head a (clearingBack a edge back)
        have noop := repairStages_all_back_members_noop current registered state.headers overlay proper [head]
          (fun query included => by
            have same := List.mem_singleton.mp included
            subst query
            exact backs)
        have same : overlay = result := Option.some.inj (noop.symm.trans success)
        subst result
        exact ⟨entries, fun _ _ member => member⟩
      · by_cases seeded : current.vertices.any (repairSeeds current state.headers overlay proper head) = true
        · cases collected : collectValidate (repairCollection current state.headers overlay proper head) with
          | none =>
            rw [repairStages_rejected current registered state.headers head [] overlay proper seeded collected] at success
            contradiction
          | some body =>
            have captured := insertion_walk_nonold_target_collect_entries_members old current oldValid valid oldRegistered oldUnique
              registered state forest moved source target adopted subtree parents single headed overlay proper returned entries movedLower
              head headSource oldTarget collected
            rw [repairStages_collected current registered state.headers head [] overlay proper seeded body collected] at success
            have same : writeBody overlay head body = result := Option.some.inj success
            exact same ▸ captured
        · have same : overlay = result := Option.some.inj (by
            simpa only [repairStages, if_neg seeded] using success)
          subst result
          exact ⟨entries, fun _ _ member => member⟩
  have nextReturned := deletion_repairStages_old_return_links current current valid registered state.headers [head] overlay proper
    returned (fun _ _ edge => edge) success
  refine ⟨step.1, step.2, nextReturned, ?_⟩
  intro h movedH v natural
  have headBefore := ((ancestor_iff_interval current.jungle head source).mp headSource).1
  have targetAfter := current.jungle.parent_strict target
  rw [adopted] at targetAfter
  have movedAfter := ((ancestor_iff_interval current.jungle target h).mp ((subtree h).mp movedH)).1
  have earlier : ∀ query, query ∈ [head] → current.jungle.pre (some query) < current.jungle.pre (some h) := by
    intro query included
    have same := List.mem_singleton.mp included
    subst query
    omega
  exact (repairStages_later_family_frame current registered state.headers h [head] overlay proper earlier success v).mp
    (movedLower h movedH v natural)

/-- EVERY successful source-ancestor sequence preserves all arriving
families, unchanged-edge entries, current return links and moved lower
families. ANY order and repetitions are allowed; the baseline recomputation
back sources stay available through all captures. No prior/later processed
rank assumption or current HU is needed. All base invariants are explicit,
and actual first-repair binding is a separate theorem. -/
theorem insertion_walk_classified_sequence_entries_members (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (headed :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∃ outer, effectiveHeaders state.headers initial.heads target = some outer)
    (baseline : Overlay V)
    (baselineBack :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let recompute := recomputeCandidates current.jungle old.vertices moved affected
      ∀ h, h ∈ recompute → ∀ a, current.edge a h = true → staticBack current a h = true →
        TransitiveMembers (effectiveHeaders state.headers baseline.heads) h a)
    (candidates : List V) (sourceAncestors : ∀ head, head ∈ candidates → current.jungle.Anc head source)
    (overlay : Overlay V) (proper : ProperEffective current.jungle state.headers overlay)
    (returned : OldReturnLinks current current state.headers overlay)
    (entries : NonbackEntriesExcept current (effectiveHeaders state.headers overlay.heads) source target)
    (movedLower : ∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) h v)
    (retainedBaseline : ∀ outer v, TransitiveMembers (effectiveHeaders state.headers baseline.heads) outer v →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v)
    (retainedInitial :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v)
    {result : Overlay V} (success : repairStages current registered state.headers candidates overlay proper = some result) :
    NonbackEntriesExcept current (effectiveHeaders state.headers result.heads) source target ∧
      (∀ outer v, TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers result.heads) outer v) ∧
      OldReturnLinks current current state.headers result ∧
      (∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
        TransitiveMembers (effectiveHeaders state.headers result.heads) h v) := by
  dsimp only at retainedInitial
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact ⟨entries, fun _ _ member => member, returned, movedLower⟩
  | cons head rest ih =>
    have firstRun : repairStages current registered state.headers ([head] ++ rest) overlay proper = some result := success
    obtain ⟨middle, middleProper, stepped, continued⟩ := repairStages_split_success current registered state.headers
      [head] rest overlay proper firstRun
    obtain ⟨nextEntries, kept, nextReturned, nextMoved⟩ := insertion_walk_classified_step_entries_members old current
      oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single headed
      baseline baselineBack overlay proper returned entries movedLower retainedBaseline retainedInitial head
      (sourceAncestors head (List.mem_cons_self ..)) stepped
    have final := ih (sourceAncestors := fun query included => sourceAncestors query (List.mem_cons_of_mem head included))
      (overlay := middle) (proper := middleProper) (returned := nextReturned) (entries := nextEntries)
      (movedLower := nextMoved)
      (retainedBaseline := fun outer v member => kept outer v (retainedBaseline outer v member))
      (retainedInitial := fun outer v member => kept outer v (retainedInitial outer v member)) continued
    exact ⟨final.1, fun outer v member => final.2.1 outer v (kept outer v member), final.2.2.1, final.2.2.2⟩

end LNF.Reducible
