module

public import LNF.Reducible.DeletionFrozenPrefix
import LNF.Reducible.DeletionSweepGroups

public section

/-! Completeness of a literal enclosing sweep for a surviving original
loop child whose real entry is below h or from an earlier completed subtree.
Original family entries/back saturation and actual header/body frames are
used; no desired captured set or final natural family is supplied. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem deletionEnclosingSweepClosure_covers_natural (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v)
    (entries : FamilyEntries I original) (backs : SaturatedBackMembers I original)
    (head level key : V) (above : I.jungle.Anc level head) (different : level ≠ head)
    (headed : original key = some level)
    (placement : (I.jungle.Anc head key ∧ head ≠ key) ∨ I.jungle.post (some key) < I.jungle.pre (some head))
    (headers : V → Option V) (body remaining : List V)
    (nonheadFrame : ∀ vertex, original vertex ≠ some head → headers vertex = original vertex)
    (earlierBody : ∀ vertex, vertex ∈ body → ∀ parent, headers vertex = some parent →
      I.jungle.pre (some level) < I.jungle.pre (some parent))
    (natural : NaturalMembers I level key) :
    let query := fun v => findLoopHead I.jungle original strict v head
    DeletionSweepClosure I query head level (initializeDeletionSweep I query head level headers body remaining) key := by
  dsimp only
  let query := fun v => findLoopHead I.jungle original strict v head
  let initial := initializeDeletionSweep I query head level headers body remaining
  let region := fun v => I.jungle.Anc level v ∧ v ≠ level
  have currentHeaded : ∀ representative, original representative = some level → headers representative = some level := by
    intro representative originalHeaded
    have notHead : original representative ≠ some head := fun equal => different
      (Option.some.inj (originalHeaded.symm.trans equal))
    exact (nonheadFrame representative notHead).trans originalHeaded
  have fresh : ∀ representative, original representative = some level → representative ∉ body := by
    intro representative originalHeaded visited
    have rank := earlierBody representative visited level (currentHeaded representative originalHeaded)
    exact Nat.lt_irrefl _ rank
  have queryProperties : ∀ vertex, Reach (inside (fun x y => I.edge x y = true) region) key vertex →
      NaturalMembers I level vertex → original (query vertex) = some level ∧ ¬ I.jungle.Anc (query vertex) head := by
    intro vertex history returned
    exact frozen_query_direct_child_prefix I valid original strict proper entries backs head level key above headed placement history
      (entries_natural_members_lower I original entries backs returned)
  obtain ⟨last, before, lastEdge, lastBack⟩ := natural_return_before_header I natural
  have classification := (staticBack_iff I last level).mp lastBack
  have lastNatural : NaturalMembers I level last :=
    ⟨classification.1, classification.2, reach_edge ⟨classification.2, ancestor_refl I.jungle level, lastEdge⟩⟩
  have lastProperties := queryProperties last before lastNatural
  have lastClosure : DeletionSweepClosure I query head level initial (query last) :=
    PredClosure.seed ((deletionSweepSeeds_mem I query head level headers body (query last)).mpr
      ⟨fresh (query last) lastProperties.1, Or.inr (currentHeaded (query last) lastProperties.1), last, registered last,
        lastEdge, classification.1, lastBack, rfl⟩)
  have propagate : ∀ {a b}, Reach (inside (fun x y => I.edge x y = true) region) a b →
      Reach (inside (fun x y => I.edge x y = true) region) key a →
      Reach (inside (fun x y => I.edge x y = true) (I.jungle.Anc level)) b level →
      DeletionSweepClosure I query head level initial (query b) →
      DeletionSweepClosure I query head level initial (query a) := by
    intro a b walk
    induction walk with
    | refl => exact fun _ _ captured => captured
    | @tail source target history step ih =>
        intro start suffix targetCovered
        have sourceReturns := reach_trans (reach_edge ⟨step.1.1, step.2.1.1, step.2.2⟩) suffix
        have sourcePrefix := reach_trans start history
        have targetPrefix := Reach.tail sourcePrefix step
        have sourceNatural : NaturalMembers I level source := ⟨step.1.2, step.1.1, sourceReturns⟩
        have targetNatural : NaturalMembers I level target := ⟨step.2.1.2, step.2.1.1, suffix⟩
        have sourceProperties := queryProperties source sourcePrefix sourceNatural
        have targetProperties := queryProperties target targetPrefix targetNatural
        apply ih start sourceReturns
        by_cases representative : target = query target
        · have targetCaptured : DeletionSweepClosure I query head level initial target := by
            simpa only [← representative] using targetCovered
          have targetHeaded : original target = some level := by simpa only [← representative] using targetProperties.1
          have targetNotContaining : ¬ I.jungle.Anc target head := by simpa only [← representative] using targetProperties.2
          by_cases self : source = target
          · subst source
            exact targetCovered
          · by_cases back : staticBack I source target = true
            · have member := backs source target step.2.2 back
              have same : query source = target := findLoopHead_enclosing_group I.jungle original strict proper head level target above
                targetHeaded targetNotContaining (Or.inr member)
              rw [same]
              exact targetCaptured
            · have nonback : staticBack I source target = false := by
                cases value : staticBack I source target with
                | false => rfl
                | true => exact False.elim (back value)
              have expansion : DeletionSweepExpansion I query head level initial (query source) target :=
                (deletionSweepPredKeys_mem I query head level headers body target (query source)).mpr
                  ⟨fresh (query source) sourceProperties.1, Or.inr (currentHeaded (query source) sourceProperties.1),
                    source, registered source, step.2.2, self, nonback, rfl⟩
              exact PredClosure.pred expansion targetCaptured
        · have owned := findLoopHead_owns_source I.jungle original strict target head
          change query target = target ∨ TransitiveMembers original (query target) target at owned
          have targetGroup := owned.resolve_left (Ne.symm representative)
          have sourceGroup : source = query target ∨ TransitiveMembers original (query target) source := by
            by_cases same : source = query target
            · exact Or.inl same
            · exact Or.inr (entries (query target) source target step.2.2 same targetGroup)
          have same : query source = query target := findLoopHead_enclosing_group I.jungle original strict proper head level (query target) above
            targetProperties.1 targetProperties.2 sourceGroup
          rw [same]
          exact targetCovered
  have covered := propagate before Reach.refl lastNatural.2.2 lastClosure
  have fixed : query key = key := findLoopHead_stop I.jungle original strict key head level headed
    ((ancestor_iff_interval I.jungle level head).mp above)
  simpa only [fixed] using covered

theorem deletionEnclosingSweepRun_captures_natural (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v)
    (entries : FamilyEntries I original) (backs : SaturatedBackMembers I original)
    (head level key : V) (above : I.jungle.Anc level head) (different : level ≠ head)
    (headed : original key = some level)
    (placement : (I.jungle.Anc head key ∧ head ≠ key) ∨ I.jungle.post (some key) < I.jungle.pre (some head))
    (headers : V → Option V) (body remaining : List V)
    (nonheadFrame : ∀ vertex, original vertex ≠ some head → headers vertex = original vertex)
    (earlierBody : ∀ vertex, vertex ∈ body → ∀ parent, headers vertex = some parent →
      I.jungle.pre (some level) < I.jungle.pre (some parent))
    {final : DeletionSweepState V} {n : Nat}
    (run : DeletionSweepRun I (fun v => findLoopHead I.jungle original strict v head) head level
      (initializeDeletionSweep I (fun v => findLoopHead I.jungle original strict v head) head level headers body remaining) final n)
    (empty : final.queue = []) (natural : NaturalMembers I level key) : key ∈ final.body := by
  have fresh : ∀ candidate, candidate ∈ (initializeDeletionSweep I (fun v => findLoopHead I.jungle original strict v head)
      head level headers body remaining).queue → candidate ∉ body := by
    intro candidate queued
    exact (deletionSweepSeeds_mem I _ head level headers body candidate).mp queued |>.1
  exact deletionSweepRun_closure_complete fresh run empty
    (deletionEnclosingSweepClosure_covers_natural I valid registered original strict proper entries backs head level key above different
      headed placement headers body remaining nonheadFrame earlierBody natural)

end LNF.Reducible
