module

public import LNF.Reducible.InsertionOldCycleRanks
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.ClearFamilies
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
Local erased tree anchors and actual captures at source-chain headers
which were not old target ancestors. The computed clearing target header
rules out moved captured keys. No current HU or output certificate is used.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Local unchanged-edge entries propagate a family member up a real tree
path whose anchor is not an ancestor of the omitted edge's source. No
erased-input validity or global entry boundary is required. -/
theorem nonback_tree_anchor_at_erased (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V) (headers : V → Option V) (outer : V)
    (entries : NonbackEntriesAt (withBackEdge I omittedSource omittedTarget false) headers outer)
    (anchor key : V) (earlier : I.jungle.pre (some outer) < I.jungle.pre (some anchor))
    (below : I.jungle.Anc anchor key) (outsideSource : ¬ I.jungle.Anc anchor omittedSource)
    (member : TransitiveMembers headers outer key) : TransitiveMembers headers outer anchor := by
  revert member
  induction below with
  | refl => exact fun member => member
  | @tail previous finish history tree ih =>
    intro member
    have forward := I.jungle.parent_strict finish
    rw [tree] at forward
    have nonback : staticBack I previous finish = false := by
      apply Bool.eq_false_iff.mpr
      intro back
      have reverse := ((ancestor_iff_interval I.jungle finish previous).mp ((staticBack_iff I previous finish).mp back).2).1
      omega
    have anchorBefore := ((ancestor_iff_interval I.jungle anchor previous).mp history).1
    have different : previous ≠ outer := by intro same; subst previous; omega
    have notUpdated : ¬ (previous = omittedSource ∧ finish = omittedTarget) := by
      rintro ⟨same, _⟩
      exact outsideSource (same ▸ history)
    have erased : (withBackEdge I omittedSource omittedTarget false).edge previous finish = true := by
      change (if previous = omittedSource ∧ finish = omittedTarget then false else I.edge previous finish) = true
      rw [if_neg notUpdated]
      exact valid.realTree previous finish tree
    exact ih (entries previous finish erased nonback different member)

/-- Every key in the literal accepted body at a current source-chain
header which was NOT an old target ancestor is outside M. The ACTUAL
computed clearing target header, own post-query erased entries, current
return links and retained moved back sources derive a contradiction from
any moved key. Before entry/return/moved-lower induction invariants are
explicit; current HU, desired body and whole-run output are not premises. -/
theorem insertion_walk_nonold_target_collect_outside_moved (old current : CollapseInputs V)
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
    (overlay : Overlay V) (proper : ProperEffective current.jungle state.headers overlay)
    (returned : OldReturnLinks current current state.headers overlay)
    (entries : NonbackEntriesExcept current (effectiveHeaders state.headers overlay.heads) source target)
    (movedLower : ∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) h v)
    (head : V) (headSource : current.jungle.Anc head source) (notOldTarget : ¬ old.jungle.Anc head target)
    {body : List V} (collected : collectValidate (repairCollection current state.headers overlay proper head) = some body) :
    ∀ key, key ∈ body → key ∉ moved := by
  dsimp only at headed
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  have inclusion := single_insertion_edge_superset old current source target single
  have nextEntries := repair_collect_erased_nonback_at_of_later_entries current valid source target registered state.headers overlay
    proper head (entries head) (fun inner _ => entries inner) collected
  have nextReturned := deletion_collect_old_return_links current current valid registered state.headers overlay proper returned
    (fun _ _ edge => edge) head collected
  have nextUpper : ∀ h v, TransitiveMembers (effectiveHeaders state.headers (writeBody overlay head body).heads) h v →
      NaturalMembers current h v := fun _ _ member => transitive_members_natural_of_links current _ nextReturned member
  have headBefore := ((ancestor_iff_interval current.jungle head source).mp headSource).1
  have targetAfter := current.jungle.parent_strict target
  rw [adopted] at targetAfter
  have movedBack : ∀ h, h ∈ moved → ∀ a, current.edge a h = true → staticBack current a h = true →
      TransitiveMembers (effectiveHeaders state.headers (writeBody overlay head body).heads) h a := by
    intro h movedH a edge back
    have movedAfter := ((ancestor_iff_interval current.jungle target h).mp ((subtree h).mp movedH)).1
    have later : current.jungle.pre (some head) < current.jungle.pre (some h) := by omega
    have guard := (staticBack_iff current a h).mp back
    have natural : NaturalMembers current h a :=
      ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl current.jungle h, edge⟩⟩
    exact (dynamic_collect_later_members_frame current registered state.headers overlay proper head h collected later a).mp
      (movedLower h movedH a natural)
  obtain ⟨outer, link⟩ := headed
  have initialMember : TransitiveMembers (effectiveHeaders state.headers initial.heads) outer target := TransitiveMembers.direct link
  have origin := (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle moved region parents
    outer target).mp initialMember
  have evidence := forest
  obtain ⟨oracle, oldRun, oldHeaders, _⟩ := evidence
  have oldMember : TransitiveMembers oracle.headers outer target := by rw [← oldHeaders]; exact origin.2
  have oldNatural := collapse_members_return old oldValid oldRegistered oldUnique oldRun oldMember
  have clearingReturned := insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest
    moved region parents inclusion
  dsimp only at clearingReturned
  have currentNatural := transitive_members_natural_of_links current _ clearingReturned initialMember
  have outerSource := real_tree_proper_ancestor_parent current.jungle adopted currentNatural.2.1 (Ne.symm currentNatural.1)
  have outsideOuter := insertion_bounded_query_outside_moved current.jungle moved source target outer adopted subtree
    ((ancestor_iff_interval current.jungle outer source).mp outerSource).1
  have outsideSource : ¬ current.jungle.Anc target source := by
    intro reverse
    have bound := ((ancestor_iff_interval current.jungle target source).mp reverse).1
    omega
  intro key included movedKey
  have captured := body_write_captures_group _ _ head body (writeBody_effective_headers state.headers overlay head body)
    key included (Or.inl rfl)
  have atTarget := nonback_tree_anchor_at_erased current valid source target _ head nextEntries target key
    (by omega) ((subtree key).mp movedKey) outsideSource captured
  exact notOldTarget (old_tree_member_query_ancestor old current oldValid moved source target adopted subtree parents inclusion
    _ nextUpper head headSource outer outsideOuter nextEntries movedBack oldNatural.2.1 atTarget)

/-- An actual accepted capture at such a query preserves EVERY arriving
family and EVERY unchanged-edge entry. All enclosing anchors follow from
the newly derived moved-key exclusion and the literal current tree path.
The before induction invariants remain explicit; no capture-anchor, current
HU, supplied body or whole-run correctness certificate is assumed. -/
theorem insertion_walk_nonold_target_collect_entries_members (old current : CollapseInputs V)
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
    (overlay : Overlay V) (proper : ProperEffective current.jungle state.headers overlay)
    (returned : OldReturnLinks current current state.headers overlay)
    (entries : NonbackEntriesExcept current (effectiveHeaders state.headers overlay.heads) source target)
    (movedLower : ∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) h v)
    (head : V) (headSource : current.jungle.Anc head source) (notOldTarget : ¬ old.jungle.Anc head target)
    {body : List V} (collected : collectValidate (repairCollection current state.headers overlay proper head) = some body) :
    NonbackEntriesExcept current (effectiveHeaders state.headers (writeBody overlay head body).heads) source target ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers (writeBody overlay head body).heads) outer v := by
  have outside := insertion_walk_nonold_target_collect_outside_moved old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single headed overlay proper returned entries
    movedLower head headSource notOldTarget collected
  have anchors : ∀ outer key, current.jungle.pre (some outer) < current.jungle.pre (some head) →
      key ∈ body → TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer key →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer head := by
    intro outer key earlier included member
    have natural := repair_collected_natural current valid registered state.headers overlay proper head collected included
    exact nonback_tree_anchor_except_key_outside current valid source target _ entries outer head key earlier natural.2.1
      (fun movedBelow => outside key included ((subtree key).mpr movedBelow)) member
  exact ⟨repair_collect_nonback_entries_except_of_anchor current source target registered state.headers overlay proper entries
    head collected anchors, repair_collect_members_mono_of_anchor current registered state.headers overlay proper head collected anchors⟩

end LNF.Reducible
