module

public import LNF.Reducible.DeletionContributions
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.ClearFamilies
import LNF.Reducible.CommitHeaders

public section

/-! A retained deletion-repair extra cannot float independently of the deleted
source. Its entire current prefix family contains that source. This invariant
is derived at actual clearing and preserved by every successful actual capture;
no current exact forest or desired final family is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every nonnatural prefix member brings the deleted source into its family. -/
@[expose] def DeletionExtraSource (I : CollapseInputs V) (headers : V → Option V) (source : V) : Prop :=
  ∀ head v, TransitiveMembers headers head v → ¬ NaturalMembers I head v →
    TransitiveMembers headers head source

/-- First use of the deleted edge in an unaffected old return proves that
the old family, and therefore the actual cleared family, contains its source. -/
theorem deletion_clearing_extra_source (old current : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b) :
    let strict := maintained_strict_headers old registered unique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    DeletionExtraSource current (effectiveHeaders state.headers
      (clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected).heads) source := by
  dsimp only
  intro head v member extra
  have initial := (maintained_clearing_members_exact old registered unique state forest current.jungle
    moved region parents head v).mp member
  have evidence := forest
  obtain ⟨oracle, executed, headers, _⟩ := evidence
  have oracleMember : TransitiveMembers oracle.headers head v := by
    rw [← headers]
    exact initial.2
  have natural := collapse_members_return old oldValid registered unique executed oracleMember
  have good : ∀ w, old.jungle.Anc head w →
      Reach (inside (fun a b => old.edge a b = true) (old.jungle.Anc head)) w head →
      old.jungle.Anc head w ∧ current.jungle.Anc head w := by
    intro w below returns
    refine ⟨below, ?_⟩
    by_cases same : w = head
    · subst w
      exact ancestor_refl current.jungle head
    · have oracleW := natural_members_captured old registered unique executed ⟨same, below, returns⟩
      have oldW : TransitiveMembers state.headers head w := by rwa [headers]
      exact unaffected_old_member_new_ancestor old.jungle current.jungle state.headers
        (maintained_strict_headers old registered unique state forest)
        (forest_exact_dominance_nested old registered unique state forest).ancestry
        state.types old.vertices moved registered region parents head w initial.1 oldW
  have both := reach_inside_of_returns (fun a b => old.edge a b = true) (old.jungle.Anc head)
    (fun w => old.jungle.Anc head w ∧ current.jungle.Anc head w) head good natural.2.2 Reach.refl
  rcases deletion_inside_return_first_cases old current source target single _ both with
    survives | ⟨before, deleted, after⟩
  · exact False.elim (extra ⟨natural.1, (good v natural.2.1 natural.2.2).2,
      reach_mono (fun _ _ edge => ⟨edge.1.2, edge.2.1.2, edge.2.2⟩) survives⟩)
  · have different : source ≠ head := by
      intro same
      subst source
      exact extra ⟨natural.1, (good v natural.2.1 natural.2.2).2,
        reach_mono (fun _ _ edge => ⟨edge.1.2, edge.2.1.2, edge.2.2⟩) before⟩
    have sourceNatural : NaturalMembers old head source :=
      ⟨different, deleted.1.1,
        reach_mono (fun _ _ edge => ⟨edge.1.1, edge.2.1.1, edge.2.2⟩)
          (reach_trans (reach_edge deleted) after)⟩
    have sourceOracle := natural_members_captured old registered unique executed sourceNatural
    have oldSource : TransitiveMembers state.headers head source := by rwa [headers]
    exact (maintained_clearing_members_exact old registered unique state forest current.jungle
      moved region parents head source).mpr ⟨initial.1, oldSource⟩

/-- Algebraic capture preservation: real captured keys and preservation of
old families suffice, even when some inherited descendants remain stale. -/
theorem body_write_extra_source (I : CollapseInputs V) (old updated : V → Option V)
    (source head : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some head else old v)
    (oldStrict : StrictHeaders I.jungle old) (newStrict : StrictHeaders I.jungle updated)
    (kept : ∀ outer v, TransitiveMembers old outer v → TransitiveMembers updated outer v)
    (captured : ∀ key, key ∈ body → NaturalMembers I head key)
    (invariant : DeletionExtraSource I old source) : DeletionExtraSource I updated source := by
  intro outer v member extra
  rcases body_write_all_members_gain I.jungle old updated head body writes oldStrict newStrict outer v member with
    inherited | ⟨anchor, key, included, group⟩
  · exact kept outer source (invariant outer v inherited extra)
  · have keyNatural := captured key included
    have acquired : NaturalMembers I head v ∨ TransitiveMembers updated head source := by
      rcases group with same | nested
      · subst key
        exact Or.inl keyNatural
      · by_cases innerNatural : NaturalMembers I key v
        · exact Or.inl (natural_members_nested I keyNatural innerNatural)
        · have keySource := invariant key v nested innerNatural
          have newKey : TransitiveMembers updated head key := by
            apply TransitiveMembers.direct
            rw [HeaderEdge, writes key, if_pos included]
          exact Or.inr (transitive_members_compose updated newKey (kept key source keySource))
    rcases anchor with same | parent
    · subst outer
      exact acquired.elim (fun natural => False.elim (extra natural)) id
    · rcases acquired with natural | sourceMember
      · by_cases parentNatural : NaturalMembers I outer head
        · exact False.elim (extra (natural_members_nested I parentNatural natural))
        · exact kept outer source (invariant outer head parent parentNatural)
      · exact transitive_members_compose updated (kept outer head parent) sourceMember

/-- The actual collector supplies all premises of capture preservation. -/
theorem deletion_collect_extra_source (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads)) (source : V)
    (invariant : DeletionExtraSource I (effectiveHeaders headers overlay.heads) source)
    (head : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    DeletionExtraSource I (effectiveHeaders headers (writeBody overlay head body).heads) source := by
  have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  exact body_write_extra_source I _ _ source head body (writeBody_effective_headers headers overlay head body)
    (properEffective_strict I.jungle headers overlay proper)
    (properEffective_strict I.jungle headers _ nextProper)
    (repair_collect_members_mono I valid registered headers overlay proper entries head collected)
    (fun key included => repair_collected_natural I valid registered headers overlay proper head collected included)
    invariant

/-- Arbitrary actual successful repair candidate lists preserve the source
invariant together with the nonback entries needed by every capture. -/
theorem deletion_repairStages_extra_source (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (candidates : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads)) (source : V)
    (invariant : DeletionExtraSource I (effectiveHeaders headers overlay.heads) source) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result) :
    DeletionExtraSource I (effectiveHeaders headers result.heads) source := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact invariant
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have nextEntries := repair_collect_nonback_entries I valid registered headers overlay proper entries head collected
        have nextInvariant := deletion_collect_extra_source I valid registered headers overlay proper entries
          source invariant head collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        exact ih _ nextProper nextEntries nextInvariant continued
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper entries invariant continued

/-- Bind the invariant to the actual computed clearing and candidate list. -/
theorem deletion_rehangStages_extra_source (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    DeletionExtraSource current (effectiveHeaders state.headers result.heads) source := by
  unfold rehangStages at success
  dsimp only at success
  exact deletion_repairStages_extra_source current valid registered state.headers _ _ _
    (deletion_clearing_nonback_entries old current oldValid oldRegistered oldUnique state forest moved region parents
      (single_deletion_edge_subset old current source target single)) source
    (deletion_clearing_extra_source old current oldValid oldRegistered oldUnique state forest moved region parents
      source target single) success

/-- Successful actual repair retains source membership for every extra. -/
theorem deletion_rehangRepair_extra_source (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    DeletionExtraSource current (effectiveHeaders state.headers result.overlay.heads) source := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved region parents success
  rw [same]
  exact deletion_rehangStages_extra_source old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents source target single executed

/-- Actual committed prefix membership is the same source-carrying relation. -/
theorem deletion_rehangRepair_committed_extra_source (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) :
    DeletionExtraSource current (commitOverlay result.overlay result.demotions selfEdge state).headers source := by
  rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved region parents
    success selfEdge]
  exact deletion_rehangRepair_extra_source old current oldValid valid oldRegistered oldUnique registered state forest
    moved region parents source target single success

end LNF.Reducible
