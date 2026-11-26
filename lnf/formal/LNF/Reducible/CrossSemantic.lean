module

public import LNF.Reducible.Noop
import Dominator
import LNF.DominanceUpdate
import LNF.Reducible.NaturalBack
import LNF.Reducible.Parent

public section

/-! Cross insertion at a contained target reduces mathematically to insertion
back to its old direct header. The exact verdict and complete new forests
are derived from the old actual run, not assumed. The actual cross collector
and mixed driver are bound separately. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Old members remain members in every accepted fixed-jungle insertion. -/
theorem collapse_members_insert_mono_any (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState newState : CollapseState V} (oldRun : collapse I = some oldState)
    (source target : V) (newRun : collapse (withBackEdge I source target true) = some newState)
    {head v : V} (member : TransitiveMembers oldState.headers head v) :
    TransitiveMembers newState.headers head v := by
  exact natural_members_captured (withBackEdge I source target true) registered unique newRun
    (natural_members_insert_mono I source target head v
      (collapse_members_return I valid registered unique oldRun member))

/-- Entering an old loop through a non-back edge is reducible exactly when its immediate header already dominates the source. -/
theorem cross_insert_hu_iff_old_domination (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState)
    (source target head : V) (nonback : staticBack I source target = false)
    (link : oldState.headers target = some head)
    (currentValid : ValidInput (withBackEdge I source target true)) :
    HUreducible (collapseGraph (withBackEdge I source target true)) none ↔
      Dominates (collapseGraph I) none (some head) (some source) := by
  let current := withBackEdge I source target true
  constructor
  · intro reducible
    obtain ⟨newState, newRun⟩ := (j_reducible_iff_augmented_hu current currentValid registered unique).mpr reducible
    have oldMember : TransitiveMembers oldState.headers head target := TransitiveMembers.direct link
    have natural := collapse_members_return I valid registered unique oldRun oldMember
    have newMember := collapse_members_insert_mono_any I valid registered unique oldRun source target newRun oldMember
    have newDom := dominated_real_predecessor current head target source natural.1
      (collapse_header_dominance current registered unique newRun newMember)
      (by simp [current, withBackEdge])
    apply dominates_edges_subset (F := collapseGraph current) ?_ newDom
    intro a b edge
    rw [withBackEdge_insert_graph]
    exact Or.inl edge
  · intro returns
    apply back_dominated_augmented_hu current currentValid
    intro w candidate edge back
    have classification := (staticBack_iff current w candidate).mp back
    have oldEdge : I.edge w candidate = true := by
      by_cases changed : w = source ∧ candidate = target
      · obtain ⟨sameSource, sameTarget⟩ := changed
        subst w
        subst candidate
        change staticBack I source target = true at back
        rw [nonback] at back
        contradiction
      · simpa only [current, withBackEdge, if_neg changed] using edge
    have oldMember := natural_members_captured I registered unique oldRun
      (show NaturalMembers I candidate w from ⟨classification.1, classification.2,
        reach_edge ⟨classification.2, ancestor_refl I.jungle candidate, oldEdge⟩⟩)
    by_cases contains : TransitiveMembers oldState.headers candidate target
    · have sourceDom : Dominates (collapseGraph I) none (some candidate) (some source) := by
        rcases transitive_members_parent_cases oldState.headers link contains with same | outer
        · simpa only [same] using returns
        · exact dominates_trans (collapse_header_dominance I registered unique oldRun outer) returns
      rw [withBackEdge_insert_graph]
      exact dominates_insert_of_dominated_source (collapseGraph I) none (some source) (some target)
        (some candidate) (some w) sourceDom (collapse_header_dominance I registered unique oldRun oldMember)
    · apply dominates_single_entry_region (collapseGraph current) none (some candidate)
        (fun node => ∃ v, node = some v ∧ TransitiveMembers oldState.headers candidate v)
      · rintro ⟨v, impossible, _⟩
        contradiction
      · intro a b updated included
        rw [withBackEdge_insert_graph] at updated
        rcases updated with old | ⟨rfl, rfl⟩
        · exact collapse_member_augmented_entry I valid registered unique oldRun candidate a b old included
        · obtain ⟨v, equal, member⟩ := included
          have same : target = v := Option.some.inj equal
          subst v
          exact False.elim (contains member)
      · exact ⟨w, rfl, oldMember⟩

/-- The early ancestry rejection is justified even before the full collector checks domination. -/
theorem cross_second_entry_rejected (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState)
    (source target head : V) (nonback : staticBack I source target = false)
    (link : oldState.headers target = some head)
    (currentValid : ValidInput (withBackEdge I source target true)) (outside : ¬ I.jungle.Anc head source) :
    ¬ HUreducible (collapseGraph (withBackEdge I source target true)) none := by
  intro reducible
  have dominated := (cross_insert_hu_iff_old_domination I valid registered unique oldRun source target head
    nonback link currentValid).mp reducible
  exact outside (augmented_dominator_ancestor I valid head source dominated)

/-- The cross classifier and successful ancestry guard identify a genuine non-self back update at the old header. -/
theorem cross_direct_header_back (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState)
    (source target head : V) (cross : classify I.jungle source target = .cross)
    (link : oldState.headers target = some head) (below : I.jungle.Anc head source) :
    staticBack I source head = true := by
  have guards := (classifier_guards I.jungle source target .cross).mp cross
  apply (staticBack_iff I source head).mpr
  refine ⟨?_, below⟩
  intro same
  have headTarget := (collapse_stage_invariant I registered unique oldRun).links target head link |>.1
  exact guards.2.2.2 (same ▸ headTarget)

/-- The actual cross graph and the corresponding back graph have exactly the same acceptance verdict. -/
theorem cross_to_header_hu_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState)
    (source target head : V) (cross : classify I.jungle source target = .cross)
    (link : oldState.headers target = some head) (below : I.jungle.Anc head source)
    (currentValid : ValidInput (withBackEdge I source target true)) :
    HUreducible (collapseGraph (withBackEdge I source target true)) none ↔
      HUreducible (collapseGraph (withBackEdge I source head true)) none := by
  have guards := (classifier_guards I.jungle source target .cross).mp cross
  have nonback : staticBack I source target = false := by
    cases classified : staticBack I source target with
    | false => rfl
    | true => exact False.elim (guards.2.2.1 ((staticBack_iff I source target).mp classified).2)
  have back := cross_direct_header_back I registered unique oldRun source target head cross link below
  exact (cross_insert_hu_iff_old_domination I valid registered unique oldRun source target head nonback link
    currentValid).trans (back_insert_hu_iff_old_domination I valid registered unique source head back oldState oldRun).symm


/-- Retargeting a non-back insertion from a contained target to its immediate header preserves every return-path family. -/
theorem natural_members_cross_eq_back (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState)
    (source target head : V) (nonback : staticBack I source target = false)
    (link : oldState.headers target = some head) (candidate v : V) :
    NaturalMembers (withBackEdge I source target true) candidate v ↔
      NaturalMembers (withBackEdge I source head true) candidate v := by
  let E := fun a b => I.edge a b = true
  have returns := collapse_members_return I valid registered unique oldRun (TransitiveMembers.direct link)
  constructor
  · intro member
    have walk : Reach (inside (fun a b => (withBackEdge I source target true).edge a b = true)
      (I.jungle.Anc candidate)) v candidate := member.2.2
    rw [withBackEdge_insert_real] at walk
    by_cases sourceInside : I.jungle.Anc candidate source
    · by_cases targetInside : I.jungle.Anc candidate target
      · rw [inside_insert_eq _ _ source target sourceInside targetInside] at walk
        rcases reach_insert_decomposition.mp walk with old | ⟨before, after⟩
        · exact natural_members_insert_mono I source head candidate v ⟨member.1, member.2.1, old⟩
        · by_cases atHead : target = candidate
          · subst target
            by_cases self : source = candidate
            · subst source
              exact natural_members_insert_mono I candidate head candidate v ⟨member.1, member.2.1, before⟩
            · have back := (staticBack_iff I source candidate).mpr ⟨self, sourceInside⟩
              rw [nonback] at back
              contradiction
          · have oldMember := natural_members_captured I registered unique oldRun
              (show NaturalMembers I candidate target from ⟨atHead, targetInside, after⟩)
            have headInside : I.jungle.Anc candidate head := by
              rcases transitive_members_parent_cases oldState.headers link oldMember with same | outer
              · simpa only [same] using ancestor_refl I.jungle head
              · exact collapse_member_subtree I registered unique oldRun outer
            have headReturns : Reach (inside E (I.jungle.Anc candidate)) head candidate := by
              rcases transitive_members_parent_cases oldState.headers link oldMember with same | outer
              · subst candidate
                exact Reach.refl
              · exact (collapse_members_return I valid registered unique oldRun outer).2.2
            have beforeNew : Reach (inside (fun a b => (withBackEdge I source head true).edge a b = true)
                (I.jungle.Anc candidate)) v source := reach_mono (fun a b edge =>
                  ⟨edge.1, edge.2.1, withBackEdge_insert_mono I source head a b edge.2.2⟩) before
            have afterNew : Reach (inside (fun a b => (withBackEdge I source head true).edge a b = true)
                (I.jungle.Anc candidate)) head candidate := reach_mono (fun a b edge =>
                  ⟨edge.1, edge.2.1, withBackEdge_insert_mono I source head a b edge.2.2⟩) headReturns
            exact ⟨member.1, member.2.1, reach_trans
              (Reach.tail beforeNew ⟨sourceInside, headInside, by simp [withBackEdge]⟩) afterNew⟩
      · rw [inside_insert_off_target _ _ source target targetInside] at walk
        exact natural_members_insert_mono I source head candidate v ⟨member.1, member.2.1, walk⟩
    · rw [inside_insert_off_source _ _ source target sourceInside] at walk
      exact natural_members_insert_mono I source head candidate v ⟨member.1, member.2.1, walk⟩
  · intro member
    refine ⟨member.1, member.2.1, ?_⟩
    have walk : Reach (inside (fun a b => (withBackEdge I source head true).edge a b = true)
        (I.jungle.Anc candidate)) v candidate := member.2.2
    apply reach_simulate (walk := walk)
    intro a b edge
    by_cases changed : a = source ∧ b = head
    · obtain ⟨sameSource, sameHead⟩ := changed
      subst a
      subst b
      have targetInside := ancestor_trans edge.2.1 returns.2.1
      have first : Reach (inside (fun a b => (withBackEdge I source target true).edge a b = true)
          (I.jungle.Anc candidate)) source target := reach_edge ⟨edge.1, targetInside, by simp [withBackEdge]⟩
      have after : Reach (inside (fun a b => (withBackEdge I source target true).edge a b = true)
          (I.jungle.Anc candidate)) target head := reach_mono (fun a b old =>
            ⟨ancestor_trans edge.2.1 old.1, ancestor_trans edge.2.1 old.2.1,
              withBackEdge_insert_mono I source target a b old.2.2⟩) returns.2.2
      exact reach_trans first after
    · have old : I.edge a b = true := by
        simpa only [withBackEdge, if_neg changed] using edge.2.2
      exact reach_edge ⟨edge.1, edge.2.1, withBackEdge_insert_mono I source target a b old⟩

/-- Derived accepted cross and back executions have identical complete forests and types. -/
theorem cross_collapse_forest_eq_back (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {oldState : CollapseState V} (oldRun : collapse I = some oldState)
    (source target head : V) (cross : classify I.jungle source target = .cross)
    (link : oldState.headers target = some head) (below : I.jungle.Anc head source)
    (currentValid : ValidInput (withBackEdge I source target true))
    (dom : Dominates (collapseGraph I) none (some head) (some source)) :
    ∃ crossState backState,
      collapse (withBackEdge I source target true) = some crossState ∧
      collapse (withBackEdge I source head true) = some backState ∧
      crossState.headers = backState.headers ∧ crossState.types = backState.types ∧
      ∀ candidate v, v ∈ crossState.bodies candidate ↔ v ∈ backState.bodies candidate := by
  have guards := (classifier_guards I.jungle source target .cross).mp cross
  have nonback : staticBack I source target = false := by
    cases classified : staticBack I source target with
    | false => rfl
    | true => exact False.elim (guards.2.2.1 ((staticBack_iff I source target).mp classified).2)
  have back := cross_direct_header_back I registered unique oldRun source target head cross link below
  have backValid := withBackEdge_insert_valid I valid source head back
  have crossHU := (cross_insert_hu_iff_old_domination I valid registered unique oldRun source target head
    nonback link currentValid).mpr dom
  have backHU := (back_insert_hu_iff_old_domination I valid registered unique source head back oldState oldRun).mpr dom
  obtain ⟨crossState, crossRun⟩ := (j_reducible_iff_augmented_hu (withBackEdge I source target true)
    currentValid registered unique).mpr crossHU
  obtain ⟨backState, backRun⟩ := (j_reducible_iff_augmented_hu (withBackEdge I source head true)
    backValid registered unique).mpr backHU
  refine ⟨crossState, backState, crossRun, backRun, ?_⟩
  exact collapse_path_frame (withBackEdge I source target true) (withBackEdge I source head true)
    currentValid backValid registered unique registered unique crossRun backRun
    (natural_members_cross_eq_back I valid registered unique oldRun source target head nonback link)
    (fun v => (withBackEdge_diagonal I source target true guards.1 v).trans
      (withBackEdge_diagonal I source head true ((staticBack_iff I source head).mp back).1 v).symm)

end LNF.Reducible
