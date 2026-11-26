module

public import LNF.Reducible.InsertionCollectionFrames
import LNF.Reducible.DeletionFamilies
import LNF.Reducible.CaptureFamilies

public section

/-!
Once a family is CURRENT-natural and complete, every later successful
natural fixed-key capture preserves it, irrespective of capture rank,
candidate order or repetitions. Apply this to arbitrary actual repair
sequences and to the literal enclosing singleton phase, without HU.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Capturing only already-inherited members at their own header leaves
its entire family unchanged, including every inherited group. -/
theorem body_write_already_members_frame (headers updated : V → Option V) (head : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some head else headers v)
    (insideKeys : ∀ v, v ∈ body → TransitiveMembers headers head v) (v : V) :
    TransitiveMembers updated head v ↔ TransitiveMembers headers head v := by
  constructor
  · intro member
    induction member with
    | @direct target edge =>
      by_cases included : target ∈ body
      · exact insideKeys target included
      · rw [HeaderEdge, writes target, if_neg included] at edge
        exact TransitiveMembers.direct edge
    | @inner parent target _ edge ih =>
      by_cases included : target ∈ body
      · exact insideKeys target included
      · rw [HeaderEdge, writes target, if_neg included] at edge
        exact TransitiveMembers.inner ih edge
  · exact body_write_keeps_members headers updated head body writes

/-- Actual accepted natural fixed-seed collection preserves ANY family
already exactly CURRENT-natural, at EVERY relative rank. Earlier captures
use the fixed-key subtree frame; later ones use current natural ancestry
and return composition to derive wholly inside/outside captures. All body
facts are derived from actual validation. Current HU is not required. -/
theorem dynamic_collected_complete_family_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head outer : V) (seeds : V → Bool)
    (nonself : seeds head = false)
    (seedFixed : ∀ key, seeds key = true →
      findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) key head = key)
    (seedNatural : ∀ key, seeds key = true → NaturalMembers I head key)
    (family : ∀ v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v ↔ NaturalMembers I outer v)
    {body : List V} (collected : collectValidate (dynamicCollection I headers overlay proper head seeds) = some body) (v : V) :
    TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v ↔ NaturalMembers I outer v := by
  have bodyNatural : ∀ key, key ∈ body → NaturalMembers I head key := by
    intro key included
    exact dynamic_collected_natural_of_validation I valid registered headers overlay proper head seeds seedNatural collected included
  have next := dynamic_collected_proper_of_nonself_seeds I registered headers overlay proper head seeds nonself collected
  have writes := writeBody_effective_headers headers overlay head body
  by_cases same : head = outer
  · subst head
    exact (body_write_already_members_frame _ _ outer body writes
      (fun key included => (family key).mpr (bodyNatural key included)) v).trans (family v)
  · by_cases earlier : I.jungle.pre (some head) < I.jungle.pre (some outer)
    · exact (dynamic_collected_later_members_of_seed_fixed I registered headers overlay proper head outer seeds
        nonself seedFixed collected earlier v).symm.trans (family v)
    · have unequal : I.jungle.pre (some outer) ≠ I.jungle.pre (some head) := by
        intro equal
        exact same (Option.some.inj (I.jungle.pre_injective _ _ equal.symm))
      have later : I.jungle.pre (some outer) < I.jungle.pre (some head) := by omega
      by_cases nested : TransitiveMembers (effectiveHeaders headers overlay.heads) outer head
      · have keys : ∀ key, key ∈ body → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key := by
          intro key included
          exact (family key).mpr (natural_members_nested I ((family head).mp nested) (bodyNatural key included))
        exact (body_write_inside_family_frame I.jungle _ _ outer head body writes
          (properEffective_strict I.jungle headers overlay proper)
          (properEffective_strict I.jungle headers (writeBody overlay head body) next) nested keys v).trans (family v)
      · have outsideKeys : ∀ key, key ∈ body → ¬ TransitiveMembers (effectiveHeaders headers overlay.heads) outer key := by
          intro key included member
          have outerNatural := (family key).mp member
          have headBelow := (bodyNatural key included).2.1
          rcases ancestor_comparable I.jungle outerNatural.2.1 headBelow with below | above
          · exact nested ((family head).mpr (natural_members_tree_ancestor I valid below same headBelow outerNatural))
          · have reverse := proper_ancestor_pre_lt above same
            omega
        exact (body_write_outside_family_frame _ _ outer head body writes same nested outsideKeys v).trans (family v)

/-- An arbitrary ACTUAL successful repair sequence preserves EVERY
already complete current-natural family, even when it includes that header,
changes relative rank order or repeats candidates. No omitted-header/order,
current HU or desired result-map premise is used. -/
theorem repairStages_complete_family_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (candidates : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (outer : V)
    (family : ∀ v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v ↔ NaturalMembers I outer v)
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    ∀ v, TransitiveMembers (effectiveHeaders headers result.heads) outer v ↔ NaturalMembers I outer v := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact family
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have seedNatural : ∀ key, repairSeeds I headers overlay proper head key = true → NaturalMembers I head key := by
          intro key selected
          have included := (collected_body_exact _ registered collected key).mpr (PredClosure.seed selected)
          exact repair_collected_natural I valid registered headers overlay proper head collected included
        have afterFamily := dynamic_collected_complete_family_frame I valid registered headers overlay proper head outer
          (repairSeeds I headers overlay proper head) (repairSeeds_excludes_head I headers overlay proper head)
          (repairSeeds_fixed I headers overlay proper head) seedNatural family collected
        have continued : repairStages I registered headers rest (writeBody overlay head body)
            (dynamic_collect_preserves_proper I registered headers overlay proper head collected) = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        exact ih _ _ afterFamily continued
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper family continued

/-- The ACTUAL enclosing phase preserves ANY already complete CURRENT
family, irrespective of its rank relative to the target-read header.
Literal target-entry geometry supplies natural seeds; the real computed
singleton and guard supply fixedness and head exclusion. No HU or wanted
output map is input; the complete BEFORE family is an inductive invariant. -/
theorem insertionEnclosingStages_complete_family_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source target outer : V)
    (targetEntry : ∀ head, effectiveHeaders headers overlay.heads target = some head →
      head = source ∨ NaturalMembers I head source)
    (family : ∀ v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v ↔ NaturalMembers I outer v)
    {after : Overlay V} (completed : insertionEnclosingStages I headers overlay proper source target = some after) :
    ∀ v, TransitiveMembers (effectiveHeaders headers after.heads) outer v ↔ NaturalMembers I outer v := by
  cases read : effectiveHeaders headers overlay.heads target with
  | none =>
    have unchanged := insertionEnclosingStages_none I headers overlay proper source target read
    have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
    subst after
    exact family
  | some head =>
    let key := findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) source head
    by_cases guarded : key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head
    · rcases targetEntry head read with same | sourceNatural
      · subst head
        have sameKey : key = source := findLoopHead_at_own_header I.jungle _ _
          (fun v p edge => (proper v p edge).1) source
        exact False.elim (guarded.1 sameKey)
      · have keyNatural := findLoopHeadOverlay_natural_seed I valid headers overlay proper source head sourceNatural guarded.1
        cases collected : collectValidate (dynamicCollection I headers overlay proper head (fun v => decide (v = key))) with
        | none =>
          have rejected := insertionEnclosingStages_rejected I headers overlay proper source target head read guarded collected
          rw [rejected] at completed
          contradiction
        | some body =>
          have executed := insertionEnclosingStages_collected I headers overlay proper source target head read guarded collected
          have same : writeBody overlay head body = after := Option.some.inj (executed.symm.trans completed)
          subst after
          have nonself : (fun v => decide (v = key)) head = false := by
            apply Bool.eq_false_iff.mpr
            intro selected
            exact guarded.1 (of_decide_eq_true selected).symm
          have seedFixed : ∀ v, decide (v = key) = true →
              findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) v head = v := by
            intro v selected
            have same : v = key := of_decide_eq_true selected
            subst v
            exact findLoopHeadOverlay_idempotent I headers overlay proper source head
          have seedNatural : ∀ v, decide (v = key) = true → NaturalMembers I head v := by
            intro v selected
            have same : v = key := of_decide_eq_true selected
            subst v
            exact keyNatural
          exact dynamic_collected_complete_family_frame I valid registered headers overlay proper head outer
            (fun v => decide (v = key)) nonself seedFixed seedNatural family collected
    · have unchanged : insertionEnclosingStages I headers overlay proper source target = some overlay := by
        rw [insertionEnclosingStages, read]
        dsimp only
        exact if_neg guarded
      have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
      subst after
      exact family

end LNF.Reducible
