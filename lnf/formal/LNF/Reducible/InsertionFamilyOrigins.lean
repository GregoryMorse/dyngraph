module

public import LNF.Reducible.InsertionProvenanceAnchors
import LNF.Reducible.CaptureFamilies

public section

/-!
Real mutation provenance for the decreasing repair induction.
Every bounded outer-family member is inherited from the fixed initial map
or carried by a recorded processed query whose current subtree contains it.
Passed body naturalness and real return links derive gained-member ancestry.
Arriving-member retention is explicit here and discharged by entry steps.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Actual family provenance, with a fixed initial map and an actual list
of processed queries. The bound selects outer families; it does not assume
their natural completeness or any desired output map. -/
@[expose] def RepairFamilyOrigins (I : CollapseInputs V) (initial headers : V → Option V)
    (limit : Nat) (processed : List V) : Prop :=
  ∀ outer v, I.jungle.pre (some outer) < limit → TransitiveMembers headers outer v →
    TransitiveMembers initial outer v ∨
      ∃ previous, previous ∈ processed ∧
        (outer = previous ∨ TransitiveMembers headers outer previous) ∧ I.jungle.Anc previous v

/-- Every real passed body write preserves initial-or-processed-query
provenance. Actual current returns and passed validation derive ancestry of
each gained inherited group. Existing processed-query links use the explicit
arriving-member retention supplied by the simultaneous entry induction.
No query order, current HU or completed family is assumed. -/
theorem repair_collect_family_origins (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (returned : OldReturnLinks I I headers overlay)
    (initial : V → Option V) (limit : Nat) (processed : List V)
    (origins : RepairFamilyOrigins I initial (effectiveHeaders headers overlay.heads) limit processed)
    (head : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body)
    (retained : ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
      TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v) :
    RepairFamilyOrigins I initial (effectiveHeaders headers (writeBody overlay head body).heads) limit (head :: processed) := by
  intro outer v bounded member
  have oldStrict := properEffective_strict I.jungle headers overlay proper
  have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  have newStrict := properEffective_strict I.jungle headers (writeBody overlay head body) nextProper
  have writes := writeBody_effective_headers headers overlay head body
  rcases body_write_all_members_gain I.jungle _ _ head body writes oldStrict newStrict outer v member with
    before | ⟨parent, key, included, group⟩
  · rcases origins outer v bounded before with oldMember | ⟨previous, recorded, carried, below⟩
    · exact Or.inl oldMember
    · refine Or.inr ⟨previous, List.mem_cons_of_mem head recorded, ?_, below⟩
      exact carried.elim Or.inl (fun link => Or.inr (retained outer previous link))
  · have natural := repair_collected_natural I valid registered headers overlay proper head collected included
    have below : I.jungle.Anc head v := by
      rcases group with same | inherited
      · exact same ▸ natural.2.1
      · exact ancestor_trans natural.2.1
          (transitive_members_natural_of_links I _ returned inherited).2.1
    have carried : outer = head ∨ TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer head :=
      parent.elim Or.inl (fun link => Or.inr (retained outer head link))
    exact Or.inr ⟨head, List.mem_cons_self .., carried, below⟩

/-- The literal successful singleton, including empty seed scans, carries
the same provenance to its actual returned map. Rejected seeded captures
cannot satisfy Some; passed body writes use the preceding real provenance
rule. Arriving-member retention remains explicit for this local rule. -/
theorem repair_step_family_origins (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (returned : OldReturnLinks I I headers overlay)
    (initial : V → Option V) (limit : Nat) (processed : List V)
    (origins : RepairFamilyOrigins I initial (effectiveHeaders headers overlay.heads) limit processed)
    (head : V) {result : Overlay V}
    (success : repairStages I registered headers [head] overlay proper = some result)
    (retained : ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
      TransitiveMembers (effectiveHeaders headers result.heads) outer v) :
    RepairFamilyOrigins I initial (effectiveHeaders headers result.heads) limit (head :: processed) := by
  by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
  · cases collected : collectValidate (repairCollection I headers overlay proper head) with
    | none =>
      rw [repairStages_rejected I registered headers head [] overlay proper seeded collected] at success
      contradiction
    | some body =>
      rw [repairStages_collected I registered headers head [] overlay proper seeded body collected] at success
      have same : writeBody overlay head body = result := Option.some.inj success
      subst result
      exact repair_collect_family_origins I valid registered headers overlay proper returned initial limit processed
        origins head collected retained
  · have same : overlay = result := Option.some.inj (by
      simpa only [repairStages, if_neg seeded] using success)
    subst result
    intro outer v bounded member
    rcases origins outer v bounded member with oldMember | ⟨previous, recorded, carried, below⟩
    · exact Or.inl oldMember
    · exact Or.inr ⟨previous, List.mem_cons_of_mem head recorded, carried, below⟩

end LNF.Reducible
