module
public import ColoredLabelIsomorphisms
public import FreeFiniteGroupQuotients

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {W : Type w} {I : Type z}

open Classical

/-- A literal permutation subgroup whose members preserve the source
colors. The subgroup may be a graph or parent-tree automorphism group. -/
structure ColoredPermutationSubgroup (tag : V → I) where
  member : LabelIso V V → Prop
  preserves : ∀ labels, member labels → ∀ v, tag (labels.forward v) = tag v
  identity : member (LabelIso.identity V)
  compose : ∀ first second, member first → member second → member (second.trans first)
  invert : ∀ labels, member labels → member labels.symm

abbrev ColoredSubgroupMember {tag : V → I} (group : ColoredPermutationSubgroup tag) :=
  {labels : LabelIso V V // group.member labels}

noncomputable def coloredSubgroupListing (vertices : FiniteListing V) (tag : V → I)
    (group : ColoredPermutationSubgroup tag) : FiniteListing (ColoredSubgroupMember group) :=
  subtypeListing (labelIsoListing vertices) group.member

def coloredSubgroupLabelAction (sourceTag : V → I) (targetTag : W → I)
    (group : ColoredPermutationSubgroup sourceTag) :
    FiniteGroupAction (ColoredSubgroupMember group) (ColoredLabelIso sourceTag targetTag) where
  one := ⟨LabelIso.identity V, group.identity⟩
  multiply first second := ⟨second.val.trans first.val,
    group.compose first.val second.val first.property second.property⟩
  inverse labels := ⟨labels.val.symm, group.invert labels.val labels.property⟩
  one_multiply := fun _ => Subtype.ext (label_iso_ext (fun _ => rfl))
  multiply_one := fun _ => Subtype.ext (label_iso_ext (fun _ => rfl))
  multiply_assoc := fun _ _ _ => Subtype.ext (label_iso_ext (fun _ => rfl))
  inverse_multiply := fun labels => Subtype.ext (label_iso_ext labels.val.left_inverse)
  multiply_inverse := fun labels => Subtype.ext (label_iso_ext labels.val.right_inverse)
  act := fun member labels => ⟨member.val.symm.trans labels.val,
    fun v => (labels.property (member.val.backward v)).trans
      (group.preserves member.val.symm (group.invert member.val member.property) v)⟩
  one_act := fun _ => Subtype.ext (label_iso_ext (fun _ => rfl))
  multiply_act := fun _ _ _ => Subtype.ext (label_iso_ext (fun _ => rfl))

theorem colored_subgroup_label_action_free (sourceTag : V → I) (targetTag : W → I)
    (group : ColoredPermutationSubgroup sourceTag) :
    FreeFiniteGroupAction (coloredSubgroupLabelAction sourceTag targetTag group) := by
  intro member labels fixed
  apply Subtype.ext
  apply label_iso_ext
  intro v
  have chart := congrArg (fun chart => chart.val.forward v) fixed
  have backwardFixed : member.val.backward v = v := label_iso_injective labels.val chart
  exact (congrArg member.val.forward backwardFixed).symm.trans (member.val.right_inverse v)

noncomputable def coloredSubgroupOrbitListing (source : FiniteListing V)
    (sourceTag : V → I) (targetTag : W → I) (base : ColoredLabelIso sourceTag targetTag)
    (group : ColoredPermutationSubgroup sourceTag) :
    FiniteListing (GroupActionOrbit (coloredSubgroupLabelAction sourceTag targetTag group)) :=
  groupActionOrbitListing (coloredSubgroupLabelAction sourceTag targetTag group)
    (coloredLabelIsoListing source sourceTag targetTag base)

/-- The orbit formula is exact for actual compatible labelings and a
specified automorphism subgroup, not an assumed divisibility rule. -/
theorem colored_subgroup_orbit_factorial_formula (source : FiniteListing V) (classes : FiniteListing I)
    (sourceTag : V → I) (targetTag : W → I) (base : ColoredLabelIso sourceTag targetTag)
    (group : ColoredPermutationSubgroup sourceTag) :
    (coloredSubgroupOrbitListing source sourceTag targetTag base group).elements.length =
      (classes.elements.map (fun i => Factorial (tagFiberListing source sourceTag i).elements.length)).prod /
        (coloredSubgroupListing source sourceTag group).elements.length := by
  have counted := free_group_orbit_division_count (coloredSubgroupLabelAction sourceTag targetTag group)
    (coloredSubgroupListing source sourceTag group) (coloredLabelIsoListing source sourceTag targetTag base)
    (colored_subgroup_label_action_free sourceTag targetTag group)
  rw [colored_label_factorial_product source classes sourceTag targetTag base] at counted
  exact counted

theorem colored_subgroup_factorial_divisibility (source : FiniteListing V) (classes : FiniteListing I)
    (sourceTag : V → I) (targetTag : W → I) (base : ColoredLabelIso sourceTag targetTag)
    (group : ColoredPermutationSubgroup sourceTag) :
    (coloredSubgroupListing source sourceTag group).elements.length ∣
      (classes.elements.map (fun i => Factorial (tagFiberListing source sourceTag i).elements.length)).prod := by
  have divides := free_group_orbit_divisibility (coloredSubgroupLabelAction sourceTag targetTag group)
    (coloredSubgroupListing source sourceTag group) (coloredLabelIsoListing source sourceTag targetTag base)
    (colored_subgroup_label_action_free sourceTag targetTag group)
  rw [colored_label_factorial_product source classes sourceTag targetTag base] at divides
  exact divides

end ReducibleFlow.Formal

