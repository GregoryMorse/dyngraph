module
public import SubtreeRestriction
public import SigmaCounting
public import SiblingAssembly

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def ProperTreeVertices {h : V} (tree : RootedParentTree V h) (p : V) :=
  {v // TreeCone tree p v ∧ v ≠ p}

def ChildConeDomain {h : V} (tree : RootedParentTree V h) (p : V) :=
  Sigma (fun c : SiblingVertex tree p => SubtreeVertex tree c.val)

def childConeToProper {h : V} (tree : RootedParentTree V h) (p : V)
    (pair : ChildConeDomain tree p) : ProperTreeVertices tree p :=
  ⟨pair.snd.val, tree_child_cone_subset tree pair.fst.property pair.snd.property, by
    intro same
    apply tree_child_cone_excludes_parent tree pair.fst.property
    simpa only [same] using pair.snd.property⟩

noncomputable def properToChildCone {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) (v : ProperTreeVertices tree p) : ChildConeDomain tree p :=
  let witness := tree_cone_child_partition tree listing.elements listing.complete v.property.1 v.property.2
  ⟨⟨Classical.choose witness, (Classical.choose_spec witness).1⟩,
    ⟨v.val, (Classical.choose_spec witness).2.1⟩⟩

theorem proper_child_cone_spec {h : V} (listing : FiniteListing V) (tree : RootedParentTree V h)
    (p : V) (v : ProperTreeVertices tree p) :
    ∀ d, TreeChild tree p d → TreeCone tree d v.val → d = (properToChildCone listing tree p v).fst.val :=
  (Classical.choose_spec
    (tree_cone_child_partition tree listing.elements listing.complete v.property.1 v.property.2)).2.2

theorem child_cone_domain_ext {h p : V} {tree : RootedParentTree V h}
    {first second : ChildConeDomain tree p} (child : first.fst = second.fst)
    (vertex : first.snd.val = second.snd.val) : first = second := by
  obtain ⟨c, v⟩ := first
  obtain ⟨d, w⟩ := second
  change c = d at child
  cases child
  have same : v = w := Subtype.ext vertex
  cases same
  rfl

theorem proper_child_cone_proper {h : V} (listing : FiniteListing V) (tree : RootedParentTree V h)
    (p : V) (v : ProperTreeVertices tree p) :
    childConeToProper tree p (properToChildCone listing tree p v) = v := by
  apply Subtype.ext
  rfl

theorem child_cone_proper_child_cone {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) (pair : ChildConeDomain tree p) :
    properToChildCone listing tree p (childConeToProper tree p pair) = pair := by
  apply child_cone_domain_ext
  · apply Subtype.ext
    exact (proper_child_cone_spec listing tree p (childConeToProper tree p pair)
      pair.fst.val pair.fst.property pair.snd.property).symm
  · rfl

noncomputable def subtreeListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (c : V) : FiniteListing (SubtreeVertex tree c) :=
  subtypeListing listing _

noncomputable def properTreeListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) : FiniteListing (ProperTreeVertices tree p) :=
  subtypeListing listing _

noncomputable def childRootListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) : FiniteListing (SiblingVertex tree p) :=
  subtypeListing listing _

noncomputable def childConeDomainListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) : FiniteListing (ChildConeDomain tree p) :=
  sigmaListing (childRootListing listing tree p) (fun c => subtreeListing listing tree c.val)

/-- Cardinality of the actual disjoint child-cone partition. This is the label
partition used by the recursive counting bridge, not a numerical definition. -/
theorem child_cone_partition_count {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) :
    finiteCardinality ⟨properTreeListing listing tree p⟩ =
      ((childRootListing listing tree p).elements.map (fun c =>
        finiteCardinality ⟨subtreeListing listing tree c.val⟩)).sum := by
  calc
    finiteCardinality ⟨properTreeListing listing tree p⟩ =
        finiteCardinality ⟨childConeDomainListing listing tree p⟩ :=
      cardinality_bijection ⟨properTreeListing listing tree p⟩ ⟨childConeDomainListing listing tree p⟩
        (properToChildCone listing tree p) (childConeToProper tree p)
        (proper_child_cone_proper listing tree p) (child_cone_proper_child_cone listing tree p)
    _ = _ := cardinality_sigma (childRootListing listing tree p)
      (fun c => ⟨subtreeListing listing tree c.val⟩) ⟨childConeDomainListing listing tree p⟩

end ReducibleFlow.Formal

