module
public import ChildConePartition
public import InjectionCounting
public import SumCounting
public import FocusRootBit

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SubtreeRootPart {h : V} (tree : RootedParentTree V h) (p : V) :=
  {v : SubtreeVertex tree p // v.val = p}

def SubtreeProperPart {h : V} (tree : RootedParentTree V h) (p : V) :=
  {v : SubtreeVertex tree p // v.val ≠ p}

def subtreeProperToVertex {h : V} (tree : RootedParentTree V h) (p : V)
    (v : SubtreeProperPart tree p) : ProperTreeVertices tree p :=
  ⟨v.val.val, v.val.property, v.property⟩

def properVertexToSubtree {h : V} (tree : RootedParentTree V h) (p : V)
    (v : ProperTreeVertices tree p) : SubtreeProperPart tree p :=
  ⟨⟨v.val, v.property.1⟩, v.property.2⟩

theorem subtree_proper_vertex_subtree {h : V} (tree : RootedParentTree V h) (p : V)
    (v : SubtreeProperPart tree p) :
    properVertexToSubtree tree p (subtreeProperToVertex tree p v) = v := by
  apply Subtype.ext
  rfl

theorem proper_vertex_subtree_vertex {h : V} (tree : RootedParentTree V h) (p : V)
    (v : ProperTreeVertices tree p) :
    subtreeProperToVertex tree p (properVertexToSubtree tree p v) = v := by
  apply Subtype.ext
  rfl

noncomputable def subtreeRootPartListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) : FiniteListing (SubtreeRootPart tree p) :=
  subtypeListing (subtreeListing listing tree p) _

noncomputable def subtreeProperPartListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) : FiniteListing (SubtreeProperPart tree p) :=
  subtypeListing (subtreeListing listing tree p) _

theorem subtree_root_part_count {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) :
    finiteCardinality ⟨subtreeRootPartListing listing tree p⟩ = 1 := by
  rw [cardinality_bijection ⟨subtreeRootPartListing listing tree p⟩ ⟨unitListing⟩
    (fun _ => ()) (fun _ => ⟨subtreeRoot tree p, rfl⟩)
    (fun v => Subtype.ext (Subtype.ext v.property.symm)) (fun value => by cases value; rfl)]
  exact cardinality_from_listing ⟨unitListing⟩ unitListing

theorem subtree_proper_part_count {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) :
    finiteCardinality ⟨subtreeProperPartListing listing tree p⟩ =
      finiteCardinality ⟨properTreeListing listing tree p⟩ :=
  cardinality_bijection ⟨subtreeProperPartListing listing tree p⟩ ⟨properTreeListing listing tree p⟩
    (subtreeProperToVertex tree p) (properVertexToSubtree tree p)
    (subtree_proper_vertex_subtree tree p) (proper_vertex_subtree_vertex tree p)

theorem subtree_root_split_count {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) :
    finiteCardinality ⟨subtreeListing listing tree p⟩ =
      1 + finiteCardinality ⟨properTreeListing listing tree p⟩ := by
  have split : finiteCardinality ⟨subtreeListing listing tree p⟩ =
      finiteCardinality ⟨subtreeRootPartListing listing tree p⟩ +
      finiteCardinality ⟨subtreeProperPartListing listing tree p⟩ :=
    cardinality_predicate_split ⟨subtreeListing listing tree p⟩ (fun v => v.val = p)
      ⟨subtreeRootPartListing listing tree p⟩ ⟨subtreeProperPartListing listing tree p⟩
  rw [split, subtree_root_part_count listing tree p, subtree_proper_part_count listing tree p]

def childSubtreeToProper {h p c : V} (tree : RootedParentTree V h)
    (child : TreeChild tree p c) (v : SubtreeVertex tree c) : ProperTreeVertices tree p :=
  childConeToProper tree p ⟨⟨c, child⟩, v⟩

theorem child_subtree_proper_injective {h p c : V} (tree : RootedParentTree V h)
    (child : TreeChild tree p c) (a b : SubtreeVertex tree c)
    (same : childSubtreeToProper tree child a = childSubtreeToProper tree child b) : a = b := by
  have projected : a.val = b.val := congrArg (fun v : ProperTreeVertices tree p => v.val) same
  exact Subtype.ext projected

/-- Strict descent is on actual vertex cardinalities, not a stipulated rank. -/
theorem child_cone_strictly_smaller {h p c : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (child : TreeChild tree p c) :
    finiteCardinality ⟨subtreeListing listing tree c⟩ <
      finiteCardinality ⟨subtreeListing listing tree p⟩ := by
  have bound := cardinality_injection ⟨subtreeListing listing tree c⟩
    ⟨properTreeListing listing tree p⟩ (childSubtreeToProper tree child)
    (child_subtree_proper_injective tree child)
  rw [subtree_root_split_count listing tree p]
  omega

end ReducibleFlow.Formal

