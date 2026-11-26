module
public import TreeAssembly

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def TreeEscapeSet {h : V} (tree : RootedParentTree V h) :=
  {escape : V → Prop // ¬ escape h ∧
    ∀ x, x ≠ h → (∀ c, ¬ TreeChild tree x c) → escape x}

def TreeEscapeFree {h : V} (tree : RootedParentTree V h) (v : V) : Prop :=
  v ≠ h ∧ ∃ c, TreeChild tree v c

theorem tree_escape_root_not_free {h : V} (tree : RootedParentTree V h) :
    ¬ TreeEscapeFree tree h := fun free => free.1 rfl

noncomputable def escapeBitsToSet {h : V} (tree : RootedParentTree V h)
    (bits : {v // TreeEscapeFree tree v} → Prop) : TreeEscapeSet tree := by
  classical
  exact ⟨fun v => if free : TreeEscapeFree tree v then bits ⟨v, free⟩ else v ≠ h, by
    constructor
    · simp only [dif_neg (tree_escape_root_not_free tree), ne_eq, not_true_eq_false, not_false_eq_true]
    · intro x notRoot childless
      have notFree : ¬ TreeEscapeFree tree x := by
        intro free
        obtain ⟨c, child⟩ := free.2
        exact childless c child
      simpa only [dif_neg notFree] using notRoot⟩

def escapeSetToBits {h : V} (tree : RootedParentTree V h) (escape : TreeEscapeSet tree) :
    {v // TreeEscapeFree tree v} → Prop := fun v => escape.val v.val

theorem escape_bits_set_bits {h : V} (tree : RootedParentTree V h)
    (bits : {v // TreeEscapeFree tree v} → Prop) :
    escapeSetToBits tree (escapeBitsToSet tree bits) = bits := by
  classical
  funext v
  change (if free : TreeEscapeFree tree v.val then bits ⟨v.val, free⟩ else v.val ≠ h) = bits v
  rw [dif_pos v.property]

theorem escape_set_bits_set {h : V} (tree : RootedParentTree V h) (escape : TreeEscapeSet tree) :
    escapeBitsToSet tree (escapeSetToBits tree escape) = escape := by
  classical
  apply Subtype.ext
  funext v
  change (if free : TreeEscapeFree tree v then escape.val v else v ≠ h) = escape.val v
  by_cases free : TreeEscapeFree tree v
  · rw [dif_pos free]
  · rw [dif_neg free]
    apply propext
    constructor
    · intro notRoot
      apply escape.property.2 v notRoot
      intro c child
      exact free ⟨notRoot, c, child⟩
    · intro selected equalRoot
      subst v
      exact escape.property.1 selected

noncomputable def treeEscapeListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) : FiniteListing (TreeEscapeSet tree) :=
  subtypeListing (predicateListing listing.elements listing.complete) _

noncomputable def treeEscapeFreeListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) : FiniteListing {v // TreeEscapeFree tree v} :=
  subtypeListing listing _

/-- Escape bits are free exactly at non-root internal tree vertices. -/
theorem tree_escape_count {h : V} (listing : FiniteListing V) (tree : RootedParentTree V h) :
    finiteCardinality ⟨treeEscapeListing listing tree⟩ =
      2 ^ (treeEscapeFreeListing listing tree).elements.length := by
  let freeVertices := treeEscapeFreeListing listing tree
  let bitsFinite : Nonempty (FiniteListing ({v // TreeEscapeFree tree v} → Prop)) :=
    ⟨predicateListing freeVertices.elements freeVertices.complete⟩
  rw [cardinality_bijection ⟨treeEscapeListing listing tree⟩ bitsFinite
    (escapeSetToBits tree) (escapeBitsToSet tree)
    (escape_set_bits_set tree) (escape_bits_set_bits tree)]
  exact cardinality_predicates freeVertices bitsFinite

end ReducibleFlow.Formal

