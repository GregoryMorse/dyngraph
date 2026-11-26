module
public import FocusForest

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def boolListing : FiniteListing Bool where
  elements := [false, true]
  nodup := by simp
  complete := by intro b; cases b <;> simp

def unitListing : FiniteListing Unit where
  elements := [()]
  nodup := by simp
  complete := by intro value; cases value; simp

/-- The inner root bit is forced on exactly for a childless cone. -/
def InnerFocusAssembly (V : Type u) :=
  {pair : FocusAssembly V × Bool // (∀ _v : V, False) → pair.snd = true}

noncomputable def innerFocusAssemblyListing (listing : FiniteListing V) :
    FiniteListing (InnerFocusAssembly V) :=
  subtypeListing (productListing (focusAssemblyListing listing) boolListing) _

def innerFocusFromProduct (nonempty : Nonempty V) (pair : FocusAssembly V × Bool) :
    InnerFocusAssembly V := ⟨pair, fun empty => False.elim (empty (Classical.choice nonempty))⟩

theorem inner_focus_product_inner (nonempty : Nonempty V) (assembly : InnerFocusAssembly V) :
    innerFocusFromProduct nonempty assembly.val = assembly := by
  apply Subtype.ext
  rfl

/-- Nonempty local assemblies have exactly two root-bit choices. -/
theorem inner_focus_count_nonempty (listing : FiniteListing V) (nonempty : Nonempty V) :
    finiteCardinality ⟨innerFocusAssemblyListing listing⟩ =
      2 * finiteCardinality ⟨focusAssemblyListing listing⟩ := by
  let pairsFinite : Nonempty (FiniteListing (FocusAssembly V × Bool)) :=
    ⟨productListing (focusAssemblyListing listing) boolListing⟩
  rw [cardinality_bijection ⟨innerFocusAssemblyListing listing⟩ pairsFinite
    Subtype.val (innerFocusFromProduct nonempty)
    (inner_focus_product_inner nonempty) (fun _ => rfl)]
  have product : finiteCardinality pairsFinite =
      finiteCardinality ⟨focusAssemblyListing listing⟩ * finiteCardinality ⟨boolListing⟩ :=
    cardinality_product ⟨focusAssemblyListing listing⟩ ⟨boolListing⟩ pairsFinite
  have two : finiteCardinality ⟨boolListing⟩ = 2 :=
    cardinality_from_listing ⟨boolListing⟩ boolListing
  rw [product, two, Nat.mul_comm]

def discreteFocusForest (V : Type u) : RootedFocusForest V :=
  ⟨fun _ => none, fun _ _ edge _ => by cases edge⟩

def discreteFocusDirect (V : Type u) : ForestDirectSet (discreteFocusForest V) :=
  ⟨fun _ => True, fun _ => Or.inl True.intro⟩

def discreteFocusAssembly (V : Type u) : FocusAssembly V :=
  ⟨⟨discreteFocusForest V, discreteFocusDirect V⟩, fun v => ⟨v, True.intro, .refl⟩⟩

theorem focus_assembly_empty_unique (empty : ∀ _v : V, False) (assembly : FocusAssembly V) :
    assembly = discreteFocusAssembly V := by
  apply Subtype.ext
  obtain ⟨⟨forest, direct⟩, reachable⟩ := assembly
  have forestEq : forest = discreteFocusForest V :=
    Subtype.ext (funext (fun v => False.elim (empty v)))
  cases forestEq
  have directEq : direct = discreteFocusDirect V :=
    Subtype.ext (funext (fun v => False.elim (empty v)))
  cases directEq
  rfl

theorem focus_assembly_count_empty (listing : FiniteListing V) (empty : ∀ _v : V, False) :
    finiteCardinality ⟨focusAssemblyListing listing⟩ = 1 := by
  rw [cardinality_bijection ⟨focusAssemblyListing listing⟩ ⟨unitListing⟩
    (fun _ => ()) (fun _ => discreteFocusAssembly V)
    (fun assembly => (focus_assembly_empty_unique empty assembly).symm)
    (fun value => by cases value; rfl)]
  exact cardinality_from_listing ⟨unitListing⟩ unitListing

def emptyInnerFocusAssembly (V : Type u) : InnerFocusAssembly V :=
  ⟨(discreteFocusAssembly V, true), fun _ => rfl⟩

theorem inner_focus_empty_unique (empty : ∀ _v : V, False) (assembly : InnerFocusAssembly V) :
    assembly = emptyInnerFocusAssembly V := by
  apply Subtype.ext
  apply Prod.ext
  · exact focus_assembly_empty_unique empty assembly.val.fst
  · exact assembly.property empty

/-- The zero-cone inner assembly has its root bit forced on, not two choices. -/
theorem inner_focus_count_empty (listing : FiniteListing V) (empty : ∀ _v : V, False) :
    finiteCardinality ⟨innerFocusAssemblyListing listing⟩ = 1 := by
  rw [cardinality_bijection ⟨innerFocusAssemblyListing listing⟩ ⟨unitListing⟩
    (fun _ => ()) (fun _ => emptyInnerFocusAssembly V)
    (fun assembly => (inner_focus_empty_unique empty assembly).symm)
    (fun value => by cases value; rfl)]
  exact cardinality_from_listing ⟨unitListing⟩ unitListing

end ReducibleFlow.Formal

