module
public import ForestLeafSieve
public import TaggedPredicateCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev OptionalQuotientSlot {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (allowed : V → Prop)
    (quotient : ForestRoot forest → ForestRoot forest → Prop) :=
  {arc : V × ForestRoot forest // allowed arc.1 ∧ arc.1 ≠ arc.2.val ∧
    (vertexForestRoot owners arc.1 = arc.2 ∨ quotient (vertexForestRoot owners arc.1) arc.2)}

def optionalQuotientTag {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (arc : OptionalQuotientSlot owners allowed quotient) : ForestRoot forest × ForestRoot forest :=
  (vertexForestRoot owners arc.val.1, arc.val.2)

abbrev FixedOptionalQuotient {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (allowed : V → Prop)
    (quotient : ForestRoot forest → ForestRoot forest → Prop) :=
  {optional : OptionalRootRelation V selected //
    (∀ a b, optional.val a b → allowed a) ∧ ForestRootGraph optional.val owners = quotient}

noncomputable def optionalQuotientSlotListing (vertices : FiniteListing V)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (quotient : ForestRoot forest → ForestRoot forest → Prop) :
    FiniteListing (OptionalQuotientSlot owners allowed quotient) :=
  subtypeListing (productListing vertices (subtypeListing vertices (fun v => ¬ selected v))) _

noncomputable def fixedOptionalQuotientListing (vertices : FiniteListing V)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (quotient : ForestRoot forest → ForestRoot forest → Prop) :
    FiniteListing (FixedOptionalQuotient owners allowed quotient) :=
  subtypeListing (subtypeListing (relationListing vertices.elements vertices.complete) _) _

def fixedOptionalSplit {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (optional : FixedOptionalQuotient owners allowed quotient) :
    CoverTagBits (@optionalQuotientTag V selected forest owners allowed quotient)
      (fun pair => quotient pair.1 pair.2) := by
  refine ⟨fun arc => optional.val.val arc.val.1 arc.val.2.val, ?_⟩
  intro pair required
  have crossing : ForestRootGraph optional.val.val owners pair.1 pair.2 :=
    (Iff.of_eq (congrFun (congrFun optional.property.2 pair.1) pair.2)).mpr required
  obtain ⟨different, a, owner, edge⟩ := crossing
  have ownerLabel : vertexForestRoot owners a = pair.1 := Subtype.ext owner
  let arc : OptionalQuotientSlot owners allowed quotient :=
    ⟨(a, pair.2), optional.property.1 a pair.2.val edge,
      (optional.val.property a pair.2.val edge).2,
      Or.inr (ownerLabel.symm ▸ required)⟩
  exact ⟨arc, Prod.ext ownerLabel rfl, edge⟩

def joinedOptionalRelation {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (bits : CoverTagBits (@optionalQuotientTag V selected forest owners allowed quotient)
      (fun pair => quotient pair.1 pair.2)) (a b : V) : Prop :=
  ∃ arc : OptionalQuotientSlot owners allowed quotient,
    arc.val.1 = a ∧ arc.val.2.val = b ∧ bits.val arc

theorem joined_optional_root_relation {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (bits : CoverTagBits (@optionalQuotientTag V selected forest owners allowed quotient)
      (fun pair => quotient pair.1 pair.2)) :
    ∀ a b, joinedOptionalRelation bits a b → ¬ selected b ∧ a ≠ b := by
  intro a b ⟨arc, source, target, _⟩
  exact ⟨target ▸ arc.val.2.property, source ▸ target ▸ arc.property.2.1⟩

theorem joined_optional_sources {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (bits : CoverTagBits (@optionalQuotientTag V selected forest owners allowed quotient)
      (fun pair => quotient pair.1 pair.2)) :
    ∀ a b, joinedOptionalRelation bits a b → allowed a := by
  intro a b ⟨arc, source, _, _⟩
  exact source ▸ arc.property.1

theorem joined_optional_quotient {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (loopless : Loopless quotient)
    (bits : CoverTagBits (@optionalQuotientTag V selected forest owners allowed quotient)
      (fun pair => quotient pair.1 pair.2)) :
    ForestRootGraph (joinedOptionalRelation bits) owners = quotient := by
  funext a b
  apply propext
  constructor
  · intro ⟨different, x, owner, arc, source, target, selectedBit⟩
    have sourceLabel : vertexForestRoot owners arc.val.1 = a :=
      Subtype.ext (source ▸ owner)
    have targetLabel : arc.val.2 = b := Subtype.ext target
    rcases arc.property.2.2 with diagonal | crossing
    · exact False.elim (different (sourceLabel.symm.trans (diagonal.trans targetLabel)))
    · exact sourceLabel ▸ targetLabel ▸ crossing
  · intro crossing
    have different : a ≠ b := fun same => loopless b (same ▸ crossing)
    obtain ⟨arc, label, chosen⟩ := bits.property (a, b) crossing
    have sourceLabel := congrArg Prod.fst label
    have targetLabel := congrArg Prod.snd label
    exact ⟨different, arc.val.1, congrArg Subtype.val sourceLabel,
      arc, rfl, congrArg Subtype.val targetLabel, chosen⟩

def fixedOptionalJoin {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop} (loopless : Loopless quotient)
    (bits : CoverTagBits (@optionalQuotientTag V selected forest owners allowed quotient)
      (fun pair => quotient pair.1 pair.2)) : FixedOptionalQuotient owners allowed quotient :=
  ⟨⟨joinedOptionalRelation bits, joined_optional_root_relation bits⟩,
    joined_optional_sources bits, joined_optional_quotient loopless bits⟩

theorem fixed_optional_join_split {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop} (loopless : Loopless quotient)
    (optional : FixedOptionalQuotient owners allowed quotient) :
    fixedOptionalJoin loopless (fixedOptionalSplit optional) = optional := by
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  apply propext
  constructor
  · intro ⟨arc, source, target, edge⟩
    exact source ▸ target ▸ edge
  · intro edge
    let root : ForestRoot forest := ⟨b, (optional.val.property a b edge).1⟩
    have supported : vertexForestRoot owners a = root ∨ quotient (vertexForestRoot owners a) root := by
      by_cases same : vertexForestRoot owners a = root
      · exact Or.inl same
      · apply Or.inr
        have crossing : ForestRootGraph optional.val.val owners (vertexForestRoot owners a) root :=
          ⟨same, a, rfl, edge⟩
        exact (Iff.of_eq (congrFun (congrFun optional.property.2 _) _)).mp crossing
    let arc : OptionalQuotientSlot owners allowed quotient :=
      ⟨(a, root), optional.property.1 a b edge, (optional.val.property a b edge).2, supported⟩
    exact ⟨arc, rfl, rfl, edge⟩

theorem fixed_optional_split_join {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop} (loopless : Loopless quotient)
    (bits : CoverTagBits (@optionalQuotientTag V selected forest owners allowed quotient)
      (fun pair => quotient pair.1 pair.2)) :
    fixedOptionalSplit (fixedOptionalJoin loopless bits) = bits := by
  apply Subtype.ext
  funext arc
  apply propext
  constructor
  · intro ⟨other, source, target, chosen⟩
    have same : other = arc := Subtype.ext (Prod.ext source (Subtype.ext target))
    exact same ▸ chosen
  · intro chosen
    exact ⟨arc, rfl, rfl, chosen⟩

def optionalQuotientLabels {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (allowed : V → Prop)
    (quotient : ForestRoot forest → ForestRoot forest → Prop) (loopless : Loopless quotient) :
    LabelIso (FixedOptionalQuotient owners allowed quotient)
      (CoverTagBits (@optionalQuotientTag V selected forest owners allowed quotient)
        (fun pair => quotient pair.1 pair.2)) :=
  ⟨fixedOptionalSplit, fixedOptionalJoin loopless,
    fixed_optional_join_split loopless, fixed_optional_split_join loopless⟩

end ReducibleFlow.Formal

