module
public import LevelMarkedConeEscapeVariation
public import LevelFreeEscapeCounting

@[expose] public section

/-! Exact plain and degree-refined counts of independently varied cone
root escapes in the complete decoration family. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

abbrev LevelMarkedConeEscapeFiber (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) :=
  {escape : LevelPartialRoot partition → Bool //
    LevelMarkedDecorationSpec listing partition (levelGraftWithOwnEscapes data escape) seeds ret}

noncomputable def levelMarkedConeEscapeFiberListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) : FiniteListing (LevelMarkedConeEscapeFiber listing partition data seeds ret) :=
  subtypeListing (functionListing (levelPartialRootListing listing partition) boolListing false) _

noncomputable def levelMarkedConeEscapePredicateLabels (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret) :
    LabelIso (LevelMarkedConeEscapeFiber listing partition data seeds ret)
      (CoverPredicate (fun c => ¬ LevelConeNonReturnOut partition data ret c)) where
  forward escape := ⟨fun c => escape.val c = true,
    (level_marked_decoration_own_escape_iff listing partition data seeds ret spec escape.val).mp escape.property⟩
  backward cover := ⟨fun c => decide (cover.val c),
    (level_marked_decoration_own_escape_iff listing partition data seeds ret spec _).mpr
      (fun c zero => by simp [cover.property c zero])⟩
  left_inverse := by
    intro escape
    apply Subtype.ext
    funext c
    cases shape : escape.val c <;> simp [shape]
  right_inverse := by
    intro cover
    apply Subtype.ext
    funext c
    exact propext (by simp)

theorem level_marked_cone_escape_bits_count (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret) :
    finiteCardinality ⟨levelMarkedConeEscapeFiberListing listing partition data seeds ret⟩ =
      2 ^ selectionSize (levelPartialRootListing listing partition).elements (LevelConeNonReturnOut partition data ret) := by
  let cones := levelPartialRootListing listing partition
  let labels := levelMarkedConeEscapePredicateLabels listing partition data seeds ret spec
  rw [cardinality_bijection _ ⟨coverPredicateListing cones (fun c => ¬ LevelConeNonReturnOut partition data ret c)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse, cover_predicate_count]
  have split := selection_size_complement cones.elements (fun c => ¬ LevelConeNonReturnOut partition data ret c)
  simp only [not_not] at split
  change selectionSize cones.elements (LevelConeNonReturnOut partition data ret) +
    selectionSize cones.elements (fun c => ¬ LevelConeNonReturnOut partition data ret c) = cones.elements.length at split
  have exponent : cones.elements.length - selectionSize cones.elements (fun c => ¬ LevelConeNonReturnOut partition data ret c) =
      selectionSize cones.elements (LevelConeNonReturnOut partition data ret) := by
    omega
  rw [exponent]

theorem level_marked_cone_escape_graph_injective (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V)
    (first second : LevelMarkedConeEscapeFiber listing partition data seeds ret)
    (same : levelPartialGraftRelation partition (levelGraftWithOwnEscapes data first.val) =
      levelPartialGraftRelation partition (levelGraftWithOwnEscapes data second.val)) : first = second := by
  have equal := level_partial_graft_data_injective partition (levelGraftWithOwnEscapes data first.val)
    (levelGraftWithOwnEscapes data second.val) first.property.contents second.property.contents
    (fun _ a => seeds a.val) (levelPartialAssemblyReturn partition ret) first.property.assembly second.property.assembly
    first.property.roots second.property.roots same
  exact Subtype.ext (congrArg (fun d => d.ownEscape) equal)

abbrev LevelMarkedConeEscapeDegreeFiber (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (s : Nat) :=
  {escape : LevelMarkedConeEscapeFiber listing partition data seeds ret //
    selectionSize (levelPartialRootListing listing partition).elements (fun c => escape.val c = true) = s}

noncomputable def levelMarkedConeEscapeDegreeFiberListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (s : Nat) :
    FiniteListing (LevelMarkedConeEscapeDegreeFiber listing partition data seeds ret s) :=
  subtypeListing (levelMarkedConeEscapeFiberListing listing partition data seeds ret) _

noncomputable def levelMarkedConeEscapeDegreeLabels (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret) (s : Nat) :
    LabelIso (LevelMarkedConeEscapeDegreeFiber listing partition data seeds ret s)
      (DegreeCover (levelPartialRootListing listing partition) (fun c => ¬ LevelConeNonReturnOut partition data ret c) s) where
  forward escape := ⟨(levelMarkedConeEscapePredicateLabels listing partition data seeds ret spec).forward escape.val,
    escape.property⟩
  backward cover := ⟨(levelMarkedConeEscapePredicateLabels listing partition data seeds ret spec).backward cover.val, by
    change selectionSize (levelPartialRootListing listing partition).elements (fun c => decide (cover.val.val c) = true) = s
    have flags : (fun c => decide (cover.val.val c) = true) = cover.val.val := by
      funext c
      exact propext (by simp)
    rw [flags]
    exact cover.property⟩
  left_inverse escape := Subtype.ext ((levelMarkedConeEscapePredicateLabels listing partition data seeds ret spec).left_inverse escape.val)
  right_inverse cover := Subtype.ext ((levelMarkedConeEscapePredicateLabels listing partition data seeds ret spec).right_inverse cover.val)

theorem level_marked_cone_escape_degree_bits_count (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret) (s : Nat) :
    finiteCardinality ⟨levelMarkedConeEscapeDegreeFiberListing listing partition data seeds ret s⟩ =
      if selectionSize (levelPartialRootListing listing partition).elements (fun c => ¬ LevelConeNonReturnOut partition data ret c) ≤ s then
        Binomial (selectionSize (levelPartialRootListing listing partition).elements (LevelConeNonReturnOut partition data ret))
          (s - selectionSize (levelPartialRootListing listing partition).elements (fun c => ¬ LevelConeNonReturnOut partition data ret c))
      else 0 := by
  let cones := levelPartialRootListing listing partition
  let labels := levelMarkedConeEscapeDegreeLabels listing partition data seeds ret spec s
  rw [cardinality_bijection _ ⟨degreeCoverListing cones (fun c => ¬ LevelConeNonReturnOut partition data ret c) s⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse, degree_cover_count]
  have split := selection_size_complement cones.elements (fun c => ¬ LevelConeNonReturnOut partition data ret c)
  simp only [not_not] at split
  change selectionSize cones.elements (LevelConeNonReturnOut partition data ret) +
    selectionSize cones.elements (fun c => ¬ LevelConeNonReturnOut partition data ret c) = cones.elements.length at split
  have exponent : cones.elements.length - selectionSize cones.elements (fun c => ¬ LevelConeNonReturnOut partition data ret c) =
      selectionSize cones.elements (LevelConeNonReturnOut partition data ret) := by omega
  rw [exponent]

end ReducibleFlow.Formal

