module
public import LevelMarkedConeEscapeDegreeKeys

@[expose] public section

/-! Cone-root and free escape choices are independent in the full actual
decoration specification, including either physical-return position. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

def levelGraftWithEscapes {C F : Type u} {B : C → Type u}
    (data : LevelConeGraftData C F B) (own : C → Bool) (free : F → Bool) : LevelConeGraftData C F B :=
  {data with ownEscape := own, freeEscape := free}

theorem level_marked_decoration_escape_product_iff (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)
    (own : LevelPartialRoot partition → Bool) (free : LevelPartialFree partition → Bool) :
    LevelMarkedDecorationSpec listing partition (levelGraftWithEscapes data own free) seeds ret ↔
      LevelMarkedDecorationSpec listing partition (levelGraftWithOwnEscapes data own) seeds ret ∧
      LevelFreeEscapeRule (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        data.assembly (levelPartialAssemblyReturn partition ret) free := by
  constructor
  · intro varied
    exact ⟨⟨varied.seedNonroot, varied.properReturn, varied.roots, varied.covered, varied.contents,
      varied.assembly, spec.freeEscape, varied.marked, varied.physical⟩, varied.freeEscape⟩
  · rintro ⟨varied, escape⟩
    exact ⟨varied.seedNonroot, varied.properReturn, varied.roots, varied.covered, varied.contents,
      varied.assembly, escape, varied.marked, varied.physical⟩

abbrev LevelMarkedEscapeFiber (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) :=
  {escape : (LevelPartialRoot partition → Bool) × (LevelPartialFree partition → Bool) //
    LevelMarkedDecorationSpec listing partition (levelGraftWithEscapes data escape.1 escape.2) seeds ret}

noncomputable def levelMarkedEscapeFiberListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) : FiniteListing (LevelMarkedEscapeFiber listing partition data seeds ret) :=
  subtypeListing (productListing (functionListing (levelPartialRootListing listing partition) boolListing false)
    (functionListing (levelPartialFreeListing listing partition) boolListing false)) _

def levelMarkedEscapeProductLabels (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret) :
    LabelIso (LevelMarkedEscapeFiber listing partition data seeds ret)
      (LevelMarkedConeEscapeFiber listing partition data seeds ret ×
        LevelFreeEscapeBits (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          data.assembly (levelPartialAssemblyReturn partition ret)) where
  forward escape :=
    let constraints := (level_marked_decoration_escape_product_iff listing partition data seeds ret spec _ _).mp escape.property
    (⟨escape.val.1, constraints.1⟩, ⟨escape.val.2, constraints.2⟩)
  backward pair := ⟨(pair.1.val, pair.2.val),
    (level_marked_decoration_escape_product_iff listing partition data seeds ret spec _ _).mpr
      ⟨pair.1.property, pair.2.property⟩⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem level_marked_escape_product_count (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret) :
    finiteCardinality ⟨levelMarkedEscapeFiberListing listing partition data seeds ret⟩ =
      2 ^ selectionSize (levelPartialRootListing listing partition).elements (LevelConeNonReturnOut partition data ret) *
      2 ^ selectionSize (levelPartialFreeListing listing partition).elements
        (fun f => levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          data.assembly (levelPartialAssemblyReturn partition ret) f ≠ 0) := by
  let own := levelMarkedConeEscapeFiberListing listing partition data seeds ret
  let free := levelFreeEscapeBitsListing (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
    data.assembly (levelPartialAssemblyReturn partition ret)
  let labels := levelMarkedEscapeProductLabels listing partition data seeds ret spec
  rw [cardinality_bijection _ ⟨productListing own free⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse]
  rw [cardinality_product ⟨own⟩ ⟨free⟩ ⟨productListing own free⟩,
    level_marked_cone_escape_bits_count listing partition data seeds ret spec, level_free_escape_bits_count]

theorem level_marked_escape_graph_injective (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (first second : LevelMarkedEscapeFiber listing partition data seeds ret)
    (same : levelPartialGraftRelation partition (levelGraftWithEscapes data first.val.1 first.val.2) =
      levelPartialGraftRelation partition (levelGraftWithEscapes data second.val.1 second.val.2)) : first = second := by
  have equal := level_partial_graft_data_injective partition (levelGraftWithEscapes data first.val.1 first.val.2)
    (levelGraftWithEscapes data second.val.1 second.val.2) first.property.contents second.property.contents
    (fun _ a => seeds a.val) (levelPartialAssemblyReturn partition ret) first.property.assembly second.property.assembly
    first.property.roots second.property.roots same
  exact Subtype.ext (congrArg (fun d => (d.ownEscape, d.freeEscape)) equal)

end ReducibleFlow.Formal

