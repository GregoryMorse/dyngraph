module
public import LevelRecursiveNumericOwnRule

@[expose] public section

/-! The selected own-bit family depends ONLY on numeric recursive and
assembly coefficients, with both original/numeric bit inverse maps. -/
namespace ReducibleFlow.Formal

universe u w
variable {R : Type u} {V : Type w} {h : V}

abbrev LevelRecursiveNumericSelectedOwn (roots : List R) (assemblyKey : Nat × Nat × Bool)
    (isChild : R → Bool) (contentKey : R → Nat × Bool) (interior : R → (Nat × Bool) → Nat)
    (contentReturn : R → Nat) (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :=
  {ownEscape : R → Bool // LevelRecursiveNumericOwnRule contentKey ownEscape ∧
    levelRecursiveArithmeticSelection roots assemblyKey isChild contentKey interior contentReturn ownEscape entryKey childHistogram returnIn}

noncomputable def levelRecursiveNumericSelectedOwnListing (roots : FiniteListing R) (assemblyKey : Nat × Nat × Bool)
    (isChild : R → Bool) (contentKey : R → Nat × Bool) (interior : R → (Nat × Bool) → Nat)
    (contentReturn : R → Nat) (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    FiniteListing (LevelRecursiveNumericSelectedOwn roots.elements assemblyKey isChild contentKey interior contentReturn entryKey childHistogram returnIn) :=
  subtypeListing (functionListing roots boolListing false) _

open Classical

def levelPartialRecursiveNumericOwnLabels (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (assembly : LevelPartialRecursiveAssembly partition seeds ret) (contents : LevelPartialRecursiveContents partition seeds ret)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    LabelIso (LevelPartialRecursiveArithmeticOwnBits listing partition seeds children ret assembly contents entryKey childHistogram returnIn)
      (LevelRecursiveNumericSelectedOwn (levelPartialRootListing listing partition).elements
        (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          assembly.val (levelPartialAssemblyReturn partition ret)) (fun root => decide (children root.val))
        (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents)
        (levelPartialRecursiveChildCoefficient listing partition seeds children ret contents)
        (levelPartialRecursiveReturnCoefficient listing partition seeds ret contents) entryKey childHistogram returnIn) where
  forward := fun own => ⟨own.val.val,
    (level_partial_recursive_own_rule_numeric listing partition seeds ret contents own.val.val).mp own.val.property, own.property⟩
  backward := fun own => ⟨⟨own.val,
    (level_partial_recursive_own_rule_numeric listing partition seeds ret contents own.val).mpr own.property.1⟩, own.property.2⟩
  left_inverse := fun _ => Subtype.ext (Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext rfl

theorem level_partial_recursive_numeric_own_count (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (assembly : LevelPartialRecursiveAssembly partition seeds ret) (contents : LevelPartialRecursiveContents partition seeds ret)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    finiteCardinality ⟨levelPartialRecursiveArithmeticOwnBitsListing listing partition seeds children ret assembly contents entryKey childHistogram returnIn⟩ =
    finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing (levelPartialRootListing listing partition)
      (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        assembly.val (levelPartialAssemblyReturn partition ret)) (fun root => decide (children root.val))
      (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents)
      (levelPartialRecursiveChildCoefficient listing partition seeds children ret contents)
      (levelPartialRecursiveReturnCoefficient listing partition seeds ret contents) entryKey childHistogram returnIn⟩ :=
  cardinality_bijection _ _
    (levelPartialRecursiveNumericOwnLabels listing partition seeds children ret assembly contents entryKey childHistogram returnIn).forward
    (levelPartialRecursiveNumericOwnLabels listing partition seeds children ret assembly contents entryKey childHistogram returnIn).backward
    (levelPartialRecursiveNumericOwnLabels listing partition seeds children ret assembly contents entryKey childHistogram returnIn).left_inverse
    (levelPartialRecursiveNumericOwnLabels listing partition seeds children ret assembly contents entryKey childHistogram returnIn).right_inverse

end ReducibleFlow.Formal

