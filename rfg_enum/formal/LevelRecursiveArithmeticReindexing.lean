module
public import LevelRefinedSourceCanonicalCoefficientConvolution

@[expose] public section

/-! Complete arithmetic key/query transport under a genuine root-label
isomorphism. All histogram tags and every original forced own bit are retained. -/
namespace ReducibleFlow.Formal

universe u w
variable {I : Type u} {R : Type w}

theorem level_recursive_arithmetic_children_reindex (slots : FiniteListing I) (roots : FiniteListing R) (labels : LabelIso I R)
    (isChild : R → Bool) (contentKey : R → Nat × Bool) (interior : R → (Nat × Bool) → Nat)
    (ownEscape : R → Bool) (tag : Nat × Bool) :
    levelRecursiveArithmeticChildren roots.elements isChild contentKey interior ownEscape tag =
      levelRecursiveArithmeticChildren slots.elements (fun i => isChild (labels.forward i)) (fun i => contentKey (labels.forward i))
        (fun i => interior (labels.forward i)) (fun i => ownEscape (labels.forward i)) tag := by
  unfold levelRecursiveArithmeticChildren
  exact (weighted_sum_relabel slots roots labels _ _ (fun _ => rfl)).symm

theorem level_recursive_arithmetic_return_reindex (slots : FiniteListing I) (roots : FiniteListing R) (labels : LabelIso I R)
    (assemblyKey : Nat × Nat × Bool) (contentReturn : R → Nat) :
    levelRecursiveArithmeticReturn roots.elements assemblyKey contentReturn =
      levelRecursiveArithmeticReturn slots.elements assemblyKey (fun i => contentReturn (labels.forward i)) := by
  have sums := weighted_sum_relabel slots roots labels (fun i => contentReturn (labels.forward i)) contentReturn (fun _ => rfl)
  unfold levelRecursiveArithmeticReturn
  rw [sums]

theorem level_recursive_numeric_own_rule_reindex (labels : LabelIso I R) (contentKey : R → Nat × Bool) (ownEscape : R → Bool) :
    LevelRecursiveNumericOwnRule contentKey ownEscape ↔
      LevelRecursiveNumericOwnRule (fun i => contentKey (labels.forward i)) (fun i => ownEscape (labels.forward i)) := by
  constructor
  · intro forced i
    exact forced (labels.forward i)
  · intro forced root
    have selected := forced (labels.backward root)
    simpa only [labels.right_inverse] using selected

theorem level_recursive_arithmetic_selection_reindex (slots : FiniteListing I) (roots : FiniteListing R) (labels : LabelIso I R)
    (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool) (contentKey : R → Nat × Bool)
    (interior : R → (Nat × Bool) → Nat) (contentReturn : R → Nat) (ownEscape : R → Bool)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    levelRecursiveArithmeticSelection roots.elements assemblyKey isChild contentKey interior contentReturn ownEscape entryKey childHistogram returnIn ↔
      levelRecursiveArithmeticSelection slots.elements assemblyKey (fun i => isChild (labels.forward i)) (fun i => contentKey (labels.forward i))
        (fun i => interior (labels.forward i)) (fun i => contentReturn (labels.forward i)) (fun i => ownEscape (labels.forward i))
        entryKey childHistogram returnIn := by
  simp only [levelRecursiveArithmeticSelection, level_recursive_arithmetic_children_reindex slots roots labels,
    level_recursive_arithmetic_return_reindex slots roots labels]

end ReducibleFlow.Formal

