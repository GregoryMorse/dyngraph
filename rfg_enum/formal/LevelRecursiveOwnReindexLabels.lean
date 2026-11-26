module
public import LevelRecursiveArithmeticReindexing

@[expose] public section

/-! Both maps for the complete own-bit family under root reindexing,
including empty coefficient fibers and the full infinite histogram query. -/
namespace ReducibleFlow.Formal

universe u w
variable {I : Type u} {R : Type w}

def levelRecursiveOwnReindexLabels (slots : FiniteListing I) (roots : FiniteListing R) (labels : LabelIso I R)
    (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool) (contentKey : R → Nat × Bool)
    (interior : R → (Nat × Bool) → Nat) (contentReturn : R → Nat)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    LabelIso (LevelRecursiveNumericSelectedOwn roots.elements assemblyKey isChild contentKey interior contentReturn
      entryKey childHistogram returnIn)
      (LevelRecursiveNumericSelectedOwn slots.elements assemblyKey (fun i => isChild (labels.forward i))
        (fun i => contentKey (labels.forward i)) (fun i => interior (labels.forward i))
        (fun i => contentReturn (labels.forward i)) entryKey childHistogram returnIn) :=
  restrictedLabelIso (dependentPiReindexLabels labels (fun _ => Bool)) _ _ (fun own =>
    and_congr (level_recursive_numeric_own_rule_reindex labels contentKey own)
      (level_recursive_arithmetic_selection_reindex slots roots labels assemblyKey isChild contentKey interior contentReturn own
        entryKey childHistogram returnIn))

theorem level_recursive_own_count_reindex (slots : FiniteListing I) (roots : FiniteListing R) (labels : LabelIso I R)
    (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool) (contentKey : R → Nat × Bool)
    (interior : R → (Nat × Bool) → Nat) (contentReturn : R → Nat)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing roots assemblyKey isChild contentKey interior contentReturn
      entryKey childHistogram returnIn⟩ =
    finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing slots assemblyKey (fun i => isChild (labels.forward i))
      (fun i => contentKey (labels.forward i)) (fun i => interior (labels.forward i))
      (fun i => contentReturn (labels.forward i)) entryKey childHistogram returnIn⟩ := by
  let ownLabels := levelRecursiveOwnReindexLabels slots roots labels assemblyKey isChild contentKey interior contentReturn
    entryKey childHistogram returnIn
  exact cardinality_bijection _ _ ownLabels.forward ownLabels.backward ownLabels.left_inverse ownLabels.right_inverse

theorem level_recursive_own_count_inputs_congr (slots : FiniteListing I) (assemblyKey : Nat × Nat × Bool)
    (firstChild secondChild : I → Bool) (firstEntry secondEntry : I → Nat × Bool)
    (firstInterior secondInterior : I → (Nat × Bool) → Nat) (firstReturn secondReturn : I → Nat)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)
    (children : firstChild = secondChild) (entries : firstEntry = secondEntry)
    (interiors : firstInterior = secondInterior) (returns : firstReturn = secondReturn) :
    finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing slots assemblyKey firstChild firstEntry firstInterior firstReturn
      entryKey childHistogram returnIn⟩ =
    finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing slots assemblyKey secondChild secondEntry secondInterior secondReturn
      entryKey childHistogram returnIn⟩ := by
  cases children
  cases entries
  cases interiors
  cases returns
  rfl

end ReducibleFlow.Formal

