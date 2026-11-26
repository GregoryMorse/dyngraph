module
public import LevelRefinedSourceRecursiveComponentSum

@[expose] public section

/-! Pure arithmetic combination of ORIGINAL recursive coefficient keys.
Full return in-degree sums each source once; local q already contains its
content entry. These functions assume no graph or evaluator certificate. -/
namespace ReducibleFlow.Formal

universe u
variable {R : Type u}

def levelRecursiveArithmeticEntry (assemblyKey : Nat × Nat × Bool) : Nat × Bool :=
  (assemblyKey.1, assemblyKey.2.2)

def levelRecursiveArithmeticRootKey (contentKey : Nat × Bool) (ownEscape : Bool) : Nat × Bool :=
  (contentKey.1 - bitValue contentKey.2 + bitValue ownEscape, contentKey.2)

def levelRecursiveArithmeticChildren (roots : List R) (isChild : R → Bool)
    (contentKey : R → Nat × Bool) (interior : R → (Nat × Bool) → Nat)
    (ownEscape : R → Bool) (tag : Nat × Bool) : Nat :=
  (roots.map (fun root => interior root tag + bitValue (decide
    (isChild root = true ∧ levelRecursiveArithmeticRootKey (contentKey root) (ownEscape root) = tag)))).sum

def levelRecursiveArithmeticReturn (roots : List R) (assemblyKey : Nat × Nat × Bool) (contentReturn : R → Nat) : Nat :=
  bitValue assemblyKey.2.2 + (roots.map contentReturn).sum + assemblyKey.2.1

end ReducibleFlow.Formal

