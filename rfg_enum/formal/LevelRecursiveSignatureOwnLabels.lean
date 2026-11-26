module
public import LevelRecursiveSignatureOwnCounts

@[expose] public section

/-! Both full-family maps from original-root own bits to native numeric
slot checks. No coefficient-fiber inhabitant or source certificate is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
open Classical

variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

noncomputable def levelRecursiveSignatureNumericOwnLabels (assemblyKey : Nat × Nat × Bool)
    (word : LevelPartialRecursiveKeyWord listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    LabelIso (LevelRecursiveNumericSelectedOwn
      (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition).elements
      assemblyKey (fun root => decide (children root.val)) (fun root => levelFiniteRefinedEntry (word root))
      (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root))
      entryKey childHistogram returnIn)
      (LevelRecursiveNumericSelectedOwn (finListing c).elements assemblyKey
        (fun i => levelSlotRootChildFlag (signatures i).rootColor)
        (fun i => levelFiniteRefinedEntry ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i))
        (fun i => levelFiniteRefinedHistogram ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i))
        (fun i => levelFiniteRefinedReturn ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i))
        entryKey childHistogram returnIn) := by
  let labels := levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation.val).val
  have childFlags : (fun i => decide (children (labels.forward i).val)) =
      (fun i => levelSlotRootChildFlag (signatures i).rootColor) :=
    funext (level_recursive_signature_child_flag listing colors signatures allocation)
  have entries : (fun i => levelFiniteRefinedEntry (word (labels.forward i))) =
      (fun i => levelFiniteRefinedEntry ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i)) :=
    funext (fun i => (level_recursive_signature_word_entry listing colors signatures allocation word i).symm)
  have interiors : (fun i => levelFiniteRefinedHistogram (word (labels.forward i))) =
      (fun i => levelFiniteRefinedHistogram ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i)) :=
    funext (fun i => funext (fun tag =>
      (level_recursive_signature_word_histogram listing colors signatures allocation word i tag).symm))
  have returns : (fun i => levelFiniteRefinedReturn (word (labels.forward i))) =
      (fun i => levelFiniteRefinedReturn ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i)) :=
    funext (fun i => (level_recursive_signature_word_return listing colors signatures allocation word i).symm)
  refine restrictedLabelIso (dependentPiReindexLabels labels (fun _ => Bool))
    (fun own => LevelRecursiveNumericOwnRule (fun root => levelFiniteRefinedEntry (word root)) own ∧
      levelRecursiveArithmeticSelection
        (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition).elements
        assemblyKey (fun root => decide (children root.val)) (fun root => levelFiniteRefinedEntry (word root))
        (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root)) own
        entryKey childHistogram returnIn)
    (fun own => LevelRecursiveNumericOwnRule
        (fun i => levelFiniteRefinedEntry ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i)) own ∧
      levelRecursiveArithmeticSelection (finListing c).elements assemblyKey
        (fun i => levelSlotRootChildFlag (signatures i).rootColor)
        (fun i => levelFiniteRefinedEntry ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i))
        (fun i => levelFiniteRefinedHistogram ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i))
        (fun i => levelFiniteRefinedReturn ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i))
        own entryKey childHistogram returnIn) ?_
  intro own
  have pulled : (dependentPiReindexLabels labels (fun _ => Bool)).forward own =
      (fun i => own (labels.forward i)) := rfl
  rw [pulled]
  have preserved := and_congr
    (level_recursive_numeric_own_rule_reindex labels (fun root => levelFiniteRefinedEntry (word root)) own)
    (level_recursive_arithmetic_selection_reindex (finListing c)
      (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition) labels
      assemblyKey (fun root => decide (children root.val)) (fun root => levelFiniteRefinedEntry (word root))
      (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root)) own
      entryKey childHistogram returnIn)
  simpa only [childFlags, entries, interiors, returns] using preserved

noncomputable def levelRecursiveSignatureFiniteOwnLabels (assemblyKey : Nat × Nat × Bool)
    (word : LevelPartialRecursiveKeyWord listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children)
    {childBudget : Nat} (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    LabelIso (LevelRecursiveNumericSelectedOwn
      (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition).elements
      assemblyKey (fun root => decide (children root.val)) (fun root => levelFiniteRefinedEntry (word root))
      (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root))
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))
      (LevelRecursiveFiniteSelectedOwn (finListing c).elements assemblyKey
        (fun i => levelSlotRootChildFlag (signatures i).rootColor)
        (fun i => (signatures i).size - 1) (fun i => levelSlotRecursiveChildBudget (signatures i))
        ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word) target) :=
  (levelRecursiveSignatureNumericOwnLabels listing colors signatures allocation assemblyKey word
    (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)).trans
    (levelRecursiveFiniteOwnLabels (finListing c) assemblyKey
      (fun i => levelSlotRootChildFlag (signatures i).rootColor)
      (fun i => (signatures i).size - 1) (fun i => levelSlotRecursiveChildBudget (signatures i))
      ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word) target
      (level_recursive_signature_own_degree_bound listing colors signatures allocation))

theorem level_recursive_signature_finite_own_forward (assemblyKey : Nat × Nat × Bool)
    (word : LevelPartialRecursiveKeyWord listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children)
    {childBudget : Nat} (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget)
    (own : LevelRecursiveNumericSelectedOwn
      (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition).elements
      assemblyKey (fun root => decide (children root.val)) (fun root => levelFiniteRefinedEntry (word root))
      (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root))
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)) (i : Fin c) :
    ((levelRecursiveSignatureFiniteOwnLabels listing colors signatures allocation assemblyKey word target).forward own).val i =
      own.val (levelRecursiveAllocationRoot colors allocation.val i) := rfl

end ReducibleFlow.Formal

