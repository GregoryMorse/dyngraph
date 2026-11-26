module
public import LevelRecursiveSignatureKeyLabels

@[expose] public section

/-! BOTH entire actual-root-key-word/numeric-slot-word inverse maps.
The genuine executable slot-word loop preserves every weighted sum. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

noncomputable def levelIndexedPartialRootLabels (indexed : LevelIndexedPartialPartition V h c) :
    LabelIso (Fin c) (LevelPartialRoot indexed.partition) where
  forward := levelIndexedPartialRootLabel indexed
  backward := fun root => Classical.choose (indexed.complete root.val root.property)
  left_inverse := fun i => indexed.distinct _ _ (Classical.choose_spec
    (indexed.complete (levelIndexedPartialRootLabel indexed i).val (levelIndexedPartialRootLabel indexed i).property))
  right_inverse := fun root => Subtype.ext (Classical.choose_spec (indexed.complete root.val root.property))

variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

noncomputable def levelRecursiveSignatureKeyWordLabels :
    LabelIso (LevelPartialRecursiveKeyWord listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children)
      (∀ i, LevelSlotRecursiveKey (signatures i)) :=
  (dependentPiReindexLabels (levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation.val).val)
    (LevelPartialRecursiveFiniteKey listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children)).trans
    (dependentPiFiberwiseLabels
      (fun i => LevelPartialRecursiveFiniteKey listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children
        (levelRecursiveAllocationRoot colors allocation.val i)) (fun i => LevelSlotRecursiveKey (signatures i))
      (levelRecursiveSignatureKeyLabels listing colors signatures allocation))

theorem level_recursive_signature_word_entry
    (word : LevelPartialRecursiveKeyWord listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children) (i : Fin c) :
    levelFiniteRefinedEntry ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i) =
      levelFiniteRefinedEntry (word (levelRecursiveAllocationRoot colors allocation.val i)) :=
  level_recursive_signature_key_entry listing colors signatures allocation i _

theorem level_recursive_signature_word_histogram
    (word : LevelPartialRecursiveKeyWord listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children)
    (i : Fin c) (tag : Nat × Bool) :
    levelFiniteRefinedHistogram ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i) tag =
      levelFiniteRefinedHistogram (word (levelRecursiveAllocationRoot colors allocation.val i)) tag :=
  level_recursive_signature_key_histogram listing colors signatures allocation i _ tag

theorem level_recursive_signature_word_return
    (word : LevelPartialRecursiveKeyWord listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children) (i : Fin c) :
    levelFiniteRefinedReturn ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i) =
      levelFiniteRefinedReturn (word (levelRecursiveAllocationRoot colors allocation.val i)) :=
  level_recursive_signature_key_return listing colors signatures allocation i _

theorem level_recursive_signature_executable_key_word_sum
    (weight : LevelPartialRecursiveKeyWord listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children → Nat) :
    ((levelPartialRecursiveKeyWordListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children).elements.map weight).sum =
      ((levelSlotRecursiveKeyWordListing signatures).elements.map (fun word =>
        weight ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).backward word))).sum := by
  let labels := levelRecursiveSignatureKeyWordLabels listing colors signatures allocation
  exact weighted_sum_relabel (levelPartialRecursiveKeyWordListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children)
    (levelSlotRecursiveKeyWordListing signatures) labels weight (fun word => weight (labels.backward word))
    (fun word => (congrArg weight (labels.left_inverse word)).symm)

end ReducibleFlow.Formal

