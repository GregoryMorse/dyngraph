module
public import LevelSignatureAllocationCounts

@[expose] public section

/-! Exact signature/allocation reindexing of the original independent
source decorations, retaining every assembly/content fiber and key filter. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret → Prop)
  (colors : LevelSlotColorSpec h marks children ret)

abbrev LevelMarkedSignatureDecorations :=
  Sigma (fun word : LevelSlotSignatureWord (listing.elements.length - 1) c =>
    Sigma (fun allocation : LevelSignatureAllocationStratum listing h marks children ret c (fun i => (word.val i).val) =>
      LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors allocation.val))

def levelMarkedSignatureFlattenLabels :
    LabelIso (LevelMarkedSignatureDecorations listing h marks children ret c selected colors)
      (Sigma (fun decorated : LevelSignatureAllocations listing h marks children ret c =>
        LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors decorated.snd.val)) where
  forward decorated := ⟨⟨decorated.fst, decorated.snd.fst⟩, decorated.snd.snd⟩
  backward decorated := ⟨decorated.fst.fst, ⟨decorated.fst.snd, decorated.snd⟩⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def levelMarkedSignatureDecorationLabels :
    LabelIso (LevelMarkedOrderedConeDecorations listing h (fun v => marks v ∨ children v) ret c selected)
      (LevelMarkedSignatureDecorations listing h marks children ret c selected colors) :=
  (levelMarkedAllocationDecorationLabels listing h marks children ret c selected colors).trans
    ((dependentSigmaReindexLabels (levelAllocationSignatureLabels listing colors c).symm
      (LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors)).symm.trans
      (levelMarkedSignatureFlattenLabels listing h marks children ret c selected colors).symm)

theorem level_marked_signature_original_roundtrip
    (ordered : LevelMarkedOrderedConeDecorations listing h (fun v => marks v ∨ children v) ret c selected) :
    (levelMarkedSignatureDecorationLabels listing h marks children ret c selected colors).backward
      ((levelMarkedSignatureDecorationLabels listing h marks children ret c selected colors).forward ordered) = ordered :=
  (levelMarkedSignatureDecorationLabels listing h marks children ret c selected colors).left_inverse ordered

theorem level_marked_signature_decorated_roundtrip
    (decorated : LevelMarkedSignatureDecorations listing h marks children ret c selected colors) :
    (levelMarkedSignatureDecorationLabels listing h marks children ret c selected colors).forward
      ((levelMarkedSignatureDecorationLabels listing h marks children ret c selected colors).backward decorated) = decorated :=
  (levelMarkedSignatureDecorationLabels listing h marks children ret c selected colors).right_inverse decorated

end ReducibleFlow.Formal

