module
public import StrongSetSections
public import PointedRegionFiberTransport

@[expose] public section

/-! Exact graph transport laws for the already proved strong SET atoms. -/
namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {W : Type w} {Z : Type z}

theorem strong_set_transport_comp (first : LabelIso V W) (second : LabelIso W Z)
    {loops : Bool} (atom : StrongSetAtom V loops) :
    strongSetTransportAtom second (strongSetTransportAtom first atom) =
      strongSetTransportAtom (first.trans second) atom := Subtype.ext rfl

theorem strong_set_transport_identity {loops : Bool} (atom : StrongSetAtom V loops) :
    strongSetTransportAtom (LabelIso.identity V) atom = atom := Subtype.ext rfl

theorem strong_set_transport_roundtrip (labels : LabelIso V W) {loops : Bool}
    (atom : StrongSetAtom V loops) :
    strongSetTransportAtom labels.symm (strongSetTransportAtom labels atom) = atom :=
  Subtype.ext (transported_relation_roundtrip labels atom.val)

theorem strong_set_transport_injective (labels : LabelIso V W) {loops : Bool}
    {first second : StrongSetAtom V loops}
    (same : strongSetTransportAtom labels first = strongSetTransportAtom labels second) : first = second :=
  (strong_set_transport_roundtrip labels first).symm.trans
    ((congrArg (strongSetTransportAtom labels.symm) same).trans (strong_set_transport_roundtrip labels second))

def strongSetAtomTransportLabels (labels : LabelIso V W) (loops : Bool) :
    LabelIso (StrongSetAtom V loops) (StrongSetAtom W loops) where
  forward := strongSetTransportAtom labels
  backward := strongSetTransportAtom labels.symm
  left_inverse := strong_set_transport_roundtrip labels
  right_inverse := strong_set_transport_roundtrip labels.symm

theorem strong_set_transport_fiber_equality {I : Type u} (fiber : I → Type w)
    {a b : I} (same : a = b) {loops : Bool} (atom : StrongSetAtom (fiber a) loops) :
    strongSetTransportAtom (fiberEqualityLabels fiber same) atom = same ▸ atom := by
  cases same
  exact Subtype.ext rfl

end ReducibleFlow.Formal

