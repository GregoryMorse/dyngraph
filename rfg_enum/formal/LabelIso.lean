module
public import FiniteCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

/-- Label transport, separated from any particular graph relation. -/
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

def LabelIso.symm (iso : LabelIso V W) : LabelIso W V where
  forward := iso.backward
  backward := iso.forward
  left_inverse := iso.right_inverse
  right_inverse := iso.left_inverse

theorem label_iso_injective (iso : LabelIso V W) {a b : V}
    (same : iso.forward a = iso.forward b) : a = b := by
  have projected := congrArg iso.backward same
  simpa only [iso.left_inverse] using projected

theorem label_iso_backward_injective (iso : LabelIso V W) {a b : W}
    (same : iso.backward a = iso.backward b) : a = b :=
  label_iso_injective iso.symm same

theorem label_iso_option_some (iso : LabelIso V W) (value : Option V) (w : W) :
    Option.map iso.forward value = some w ↔ value = some (iso.backward w) := by
  cases value with
  | none => simp [Option.map]
  | some v =>
    change some (iso.forward v) = some w ↔ some v = some (iso.backward w)
    constructor
    · intro same
      have projected := congrArg iso.backward (Option.some.inj same)
      exact congrArg some ((iso.left_inverse v).symm.trans projected)
    · intro same
      have projected := congrArg iso.forward (Option.some.inj same)
      exact congrArg some (projected.trans (iso.right_inverse w))

theorem label_iso_option_roundtrip (iso : LabelIso V W) (value : Option V) :
    Option.map iso.backward (Option.map iso.forward value) = value := by
  cases value with
  | none => rfl
  | some v => exact congrArg some (iso.left_inverse v)

end ReducibleFlow.Formal

