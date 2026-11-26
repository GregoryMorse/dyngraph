module
public import SelfcoreOriginalNodeMReturnReconstruction

@[expose] public section

/-! Complete physical shooter transport through a genuine graph isomorphism
that fixes the fresh return. BOTH maps retain each physical some-coordinate. -/
namespace ReducibleFlow.Formal
open Classical
universe u v

public theorem portPrivate_SelfcoreReturnIsoShooterTransport_someImage {C : Type u} {D : Type v}
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none) (a : C) :
    ∃ b,iso.forward (some a)=some b := by
  cases seen : iso.forward (some a) with
  | none =>
    have impossible : (some a : Option C)=none := iso_injective iso (seen.trans fresh.symm)
    cases impossible
  | some b => exact ⟨b,rfl⟩

public theorem portPrivate_SelfcoreReturnIsoShooterTransport_backwardFresh {C : Type u} {D : Type v}
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none) : iso.backward none=none :=
  (congrArg iso.backward fresh).symm.trans (iso.left_inverse none)

public noncomputable def bodyLabels {C : Type u} {D : Type v}
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none) : LabelIso C D where
  forward := fun a => Classical.choose (portPrivate_SelfcoreReturnIsoShooterTransport_someImage iso fresh a)
  backward := fun b => Classical.choose (portPrivate_SelfcoreReturnIsoShooterTransport_someImage iso.symm (portPrivate_SelfcoreReturnIsoShooterTransport_backwardFresh iso fresh) b)
  left_inverse := by
    intro a
    apply Option.some.inj
    exact (Classical.choose_spec (portPrivate_SelfcoreReturnIsoShooterTransport_someImage iso.symm (portPrivate_SelfcoreReturnIsoShooterTransport_backwardFresh iso fresh)
      (Classical.choose (portPrivate_SelfcoreReturnIsoShooterTransport_someImage iso fresh a)))).symm.trans
      ((congrArg iso.backward (Classical.choose_spec (portPrivate_SelfcoreReturnIsoShooterTransport_someImage iso fresh a))).symm.trans (iso.left_inverse (some a)))
  right_inverse := by
    intro b
    apply Option.some.inj
    exact (Classical.choose_spec (portPrivate_SelfcoreReturnIsoShooterTransport_someImage iso fresh
      (Classical.choose (portPrivate_SelfcoreReturnIsoShooterTransport_someImage iso.symm (portPrivate_SelfcoreReturnIsoShooterTransport_backwardFresh iso fresh) b)))).symm.trans
      ((congrArg iso.forward (Classical.choose_spec (portPrivate_SelfcoreReturnIsoShooterTransport_someImage iso.symm (portPrivate_SelfcoreReturnIsoShooterTransport_backwardFresh iso fresh) b))).symm.trans (iso.right_inverse (some b)))

noncomputable def selfcoreReturnIsoShooterLabels {C : Type u} {D : Type v}
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none) :
    LabelIso {a : C // E (some a) none} {b : D // F (some b) none} := by
  apply markedSubtypeLabels (bodyLabels iso fresh) (fun a => E (some a) none) (fun b => F (some b) none)
  intro a
  have physical := iso.edge_iff (some a) none
  rw [Classical.choose_spec (portPrivate_SelfcoreReturnIsoShooterTransport_someImage iso fresh a),fresh] at physical
  exact physical.symm

theorem selfcore_return_iso_shooter_ALL_forward_physical_coordinates {C : Type u} {D : Type v}
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none) (a : {a : C // E (some a) none}) :
  iso.forward (some a.val)=some ((selfcoreReturnIsoShooterLabels iso fresh).forward a).val :=
  Classical.choose_spec (portPrivate_SelfcoreReturnIsoShooterTransport_someImage iso fresh a.val)

theorem selfcore_return_iso_shooter_ALL_backward_physical_coordinates {C : Type u} {D : Type v}
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none) (b : {b : D // F (some b) none}) :
  iso.backward (some b.val)=some ((selfcoreReturnIsoShooterLabels iso fresh).backward b).val :=
  Classical.choose_spec (portPrivate_SelfcoreReturnIsoShooterTransport_someImage iso.symm (portPrivate_SelfcoreReturnIsoShooterTransport_backwardFresh iso fresh) b.val)

end ReducibleFlow.Formal

