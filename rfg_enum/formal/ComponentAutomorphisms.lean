module
public import PermutationOrbits

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def componentIsoForward {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) : Component E → Component F :=
  Quotient.lift (fun v => componentOf F (iso.forward v))
    (fun _ _ same => component_eq_iff.mpr ((iso_scc_iff iso).mp same))

theorem component_iso_forward_vertex {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (v : V) :
    componentIsoForward iso (componentOf E v) = componentOf F (iso.forward v) := rfl

def GraphIso.componentLabels {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) : LabelIso (Component E) (Component F) where
  forward := componentIsoForward iso
  backward := componentIsoForward iso.symm
  left_inverse := by
    intro C
    induction C using Quotient.inductionOn with
    | h v => exact congrArg (componentOf E) (iso.left_inverse v)
  right_inverse := by
    intro C
    induction C using Quotient.inductionOn with
    | h v => exact congrArg (componentOf F) (iso.right_inverse v)

theorem component_iso_condensation {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (C D : Component E) :
    Condensation E C D ↔ Condensation F (iso.componentLabels.forward C) (iso.componentLabels.forward D) := by
  constructor
  · intro edge
    obtain ⟨a, b, first, second, ab⟩ := edge.2
    refine ⟨fun same => edge.1 (label_iso_injective iso.componentLabels same),
      iso.forward a, iso.forward b, ?_, ?_, (iso.edge_iff a b).mp ab⟩
    · exact congrArg iso.componentLabels.forward first
    · exact congrArg iso.componentLabels.forward second
  · intro edge
    obtain ⟨a, b, first, second, ab⟩ := edge.2
    refine ⟨fun same => edge.1 (congrArg iso.componentLabels.forward same),
      iso.backward a, iso.backward b, ?_, ?_, (iso.symm.edge_iff a b).mp ab⟩
    · exact (congrArg iso.componentLabels.backward first).trans (iso.componentLabels.left_inverse C)
    · exact (congrArg iso.componentLabels.backward second).trans (iso.componentLabels.left_inverse D)

def GraphIso.condensation {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) : GraphIso (Condensation E) (Condensation F) where
  forward := iso.componentLabels.forward
  backward := iso.componentLabels.backward
  left_inverse := iso.componentLabels.left_inverse
  right_inverse := iso.componentLabels.right_inverse
  edge_iff := component_iso_condensation iso

theorem automorphism_root_component_fixed {E : V → V → Prop} {root : V}
    (iso : GraphIso E E) (fixed : iso.forward root = root) :
    iso.condensation.forward (componentOf E root) = componentOf E root :=
  congrArg (componentOf E) fixed

def GraphIso.power {E : V → V → Prop} (iso : GraphIso E E) : Nat → GraphIso E E
  | 0 => GraphIso.refl E
  | n + 1 => (iso.power n).trans iso

theorem automorphism_power_zero {E : V → V → Prop} (iso : GraphIso E E) (v : V) :
    (iso.power 0).forward v = v := rfl

theorem automorphism_power_succ {E : V → V → Prop} (iso : GraphIso E E) (n : Nat) (v : V) :
    (iso.power (n + 1)).forward v = iso.forward ((iso.power n).forward v) := rfl

theorem automorphism_power_root_fixed {E : V → V → Prop} {root : V}
    (iso : GraphIso E E) (fixed : iso.forward root = root) (n : Nat) :
    (iso.power n).forward root = root := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg iso.forward ih).trans fixed

def GraphIso.restrict {E : V → V → Prop} (iso : GraphIso E E) (S : V → Prop)
    (invariant : ∀ v, S v ↔ S (iso.forward v)) :
    GraphIso (inducedRelation E S) (inducedRelation E S) where
  forward := fun v => ⟨iso.forward v.val, (invariant v.val).mp v.property⟩
  backward := fun v => ⟨iso.backward v.val, (invariant (iso.backward v.val)).mpr (by
    simpa only [iso.right_inverse] using v.property)⟩
  left_inverse := fun v => Subtype.ext (iso.left_inverse v.val)
  right_inverse := fun v => Subtype.ext (iso.right_inverse v.val)
  edge_iff := fun a b => iso.edge_iff a.val b.val

end ReducibleFlow.Formal

