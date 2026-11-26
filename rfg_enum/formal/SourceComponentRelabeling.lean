module
public import ElectionStructure

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w} {E : V → V → Prop} {F : W → W → Prop}

def graphComponentIso (iso : GraphIso E F) : LabelIso (Component E) (Component F) where
  forward := Quotient.lift (fun v => componentOf F (iso.forward v))
    (fun _ _ same => component_eq_iff.mpr ((iso_scc_iff iso).mp same))
  backward := Quotient.lift (fun v => componentOf E (iso.backward v))
    (fun _ _ same => component_eq_iff.mpr ((iso_scc_iff iso.symm).mp same))
  left_inverse := by
    intro C
    induction C using Quotient.inductionOn with
    | h v => exact congrArg (componentOf E) (iso.left_inverse v)
  right_inverse := by
    intro C
    induction C using Quotient.inductionOn with
    | h v => exact congrArg (componentOf F) (iso.right_inverse v)

theorem graph_component_forward (iso : GraphIso E F) (v : V) :
    (graphComponentIso iso).forward (componentOf E v) = componentOf F (iso.forward v) := rfl

theorem graph_component_backward (iso : GraphIso E F) (v : W) :
    (graphComponentIso iso).backward (componentOf F v) = componentOf E (iso.backward v) := rfl

def condensationGraphIso (iso : GraphIso E F) : GraphIso (Condensation E) (Condensation F) where
  forward := (graphComponentIso iso).forward
  backward := (graphComponentIso iso).backward
  left_inverse := (graphComponentIso iso).left_inverse
  right_inverse := (graphComponentIso iso).right_inverse
  edge_iff := by
    intro C D
    constructor
    · rintro ⟨different, a, b, aMember, bMember, edge⟩
      refine ⟨fun same => different (label_iso_injective (graphComponentIso iso) same),
        iso.forward a, iso.forward b, ?_, ?_, (iso.edge_iff a b).mp edge⟩
      · exact (congrArg (graphComponentIso iso).forward aMember)
      · exact (congrArg (graphComponentIso iso).forward bMember)
    · rintro ⟨different, a, b, aMember, bMember, edge⟩
      refine ⟨fun same => different (congrArg (graphComponentIso iso).forward same),
        iso.backward a, iso.backward b, ?_, ?_, (iso.symm.edge_iff a b).mp edge⟩
      · exact (congrArg (graphComponentIso iso).backward aMember).trans ((graphComponentIso iso).left_inverse C)
      · exact (congrArg (graphComponentIso iso).backward bMember).trans ((graphComponentIso iso).left_inverse D)

theorem iso_source_iff (iso : GraphIso E F) (v : V) : Source E v ↔ Source F (iso.forward v) := by
  constructor
  · intro source a edge
    have old := (iso.symm.edge_iff a (iso.forward v)).mp edge
    change E (iso.backward a) (iso.backward (iso.forward v)) at old
    rw [iso.left_inverse] at old
    exact source _ old
  · intro source a edge
    exact source _ ((iso.edge_iff a v).mp edge)

def sourceComponentIso (iso : GraphIso E F) : LabelIso (SourceComponent E) (SourceComponent F) where
  forward C := ⟨(graphComponentIso iso).forward C.val, (iso_source_iff (condensationGraphIso iso) C.val).mp C.property⟩
  backward C := ⟨(graphComponentIso iso).backward C.val, by
    have old := (iso_source_iff (condensationGraphIso iso) ((graphComponentIso iso).backward C.val)).mpr
    apply old
    change Source (Condensation F) ((graphComponentIso iso).forward ((graphComponentIso iso).backward C.val))
    rw [(graphComponentIso iso).right_inverse]
    exact C.property⟩
  left_inverse C := Subtype.ext ((graphComponentIso iso).left_inverse C.val)
  right_inverse C := Subtype.ext ((graphComponentIso iso).right_inverse C.val)

end ReducibleFlow.Formal

