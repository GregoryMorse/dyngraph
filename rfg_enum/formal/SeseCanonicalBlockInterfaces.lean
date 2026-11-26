module
public import SeseSubstitutionValidity

@[expose] public section

/-! Recover the literal SESE block structures and the canonical pointed
label partition from every original everywhere-valid graph. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

theorem sese_interface_return_relation {E : V → V → Prop} {label : V → Q}
    (ports : SeseInterface E label) {h : V} (strong : Strong E) (q : Q) (different : q ≠ label h) :
    returnRelation E (fun x => label x = q) ⟨ports.entry q, ports.entryFiber q⟩ =
      attachReturn (inducedRelation E (fun x => label x = q))
        ⟨ports.exit q, ports.exitFiber q⟩ ⟨ports.entry q, ports.entryFiber q⟩ := by
  have unique : ∀ a, ExitSource E (fun x => label x = q) a → a = ports.exit q := by
    rintro a ⟨member, b, outside, edge⟩
    exact (ports.exits a b (fun equal => outside (equal.symm.trans member)) edge).trans
      (congrArg ports.exit member)
  obtain ⟨a, source⟩ := strong_region_has_exit (S := fun x => label x = q) (h := h)
    strong (ports.exitFiber q) (Ne.symm different)
  have exitSource : ExitSource E (fun x => label x = q) (ports.exit q) := unique a source ▸ source
  funext x y
  apply propext
  cases x with
  | none => cases y <;> exact Iff.rfl
  | some x =>
    cases y with
    | some y => exact Iff.rfl
    | none =>
      constructor
      · intro edge
        exact Subtype.ext (unique x.val ⟨x.property, edge⟩)
      · intro equal
        change ∃ w, label w ≠ q ∧ E x.val w
        rw [congrArg Subtype.val equal]
        exact exitSource.2

theorem everywhere_root_sese_block {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root)
    (q : Component (deleteVertex E h)) (different : q ≠ componentOf (deleteVertex E h) h) :
    Strong (inducedRelation E (fun x => componentOf (deleteVertex E h) x = q)) ∧
      ∀ root, T1T2Collapse (attachReturn (inducedRelation E (fun x => componentOf (deleteVertex E h) x = q))
        ⟨(rootSeseInterface h vertices complete strong everywhere).exit q,
          (rootSeseInterface h vertices complete strong everywhere).exitFiber q⟩
        ⟨(rootSeseInterface h vertices complete strong everywhere).entry q,
          (rootSeseInterface h vertices complete strong everywhere).entryFiber q⟩) root := by
  let label := componentOf (deleteVertex E h)
  let ports := rootSeseInterface h vertices complete strong everywhere
  have innerStrong : Strong (inducedRelation E (fun x => label x = q)) := by
    intro a b
    apply (reach_induced_iff a b).mpr
    have path := root_skeleton_fibers E h a.val b.val (a.property.trans b.property.symm)
    change Reach (inside E (fun w => label w = label a.val)) a.val b.val at path
    simpa only [a.property] using path
  refine ⟨innerStrong, ?_⟩
  obtain ⟨t, same⟩ := component_onto (deleteVertex E h) q
  have notRoot : t ≠ h := fun equal => different (same.symm.trans (congrArg label equal))
  have region : DeletedSCC E h t = (fun x => label x = q) := by
    funext x
    apply propext
    exact (deleted_class_iff_component notRoot).trans (by rw [same]; exact eq_comm)
  have certificates := everywhere_return_certificates vertices complete strong everywhere t notRoot
  rw [region] at certificates
  obtain ⟨b, entry, allReturn⟩ := certificates
  have outside : label h ≠ q := Ne.symm different
  obtain ⟨a, d, ha, hd, edge, _⟩ := first_entry (S := fun x => label x = q)
    (strong h (ports.entry q)) outside (ports.entryFiber q)
  have target := (ports.enters a d (fun equal => ha (equal.trans hd)) edge).trans (congrArg ports.entry hd)
  have headerSame : b = (⟨ports.entry q, ports.entryFiber q⟩ : {x // label x = q}) :=
    Subtype.ext ((entry a d ha hd edge).symm.trans target)
  rw [headerSame, sese_interface_return_relation ports strong q different] at allReturn
  exact allReturn

noncomputable def everywhereRootSesePartition {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) : PointedPartition V h := by
  let label := componentOf (deleteVertex E h)
  let ports := rootSeseInterface h vertices complete strong everywhere
  have rootFiber : ∀ x, label x = label h → x = h := by
    intro x equal
    exact deleted_root_component_singleton (sameSCC_symm (component_eq_iff.mp equal))
  refine {
    owner := fun x => ports.entry (label x)
    root := rootFiber _ (ports.entryFiber (label h))
    noRoot := ?_
    idempotent := fun x => congrArg ports.entry (ports.entryFiber (label x))
  }
  intro x different equal
  have same := (ports.entryFiber (label x)).symm.trans (congrArg label equal)
  exact different (rootFiber x same)

theorem everywhere_root_sese_partition_scc {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) (a b : V) :
    SameSCC (deleteVertex E h) a b ↔
      (everywhereRootSesePartition h vertices complete strong everywhere).owner a =
        (everywhereRootSesePartition h vertices complete strong everywhere).owner b := by
  let ports := rootSeseInterface h vertices complete strong everywhere
  change SameSCC (deleteVertex E h) a b ↔
    ports.entry (componentOf (deleteVertex E h) a) = ports.entry (componentOf (deleteVertex E h) b)
  constructor
  · exact fun same => congrArg ports.entry (component_eq_iff.mpr same)
  · intro equal
    apply component_eq_iff.mp
    exact (ports.entryFiber _).symm.trans ((congrArg (componentOf (deleteVertex E h)) equal).trans (ports.entryFiber _))

theorem everywhere_root_sese_partition_entry {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) {a b : V}
    (crossing : ¬ SameSCC (deleteVertex E h) a b) (edge : E a b) :
    b = (everywhereRootSesePartition h vertices complete strong everywhere).owner b :=
  (rootSeseInterface h vertices complete strong everywhere).enters a b
    (fun equal => crossing (component_eq_iff.mp equal)) edge

end ReducibleFlow.Formal

