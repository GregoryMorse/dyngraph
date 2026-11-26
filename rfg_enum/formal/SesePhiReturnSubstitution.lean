module
public import SeseBlockPhiOuter

@[expose] public section

/-! Return attachments in independent SESE data are reconstructed by the
same substitution on option labels. The fresh return is a singleton fiber. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

def seseOptionInternal (internal : V → V → Prop) : Option V → Option V → Prop
  | some a, some b => internal a b
  | _, _ => False

theorem sese_option_internal_fibers {internal : V → V → Prop} {label : V → Q}
    (fibers : StrongFibers internal label) :
    StrongFibers (seseOptionInternal internal) (Option.map label) := by
  intro a b same
  cases a with
  | none =>
    cases b with
    | none => exact Reach.refl
    | some b => cases same
  | some a =>
    cases b with
    | none => cases same
    | some b =>
      exact reach_map some
        (fun x y edge => ⟨congrArg some edge.1, congrArg some edge.2.1, edge.2.2⟩)
        (fibers a b (Option.some.inj same))

theorem sese_option_return_substitution {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h : V}
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (rootFiber : ∀ x, label x = label h → x = h) (feed : Q) :
    seseSubstitutionRelation (seseOptionInternal internal) (Option.map label)
      (Option.map entry) (Option.map exit) (attachReturn outer feed (label h)) =
      attachReturn (seseSubstitutionRelation internal label entry exit outer) (exit feed) h := by
  funext a b
  apply propext
  cases a with
  | none =>
    cases b with
    | none =>
      exact ⟨fun edge => by rcases edge with old | crossed; exact old.2; exact crossed.1 rfl, False.elim⟩
    | some b =>
      constructor
      · rintro (old | crossed)
        · cases old.1
        · exact rootFiber b crossed.2.2.2
      · intro same
        subst b
        exact Or.inr ⟨(by intro equal; cases equal), rfl,
          congrArg some (rootFiber (entry (label h)) (entryIn _)).symm, rfl⟩
  | some a =>
    cases b with
    | none =>
      constructor
      · rintro (old | crossed)
        · cases old.1
        · exact (Option.some.inj crossed.2.1).trans (congrArg exit crossed.2.2.2)
      · intro same
        have labels : label a = feed := (congrArg label same).trans (exitIn feed)
        exact Or.inr ⟨(by intro equal; cases equal),
          congrArg some (same.trans (congrArg exit labels).symm), rfl, labels⟩
    | some b =>
      constructor
      · rintro (old | crossed)
        · exact Or.inl ⟨Option.some.inj old.1, old.2⟩
        · exact Or.inr ⟨(fun same => crossed.1 (congrArg some same)),
            Option.some.inj crossed.2.1, Option.some.inj crossed.2.2.1, crossed.2.2.2⟩
      · rintro (old | crossed)
        · exact Or.inl ⟨congrArg some old.1, old.2⟩
        · exact Or.inr ⟨(fun same => crossed.1 (Option.some.inj same)),
            congrArg some crossed.2.1, congrArg some crossed.2.2.1, crossed.2.2.2⟩

def seseOptionFiberLabels (label : V → Q) (q : Q) :
    LabelIso {x : V // label x = q} {x : Option V // Option.map label x = some q} where
  forward := fun x => ⟨some x.val, congrArg some x.property⟩
  backward := fun x => match x with
    | ⟨some x, property⟩ => ⟨x, Option.some.inj property⟩
    | ⟨none, impossible⟩ => False.elim (by cases impossible)
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := by
    intro x
    cases x with
    | mk x property => cases x with
      | none => cases property
      | some x => exact Subtype.ext rfl

theorem sese_option_fiber_transport (internal : V → V → Prop) (label : V → Q) (q : Q) :
    transportedRelation (seseOptionFiberLabels label q) (inducedRelation internal (fun x => label x = q)) =
      inducedRelation (seseOptionInternal internal) (fun x => Option.map label x = some q) := by
  funext a b
  cases a with
  | mk a pa => cases a with
    | none => cases pa
    | some a => cases b with
      | mk b pb => cases b with
        | none => cases pb
        | some b => rfl

theorem sese_option_block_return_valid {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (fibers : StrongFibers internal label) (q : Q)
    (valid : ∀ root, T1T2Collapse (attachReturn (inducedRelation internal (fun x => label x = q))
      ⟨exit q, exitIn q⟩ ⟨entry q, entryIn q⟩) root) :
    ∀ root, T1T2Collapse (attachReturn
      (inducedRelation (seseOptionInternal internal) (fun x => Option.map label x = some q))
      ⟨some (exit q), congrArg some (exitIn q)⟩ ⟨some (entry q), congrArg some (entryIn q)⟩) root := by
  let labels := seseOptionFiberLabels label q
  let iso := seseAttachReturnIso labels (inducedRelation internal (fun x => label x = q))
    ⟨exit q, exitIn q⟩ ⟨entry q, entryIn q⟩
  have oldStrong : Strong (inducedRelation internal (fun x => label x = q)) := by
    intro a b
    exact (reach_induced_iff a b).mpr (reach_mono
      (fun _ _ edge => ⟨edge.1.trans a.property, edge.2.1.trans a.property, edge.2.2⟩)
      (fibers a.val b.val (a.property.trans b.property.symm)))
  have newStrong := graph_iso_strong iso (attach_return_strong oldStrong)
  intro root
  have hu := iso_hu iso (collapse_hu (valid (iso.backward root)))
  rw [iso.right_inverse] at hu
  have targetComplete := subtypeVertices_complete (attachReturnVertices vertices)
    (fun x _ => attach_return_vertices_complete vertices complete x)
    (S := fun x => Option.map label x = some q)
  have checked := (finite_collapse_iff_hu
    (attachReturnVertices (subtypeVertices (fun x => Option.map label x = some q) (attachReturnVertices vertices)))
    (attach_return_vertices_complete _ targetComplete) (newStrong root)).mpr hu
  change T1T2Collapse (attachReturn
    (transportedRelation labels (inducedRelation internal (fun x => label x = q)))
    ⟨some (exit q), congrArg some (exitIn q)⟩ ⟨some (entry q), congrArg some (entryIn q)⟩) root at checked
  rw [sese_option_fiber_transport] at checked
  exact checked

end ReducibleFlow.Formal

