module
public import BlockDeletedSCCRecovery
public import LabelIso
public import GraphIso

@[expose] public section

/-! Actual inverse maps for every deleted-graph component and its full
condensation.  The contracted vertex is represented by a physical vertex
of the strong block.  No component or intercomponent arc is discarded. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def blockDeletedRepresentative {S : V → Prop} (entry : {v // S v}) :
    Option {v // ¬ S v} → V
  | none => entry.val
  | some v => v.val

theorem block_deleted_representative_image {S : V → Prop} (entry : {v // S v})
    (q : Option {v // ¬ S v}) :
    blockVertex S (blockDeletedRepresentative entry q) = q := by
  cases q with
  | none => exact block_vertex_none.mpr entry.property
  | some v => exact block_vertex_some S v

noncomputable def blockDeletedComponentForward {E : V → V → Prop} {S : V → Prop}
    {h : V} (strong : ∀ x y, S x → S y → Reach (inside E S) x y)
    (outside : ¬ S h) : Component (deleteVertex E h) →
      Component (deleteVertex (blockRelation E S) (blockVertex S h)) :=
  Quotient.lift (fun v => componentOf
    (deleteVertex (blockRelation E S) (blockVertex S h)) (blockVertex S v))
    (fun _ _ same => component_eq_iff.mpr
      ((block_deleted_same_scc_iff strong outside).mp same))

noncomputable def blockDeletedComponentBackward {E : V → V → Prop} {S : V → Prop}
    {h : V} (strong : ∀ x y, S x → S y → Reach (inside E S) x y)
    (outside : ¬ S h) (entry : {v // S v}) :
    Component (deleteVertex (blockRelation E S) (blockVertex S h)) →
      Component (deleteVertex E h) :=
  Quotient.lift (fun q => componentOf (deleteVertex E h)
    (blockDeletedRepresentative entry q)) (by
      intro q r same
      change SameSCC (deleteVertex (blockRelation E S) (blockVertex S h)) q r at same
      apply component_eq_iff.mpr
      apply (block_deleted_same_scc_iff strong outside).mpr
      simpa only [block_deleted_representative_image] using same)

noncomputable def blockDeletedComponentIso {E : V → V → Prop} {S : V → Prop}
    {h : V} (strong : ∀ x y, S x → S y → Reach (inside E S) x y)
    (outside : ¬ S h) (entry : {v // S v}) :
    LabelIso (Component (deleteVertex E h))
      (Component (deleteVertex (blockRelation E S) (blockVertex S h))) where
  forward := blockDeletedComponentForward strong outside
  backward := blockDeletedComponentBackward strong outside entry
  left_inverse := by
    intro C
    induction C using Quotient.inductionOn with
    | h v =>
      apply component_eq_iff.mpr
      apply (block_deleted_same_scc_iff strong outside).mpr
      rw [block_deleted_representative_image]
      exact sameSCC_refl _ _
  right_inverse := by
    intro C
    induction C using Quotient.inductionOn with
    | h q =>
      change componentOf _ (blockVertex S (blockDeletedRepresentative entry q)) = _
      rw [block_deleted_representative_image]
      rfl

theorem block_deleted_component_forward {E : V → V → Prop} {S : V → Prop} {h : V}
    (strong : ∀ x y, S x → S y → Reach (inside E S) x y)
    (outside : ¬ S h) (entry : {v // S v}) (v : V) :
    (blockDeletedComponentIso strong outside entry).forward
      (componentOf (deleteVertex E h) v) =
      componentOf (deleteVertex (blockRelation E S) (blockVertex S h))
        (blockVertex S v) := rfl

/-- The bijection preserves literal condensation arcs in BOTH directions,
not only their transitive reachability closure. -/
theorem block_deleted_condensation_iff {E : V → V → Prop} {S : V → Prop} {h : V}
    (strong : ∀ x y, S x → S y → Reach (inside E S) x y)
    (outside : ¬ S h) (entry : {v // S v})
    (C D : Component (deleteVertex E h)) :
    Condensation (deleteVertex E h) C D ↔
      Condensation (deleteVertex (blockRelation E S) (blockVertex S h))
        ((blockDeletedComponentIso strong outside entry).forward C)
        ((blockDeletedComponentIso strong outside entry).forward D) := by
  let iso := blockDeletedComponentIso strong outside entry
  constructor
  · rintro ⟨different, a, b, aMember, bMember, edge⟩
    have distinct : iso.forward C ≠ iso.forward D :=
      fun same => different (label_iso_injective iso same)
    have am : componentOf _ (blockVertex S a) = iso.forward C :=
      congrArg iso.forward aMember
    have bm : componentOf _ (blockVertex S b) = iso.forward D :=
      congrArg iso.forward bMember
    have imagesDifferent : blockVertex S a ≠ blockVertex S b := by
      intro same
      exact distinct (am.symm.trans ((congrArg (componentOf _) same).trans bm))
    refine ⟨distinct, blockVertex S a, blockVertex S b, am, bm, ?_, ?_,
      imagesDifferent, a, b, rfl, rfl, edge.2.2⟩
    · intro same
      exact edge.1 (block_vertex_eq_some.mp
        (same.trans (block_vertex_some S ⟨h, outside⟩)))
    · intro same
      exact edge.2.1 (block_vertex_eq_some.mp
        (same.trans (block_vertex_some S ⟨h, outside⟩)))
  · rintro ⟨different, q, r, qMember, rMember, qOutside, rOutside,
      _, a, b, aq, br, edge⟩
    have am : componentOf (deleteVertex E h) a = C := by
      apply label_iso_injective iso
      exact (congrArg (componentOf _) aq).trans qMember
    have bm : componentOf (deleteVertex E h) b = D := by
      apply label_iso_injective iso
      exact (congrArg (componentOf _) br).trans rMember
    refine ⟨fun same => different (congrArg iso.forward same), a, b, am, bm, ?_, ?_, edge⟩
    · intro same
      exact qOutside (aq.symm.trans (congrArg (blockVertex S) same))
    · intro same
      exact rOutside (br.symm.trans (congrArg (blockVertex S) same))

noncomputable def blockDeletedCondensationIso {E : V → V → Prop} {S : V → Prop}
    {h : V} (strong : ∀ x y, S x → S y → Reach (inside E S) x y)
    (outside : ¬ S h) (entry : {v // S v}) :
    GraphIso (Condensation (deleteVertex E h))
      (Condensation (deleteVertex (blockRelation E S) (blockVertex S h))) where
  forward := (blockDeletedComponentIso strong outside entry).forward
  backward := (blockDeletedComponentIso strong outside entry).backward
  left_inverse := (blockDeletedComponentIso strong outside entry).left_inverse
  right_inverse := (blockDeletedComponentIso strong outside entry).right_inverse
  edge_iff := block_deleted_condensation_iff strong outside entry

end ReducibleFlow.Formal

