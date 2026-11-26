module
public import SuppressedReturn
public import SeseSupport
public import ReturnAssembly

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

structure SeseCell (E : V → V → Prop) (S : V → Prop) where
  input : {v // S v}
  output : {v // S v}
  enters : ∀ x y, ¬ S x → S y → E x y → y = input.val
  exits : ∀ x y, S x → ¬ S y → E x y → x = output.val
  strong : Strong (inducedRelation E S)
  everywhere : ∀ root, T1T2Collapse (suppressedReturn E S output input) root

theorem root_skeleton_strong {E : V → V → Prop} (h : V) (strong : Strong E) :
    Strong (rootSkeleton E h) := by
  intro C D
  obtain ⟨a, first⟩ := component_onto (deleteVertex E h) C
  obtain ⟨b, second⟩ := component_onto (deleteVertex E h) D
  have path := quotient_reach_projection (f := componentOf (deleteVertex E h)) (strong a b)
  simpa only [rootSkeleton, first, second] using path

theorem root_skeleton_flat (E : V → V → Prop) (h : V) :
    Acyclic (deleteVertex (rootSkeleton E h) (componentOf (deleteVertex E h) h)) := by
  have included : ∀ C D,
      deleteVertex (rootSkeleton E h) (componentOf (deleteVertex E h) h) C D →
      Condensation (deleteVertex E h) C D := by
    intro C D edge
    obtain ⟨different, a, b, fa, fb, old⟩ := edge.2.2
    have notA : a ≠ h := fun same => edge.1 (fa.symm.trans (congrArg _ same))
    have notB : b ≠ h := fun same => edge.2.1 (fb.symm.trans (congrArg _ same))
    exact ⟨different, a, b, fa, fb, notA, notB, old⟩
  exact fun C D edge path => condensation_acyclic (deleteVertex E h) C D
    (included C D edge) (reach_mono included path)

theorem singleton_sese_cell {E : V → V → Prop} {S : V → Prop} (h : V)
    (member : S h) (unique : ∀ v, S v → v = h) : Nonempty (SeseCell E S) := by
  let point : {v // S v} := ⟨h, member⟩
  have one : ∀ v : {v // S v}, v = point := fun v => Subtype.ext (unique v.val v.property)
  refine ⟨{
    input := point
    output := point
    enters := fun _ y _ sy _ => unique y sy
    exits := fun x _ sx _ _ => unique x sx
    strong := ?_
    everywhere := ?_
  }⟩
  · intro a b
    rw [one a, one b]
    exact .refl
  · intro root
    have hu : HUreducible (suppressedReturn E S point point) root := by
      refine ⟨fun _ _ => False, fun _ _ edge => False.elim edge,
        fun _ _ edge _ => False.elim edge, ?_⟩
      intro a b _ _
      exact Or.inl ((one b).trans (one root).symm)
    apply (finite_collapse_iff_hu [point] (fun v => by simp [one v]) ?_).mpr hu
    intro v
    rw [one root, one v]
    exact .refl

theorem deleted_scc_sese_cell {E : V → V → Prop} {h t : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) (different : t ≠ h) :
    Nonempty (SeseCell E (DeletedSCC E h t)) := by
  obtain ⟨b, entry, allReturn⟩ := everywhere_return_certificates vertices complete strong everywhere t different
  obtain ⟨a, exit, unique⟩ := top_block_unique_exit vertices complete strong everywhere different
  let aa : {v // DeletedSCC E h t v} := ⟨a, exit.1⟩
  have inner : ∀ x y, DeletedSCC E h t x → DeletedSCC E h t y →
      Reach (inside E (DeletedSCC E h t)) x y := fun _ _ first second => deleted_scc_strong first second
  refine ⟨{
    input := b
    output := aa
    enters := entry
    exits := fun x y first second edge => unique x ⟨first, y, second, edge⟩
    strong := fun x y => (reach_induced_iff x y).mpr (inner x.val y.val x.property y.property)
    everywhere := suppressed_return_everywhere vertices complete aa b exit unique inner allReturn
  }⟩

theorem root_sese_cell_exists {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root)
    (q : Component (deleteVertex E h)) :
    Nonempty (SeseCell E (fun v => componentOf (deleteVertex E h) v = q)) := by
  classical
  by_cases root : q = componentOf (deleteVertex E h) h
  · subst q
    apply singleton_sese_cell (S := fun v => componentOf (deleteVertex E h) v =
      componentOf (deleteVertex E h) h) h rfl
    intro v member
    exact deleted_root_component_singleton (sameSCC_symm (component_eq_iff.mp member))
  · obtain ⟨t, same⟩ := component_onto (deleteVertex E h) q
    have different : t ≠ h := fun equal => root (same.symm.trans (congrArg _ equal))
    have region : DeletedSCC E h t = (fun v => componentOf (deleteVertex E h) v = q) := by
      funext v
      apply propext
      exact (deleted_class_iff_component different).trans
        (by constructor <;> intro equal <;> simpa only [same] using equal.symm)
    rw [← region]
    exact deleted_scc_sese_cell vertices complete strong everywhere different

noncomputable def rootSeseCell {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root)
    (q : Component (deleteVertex E h)) :
    SeseCell E (fun v => componentOf (deleteVertex E h) v = q) :=
  Classical.choice (root_sese_cell_exists vertices complete strong everywhere q)

noncomputable def rootSeseInterface {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) :
    SeseInterface E (componentOf (deleteVertex E h)) where
  entry := fun q => (rootSeseCell h vertices complete strong everywhere q).input.val
  exit := fun q => (rootSeseCell h vertices complete strong everywhere q).output.val
  entryFiber := fun q => (rootSeseCell h vertices complete strong everywhere q).input.property
  exitFiber := fun q => (rootSeseCell h vertices complete strong everywhere q).output.property
  enters := fun x y different edge =>
    (rootSeseCell h vertices complete strong everywhere _).enters x y different rfl edge
  exits := fun x y different edge =>
    (rootSeseCell h vertices complete strong everywhere _).exits x y rfl (Ne.symm different) edge

end ReducibleFlow.Formal

