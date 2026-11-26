module
public import VertexDeletion

@[expose] public section

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

/-- The skeleton contracts exactly the SCC classes of the root-deleted
relation. Its root class is the retained singleton root. -/
def rootSkeleton (E : V → V → Prop) (h : V) :=
  quotientRelation E (componentOf (deleteVertex E h))

theorem component_onto (E : V → V → Prop) : ∀ q : Component E, ∃ a, componentOf E a = q := by
  intro q
  induction q using Quotient.inductionOn with
  | h a => exact ⟨a, rfl⟩

theorem root_skeleton_fibers (E : V → V → Prop) (h : V) :
    StrongFibers E (componentOf (deleteVertex E h)) := by
  intro a b same
  have confined := scc_class_strong (sameSCC_refl (deleteVertex E h) a)
    (component_eq_iff.mp same)
  apply reach_mono (h := confined)
  intro p q edge
  exact ⟨(component_eq_iff.mpr edge.1).symm,
    (component_eq_iff.mpr edge.2.1).symm, edge.2.2.2.2⟩

theorem everywhere_root_skeleton {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) :
    ∀ root, T1T2Collapse (rootSkeleton E h) root := by
  intro q
  obtain ⟨a, same⟩ := component_onto (deleteVertex E h) q
  simpa only [rootSkeleton, same] using quotient_reducible vertices complete (component_onto (deleteVertex E h))
    (root_skeleton_fibers E h) (strong a) (everywhere a)

/-- If a fiber has one entry, a path avoiding that entry never reaches
the fiber. Its projection therefore avoids the entire quotient vertex. -/
theorem fiber_deleted_projection {E : V → V → Prop} {f : V → Q} {q : Q} {b root w : V}
    (entry : ∀ a d, f a ≠ q → f d = q → E a d → d = b)
    (outside : f root ≠ q) (path : Reach (deleteVertex E b) root w) :
    f w ≠ q ∧ Reach (deleteVertex (quotientRelation E f) q) (f root) (f w) := by
  have helper : ∀ y, Reach (deleteVertex E b) root y →
      f y ≠ q ∧ Reach (deleteVertex (quotientRelation E f) q) (f root) (f y) := by
    intro y route
    induction route with
    | refl => exact ⟨outside, .refl⟩
    | @tail a d _ edge ih =>
      have targetOutside : f d ≠ q := by
        intro member
        exact edge.2.1 (entry a d ih.1 member edge.2.2)
      refine ⟨targetOutside, ?_⟩
      by_cases same : f a = f d
      · simpa only [same] using ih.2
      · exact .tail ih.2 ⟨ih.1, targetOutside, same, a, d, rfl, rfl, edge.2.2⟩
  exact helper w path

theorem fiber_header_dominates_lift {E : V → V → Prop} {f : V → Q}
    {q : Q} {b root w : V}
    (entry : ∀ a d, f a ≠ q → f d = q → E a d → d = b)
    (outside : f root ≠ q)
    (dom : Dominates (quotientRelation E f) (f root) q (f w)) : Dominates E root b w := by
  right
  right
  intro path
  have projected := fiber_deleted_projection entry outside path
  rcases dom with same | same | impossible
  · exact outside same.symm
  · exact projected.1 same.symm
  · exact impossible projected.2

/-- Cycles meeting the chosen root block inherit their header from the
return graph. This is the return part of peel sufficiency in isolation. -/
theorem return_meeting_cycle_header {E : V → V → Prop} {S : V → Prop}
    {b x : {q // S q}} {a : V} {xs : List V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (entry : ∀ p q, ¬ S p → S q → E p q → q = b.val)
    (strong : Strong E)
    (blockStrong : ∀ p q, S p → S q → Reach (inside E S) p q)
    (inner : HUreducible (returnRelation E S b) (some x))
    (cycle : SimpleCycle E a xs) (meets : ∃ w, w ∈ xs ∧ S w) :
    ∃ d, d ∈ xs ∧ ∀ w, w ∈ xs → Dominates E x.val d w := by
  classical
  obtain ⟨v, member, hv⟩ := meets
  let C : V → Prop := fun w => w ∈ xs
  let I := imageSet (returnVertex S) C
  have nonempty : ∃ q, I q := ⟨some (⟨v, hv⟩ : {w // S w}), v, member,
    return_vertex_some S ⟨v, hv⟩⟩
  have strongI := strong_image (returnVertex S)
    (fun _ _ edge => return_edge_projection entry edge) (cycle_vertices_strong cycle)
  obtain ⟨q, hq, dominates⟩ := hu_strong_set_header (returnVertices S vertices)
    (return_vertices_complete S vertices complete) inner nonempty strongI
  cases q with
  | none =>
    have dom := dominates (some (⟨v, hv⟩ : {w // S w}))
      ⟨v, member, return_vertex_some S ⟨v, hv⟩⟩
    have pure := return_pure_reach (b := b) (a := x) (w := ⟨v, hv⟩)
      (blockStrong x.val v x.property hv)
    rcases dom with eq | eq | impossible
    · cases eq
    · cases eq
    · exact False.elim (impossible pure)
  | some d =>
    obtain ⟨w, hw, image⟩ := hq
    have same : w = d.val := return_vertex_eq_some.mp image
    refine ⟨d.val, same ▸ hw, ?_⟩
    intro w hw
    have imageMember : I (returnVertex S w) := ⟨w, hw, rfl⟩
    by_cases inBlock : S w
    · have dom : Dominates (returnRelation E S b) (some x) (some d)
          (some (⟨w, inBlock⟩ : {q // S q})) := by
        simpa only [return_vertex_some S ⟨w, inBlock⟩] using
          dominates (returnVertex S w) imageMember
      exact (return_dominates_iff entry strong x d ⟨w, inBlock⟩).mpr dom
    · have dom : Dominates (returnRelation E S b) (some x) (some d) none := by
        simpa only [return_vertex_eq_none.mpr inBlock] using
          dominates (returnVertex S w) imageMember
      exact return_external_dominates_lift entry inBlock dom

end ReducibleFlow.Formal

