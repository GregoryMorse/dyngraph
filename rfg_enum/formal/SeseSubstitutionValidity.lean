module
public import SeseSubstitutionReturns

@[expose] public section

/-! Every independent flat everywhere-valid skeleton and admissible SESE
block family reconstructs a literal everywhere-valid graph. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

theorem sese_substitution_root_valid {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h : V}
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (rootFiber : ∀ x, label x = label h → x = h)
    (fibers : StrongFibers internal label) (strong : Strong outer) (loopless : ∀ q, ¬ outer q q)
    (flat : Acyclic (deleteVertex outer (label h)))
    (blocks : ∀ q, q ≠ label h → ∀ root,
      T1T2Collapse (attachReturn (inducedRelation internal (fun x => label x = q))
        ⟨exit q, exitIn q⟩ ⟨entry q, entryIn q⟩) root) :
    T1T2Collapse (seseSubstitutionRelation internal label entry exit outer) h := by
  have globalStrong := sese_substitution_strong entryIn exitIn fibers strong loopless
  apply (finite_collapse_iff_hu vertices complete (globalStrong h)).mpr
  apply cycle_headers_hu
  intro a xs cycle
  by_cases rootIn : h ∈ xs
  · exact ⟨h, rootIn, fun w _ => dominates_root _ h w⟩
  · have start := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
    have notRoot : a ≠ h := fun equal => rootIn (equal ▸ start)
    have absent : h ∉ xs ++ [a] := by
      simpa only [List.mem_append, List.mem_singleton, not_or] using And.intro rootIn (Ne.symm notRoot)
    have deletedWalk := walk_avoiding_vertex cycle.walk absent
    let S := fun x => label x = label a
    have members : ∀ x, x ∈ xs → S x := by
      intro x member
      exact ((sese_substitution_deleted_scc_iff rootFiber fibers flat).mp
        (closed_walk_same_scc deletedWalk member)).symm
    have outside : label a ≠ label h := fun equal => notRoot (rootFiber a equal)
    let input : {x // S x} := ⟨entry (label a), entryIn (label a)⟩
    have pure : HUreducible (inducedRelation internal S) input :=
      hu_injective_pullback some (fun _ _ same => Option.some.inj same)
        (fun _ _ edge => edge) (collapse_hu (blocks (label a) outside (some input)))
    have inner : HUreducible (inside (seseSubstitutionRelation internal label entry exit outer) S) input.val := by
      apply hu_from_induced input
      rw [sese_substitution_induced (label a)]
      exact pure
    have cover : ∀ x, x ∈ xs ++ [a] → S x := by
      intro x member
      rcases (show x ∈ xs ∨ x = a by simpa only [List.mem_append, List.mem_singleton] using member) with member | equal
      · exact members x member
      · exact equal ▸ members a start
    have pureCycle : SimpleCycle (inside (seseSubstitutionRelation internal label entry exit outer) S) a xs :=
      ⟨walk_inside_of_vertices cycle.walk cover, cycle.nonempty, cycle.nodup⟩
    obtain ⟨d, member, dominates⟩ := hu_has_cycle_headers inner a xs pureCycle
    refine ⟨d, member, ?_⟩
    intro w hw
    exact local_dominates_ambient (sese_substitution_entry (label a)) (Ne.symm outside)
      (members w hw) (dominates w hw)

theorem sese_substitution_everywhere {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h : V}
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (rootFiber : ∀ x, label x = label h → x = h)
    (fibers : StrongFibers internal label) (strong : Strong outer) (loopless : ∀ q, ¬ outer q q)
    (flat : Acyclic (deleteVertex outer (label h))) (outerValid : ∀ root, T1T2Collapse outer root)
    (blocks : ∀ q, q ≠ label h → ∀ root,
      T1T2Collapse (attachReturn (inducedRelation internal (fun x => label x = q))
        ⟨exit q, exitIn q⟩ ⟨entry q, entryIn q⟩) root) :
    ∀ root, T1T2Collapse (seseSubstitutionRelation internal label entry exit outer) root := by
  let graph := seseSubstitutionRelation internal label entry exit outer
  have globalStrong := sese_substitution_strong entryIn exitIn fibers strong loopless
  have original := sese_substitution_root_valid vertices complete entryIn exitIn rootFiber fibers strong loopless flat blocks
  have returns := sese_substitution_return_certificates entryIn exitIn rootFiber fibers strong loopless flat blocks
  have skeleton : ∀ root, T1T2Collapse (rootSkeleton graph h) root := by
    let iso := seseSubstitutionSkeletonIso entryIn exitIn rootFiber fibers flat loopless
    have finite : ∀ C, C ∈ vertices.map (componentOf (deleteVertex graph h)) := by
      intro C
      obtain ⟨x, equal⟩ := component_onto (deleteVertex graph h) C
      exact List.mem_map.mpr ⟨x, complete x, equal⟩
    intro root
    have hu := iso_hu iso.symm (collapse_hu (outerValid (iso.forward root)))
    have restored : HUreducible (rootSkeleton graph h) root := by
      simpa only [GraphIso.symm, iso.left_inverse] using hu
    exact (finite_collapse_iff_hu _ finite (root_skeleton_strong h globalStrong root)).mpr restored
  exact (return_composition_iff vertices complete globalStrong original).mpr ⟨skeleton, returns⟩

end ReducibleFlow.Formal

