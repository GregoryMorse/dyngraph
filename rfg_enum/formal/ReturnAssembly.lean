module
public import ReturnAssemblySupport

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Every genuine deleted-root block is augmented at its unique ambient
entry. The existential packages that canonical header and its full proof. -/
def RootReturnCertificates (E : V → V → Prop) (h : V) : Prop :=
  ∀ t, t ≠ h → ∃ b : {q // DeletedSCC E h t q},
    (∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b.val) ∧
      ∀ root, T1T2Collapse (returnRelation E (DeletedSCC E h t) b) root

theorem everywhere_return_certificates {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) :
    RootReturnCertificates E h := by
  intro t different
  obtain ⟨k, hk, _, entry, _⟩ := reducible_scc_header vertices complete (strong h)
    (everywhere h) different
  let b : {q // DeletedSCC E h t q} := ⟨k, hk⟩
  refine ⟨b, entry, everywhere_return vertices complete entry strong
    (fun _ _ ha hb => deleted_scc_strong ha hb) (fun member => member.1 rfl) ?_ everywhere⟩
  intro u v hu hv edge xs path
  exact (top_block_escape entry hk hu hv edge path).2

/-- Reconstruct all roots from the canonical skeleton and return blocks.
Cycles meeting the root block use its return certificate; cycles avoiding
the old root stay in one SCC; cycles through it use a skeleton header. -/
theorem return_assembly_hu {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (original : T1T2Collapse E h)
    (skeleton : ∀ root, T1T2Collapse (rootSkeleton E h) root)
    (returns : RootReturnCertificates E h) : ∀ root, HUreducible E root := by
  classical
  intro x
  by_cases sameRoot : x = h
  · subst x
    exact collapse_hu original
  obtain ⟨b, entry, allReturn⟩ := returns x sameRoot
  let S := DeletedSCC E h x
  let xx : {q // S q} := ⟨x, sameRoot, sameSCC_refl _ x⟩
  apply cycle_headers_hu
  intro a xs cycle
  have aMem := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
  by_cases meets : ∃ w, w ∈ xs ∧ S w
  · exact return_meeting_cycle_header vertices complete entry strong
      (fun _ _ ha hb => deleted_scc_strong ha hb)
      (collapse_hu (allReturn (some xx))) cycle meets
  · have outsideS : ∀ w, w ∈ xs → ¬ S w :=
      fun w member inside => meets ⟨w, member, inside⟩
    by_cases oldRootIn : h ∈ xs
    · let f := componentOf (deleteVertex E h)
      let C : V → Prop := fun w => w ∈ xs
      have projection : ∀ p q, E p q → f p = f q ∨ rootSkeleton E h (f p) (f q) := by
        intro p q edge
        by_cases same : f p = f q
        · exact Or.inl same
        · exact Or.inr ⟨same, p, q, rfl, rfl, edge⟩
      have imageStrong := strong_image f projection (cycle_vertices_strong cycle)
      have quotientComplete : ∀ q, q ∈ vertices.map f := by
        intro q
        obtain ⟨v, image⟩ := component_onto (deleteVertex E h) q
        exact List.mem_map.mpr ⟨v, complete v, image⟩
      obtain ⟨q, hq, dominates⟩ := hu_strong_set_header (vertices.map f) quotientComplete
        (collapse_hu (skeleton (f x))) ⟨f a, a, aMem, rfl⟩ imageStrong
      obtain ⟨v, vMem, image⟩ := hq
      have rootOutside : f x ≠ f v := by
        intro same
        exact outsideS v vMem ((deleted_class_iff_component sameRoot).mpr same)
      have dom : ∀ w, w ∈ xs →
          Dominates (rootSkeleton E h) (f x) (f v) (f w) := by
        intro w member
        simpa only [← image] using dominates (f w) ⟨w, member, rfl⟩
      by_cases oldRoot : v = h
      · subst v
        have entryFiber : ∀ p d, f p ≠ f h → f d = f h → E p d → d = h := by
          intro p d _ member _
          exact deleted_root_component_singleton (sameSCC_symm (component_eq_iff.mp member))
        exact ⟨h, oldRootIn, fun w member =>
          fiber_header_dominates_lift entryFiber rootOutside (dom w member)⟩
      · obtain ⟨k, hk, _, target, _⟩ := reducible_scc_header vertices complete (strong h)
          original oldRoot
        have vIn : DeletedSCC E h v v := ⟨oldRoot, sameSCC_refl _ v⟩
        have hOut : ¬ DeletedSCC E h v h := fun member => member.1 rfl
        obtain ⟨p, d, hp, hd, edge, _⟩ := first_entry
          (cycle_vertices_strong cycle h v oldRootIn vMem) hOut vIn
        have targetEq := target p d hp hd edge.2.2
        have kMem : k ∈ xs := targetEq ▸ edge.2.1
        have entryFiber : ∀ p d, f p ≠ f v → f d = f v → E p d → d = k := by
          intro p d hp hd edge
          have pOut : ¬ DeletedSCC E h v p := by
            intro member
            exact hp ((deleted_class_iff_component oldRoot).mp member).symm
          have dIn := (deleted_class_iff_component oldRoot).mpr hd.symm
          exact target p d pOut dIn edge
        exact ⟨k, kMem, fun w member =>
          fiber_header_dominates_lift entryFiber rootOutside (dom w member)⟩
    · have aNe : a ≠ h := by
        intro same
        exact oldRootIn (same ▸ aMem)
      have absent : h ∉ xs ++ [a] := by
        simpa only [List.mem_append, List.mem_singleton, not_or] using
          And.intro oldRootIn (Ne.symm aNe)
      have deletedWalk := walk_avoiding_vertex cycle.walk absent
      let T := DeletedSCC E h a
      have cycleIn : ∀ w, w ∈ xs → T w := by
        intro w member
        have different : w ≠ h := by
          intro same
          exact oldRootIn (same ▸ member)
        exact ⟨different, closed_walk_same_scc deletedWalk member⟩
      have rootOutside : ¬ T x := by
        intro member
        have same := (component_eq_iff.mpr member.2).symm
        exact outsideS a aMem ((deleted_class_iff_component sameRoot).mpr same)
      obtain ⟨k, _, _, target, _⟩ := reducible_scc_header vertices complete (strong h)
        original aNe
      have inner := hu_region_restriction (collapse_hu original) target
        (fun member => member.1 rfl) (strong h k)
      have cover : ∀ w, w ∈ xs ++ [a] → T w := by
        intro w member
        rcases (show w ∈ xs ∨ w = a by simpa using member) with member | same
        · exact cycleIn w member
        · exact same ▸ cycleIn a aMem
      have pureCycle : SimpleCycle (inside E T) a xs :=
        ⟨walk_inside_of_vertices cycle.walk cover, cycle.nonempty, cycle.nodup⟩
      obtain ⟨d, member, dominates⟩ := hu_has_cycle_headers inner a xs pureCycle
      exact ⟨d, member, fun w hw =>
        local_dominates_ambient target rootOutside (cycleIn w hw) (dominates w hw)⟩

/-- Full RET, for literal finite T1/T2 reducibility and the actual
canonical SCC contraction and fresh return-vertex constructions. -/
theorem return_composition_iff {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (original : T1T2Collapse E h) :
    (∀ root, T1T2Collapse E root) ↔
      (∀ root, T1T2Collapse (rootSkeleton E h) root) ∧ RootReturnCertificates E h := by
  constructor
  · intro everywhere
    exact ⟨everywhere_root_skeleton vertices complete strong everywhere,
      everywhere_return_certificates vertices complete strong everywhere⟩
  · intro certificates root
    exact (finite_collapse_iff_hu vertices complete (strong root)).mpr
      (return_assembly_hu vertices complete strong original certificates.1 certificates.2 root)

end ReducibleFlow.Formal

