module
public import RootSeseCells

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem root_sese_cell_support_included {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root)
    (q : Component (deleteVertex E h))
    (x y : {v // componentOf (deleteVertex E h) v = q})
    (edge : (rootSeseInterface h vertices complete strong everywhere).support x.val y.val) :
    UndirectedSupport (suppressedReturn E (fun v => componentOf (deleteVertex E h) v = q)
      (rootSeseCell h vertices complete strong everywhere q).output
      (rootSeseCell h vertices complete strong everywhere q).input) x y := by
  let cell := rootSeseCell h vertices complete strong everywhere q
  let ports := rootSeseInterface h vertices complete strong everywhere
  have distinctValues : x.val ≠ y.val := edge.elim (fun old => old.1) (fun added => added.1)
  have different : x ≠ y := fun same => distinctValues (congrArg Subtype.val same)
  refine ⟨different, ?_⟩
  rcases edge with ⟨_, old | reversed⟩ | ⟨_, t, first, second⟩
  · exact Or.inl (Or.inl old)
  · exact Or.inr (Or.inl reversed)
  · have tq : t = q := (sese_boundary_fiber ports first).symm.trans x.property
    subst t
    change x.val = cell.input.val ∨ x.val = cell.output.val at first
    change y.val = cell.input.val ∨ y.val = cell.output.val at second
    rcases first with inputX | outputX <;> rcases second with inputY | outputY
    · exact False.elim (distinctValues (inputX.trans inputY.symm))
    · exact Or.inr (Or.inr ⟨Subtype.ext outputY, Subtype.ext inputX⟩)
    · exact Or.inl (Or.inr ⟨Subtype.ext outputX, Subtype.ext inputY⟩)
    · exact False.elim (distinctValues (outputX.trans outputY.symm))

theorem proper_subtype_vertices_shorter {S : V → Prop} (vertices : List V) (h : V)
    (member : h ∈ vertices) (outside : ¬ S h) :
    (subtypeVertices S vertices).length < vertices.length := by
  classical
  unfold subtypeVertices
  apply List.length_filterMap_lt_length_iff_exists.mpr
  exact ⟨h, member, by simp [outside]⟩

/-- Every finite strongly connected graph reducible at all roots has
K4-minor-free undirected support. The recursion uses actual SCC cells,
not a supplied series-parallel representation. Self-loops are harmless. -/
theorem everywhere_strong_no_k4_minor {E : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) :
    NoK4Minor (UndirectedSupport E) := by
  have inductiveClaim : ∀ n, ∀ (W : Type u) (nodes : List W) (F : W → W → Prop),
      nodes.length ≤ n → (∀ v, v ∈ nodes) → Strong F →
      (∀ root, T1T2Collapse F root) → NoK4Minor (UndirectedSupport F) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W nodes F bound covered strongly allRoots
      rintro ⟨model⟩
      obtain ⟨h, _⟩ := model.nonempty .zero
      let f := componentOf (deleteVertex F h)
      let ports := rootSeseInterface h nodes covered strongly allRoots
      have cellFree : ∀ q, NoK4Minor (inside ports.support (fun v => f v = q)) := by
        intro q
        by_cases root : q = f h
        · have singleton : ∀ v, f v = q → v = h := by
            intro v member
            exact deleted_root_component_singleton
              (sameSCC_symm (component_eq_iff.mp (member.trans root)))
          rintro ⟨localModel⟩
          obtain ⟨x, y, first, second, edge⟩ := localModel.adjacent .zero .one (by decide)
          have same := (singleton x edge.1).trans (singleton y edge.2.1).symm
          exact edge.2.2.elim (fun old => old.1 same) (fun added => added.1 same)
        · let cell := rootSeseCell h nodes covered strongly allRoots q
          let S : W → Prop := fun v => f v = q
          let smaller := subtypeVertices S nodes
          have short : smaller.length < nodes.length :=
            proper_subtype_vertices_shorter nodes h (covered h) (Ne.symm root)
          have innerStrong : Strong (suppressedReturn F S cell.output cell.input) :=
            suppressed_return_strong cell.output cell.input (fun x y sx sy =>
              (reach_induced_iff (⟨x, sx⟩ : {v // S v}) ⟨y, sy⟩).mp (cell.strong ⟨x, sx⟩ ⟨y, sy⟩))
          have innerFree := ih smaller.length (by omega) {v // S v} smaller
            (suppressedReturn F S cell.output cell.input) (Nat.le_refl _)
            (subtypeVertices_complete nodes (fun v _ => covered v)) innerStrong cell.everywhere
          apply no_k4_minor_inside
          exact no_k4_minor_mono
            (fun x y edge => root_sese_cell_support_included h nodes covered strongly allRoots q x y edge)
            innerFree
      have quotientCovered : ∀ q, q ∈ nodes.map f := by
        intro q
        obtain ⟨v, same⟩ := component_onto (deleteVertex F h) q
        exact List.mem_map.mpr ⟨v, covered v, same⟩
      have portFree : NoK4Minor (UndirectedSupport (splitPortRelation (quotientRelation F f))) := by
        apply flat_split_ports_no_k4_minor (h := f h) (nodes.map f) quotientCovered
          (root_skeleton_strong h strongly) (root_skeleton_flat F h)
          (fun q edge => edge.1 rfl) (everywhere_root_skeleton nodes covered strongly allRoots)
      exact (sese_substitution_no_k4_minor ports (nodes.map f) quotientCovered cellFree portFree) ⟨model⟩
  exact inductiveClaim vertices.length V vertices E (Nat.le_refl _) complete strong everywhere

/-- In particular every actual induced support block is K4-minor-free;
the stronger conclusion does not need maximality or biconnectedness. -/
theorem everywhere_induced_support_no_k4_minor {E : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) (S : V → Prop) :
    NoK4Minor (UndirectedSupport (inducedRelation E S)) := by
  apply no_k4_minor_embedding Subtype.val (fun _ _ same => Subtype.ext same)
    (free := everywhere_strong_no_k4_minor vertices complete strong everywhere)
  intro x y edge
  exact ⟨fun same => edge.1 (Subtype.ext same), edge.2⟩

end ReducibleFlow.Formal

