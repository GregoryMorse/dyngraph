module
public import SeseEdgeSlots

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- The flat slots and the canonical SESE cell slots combine into an
injective labeling for every everywhere-valid strong loopless digraph. -/
theorem everywhere_edge_slots {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (loopless : ∀ v, ¬ E v v)
    (everywhere : ∀ root, T1T2Collapse E root) : Nonempty (EdgeSlots E h) := by
  have inductiveClaim : ∀ n, ∀ (W : Type u) (nodes : List W) (F : W → W → Prop) (r : W),
      nodes.length ≤ n → (∀ v, v ∈ nodes) → Strong F → (∀ v, ¬ F v v) →
      (∀ root, T1T2Collapse F root) → Nonempty (EdgeSlots F r) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W nodes F r bound covered strongly noLoops allRoots
      classical
      let f := componentOf (deleteVertex F r)
      let ports := rootSeseInterface r nodes covered strongly allRoots
      have rootEntry : ports.entry (f r) = r :=
        deleted_root_component_singleton (sameSCC_symm (component_eq_iff.mp (ports.entryFiber (f r))))
      have inner : ∀ q, Nonempty (EdgeSlots (inducedRelation F (fun x => f x = q))
          ⟨ports.entry q, ports.entryFiber q⟩) := by
        intro q
        by_cases root : q = f r
        · have one : ∀ v, f v = q → v = r := fun v member =>
            deleted_root_component_singleton (sameSCC_symm (component_eq_iff.mp (member.trans root)))
          have empty : ∀ e : DirectedEdge (inducedRelation F (fun x => f x = q)), False := by
            intro e
            have source := one e.val.1.val e.val.1.property
            have target := one e.val.2.val e.val.2.property
            have original : F e.val.1.val e.val.2.val := e.property
            exact noLoops r (by simpa only [source, target] using original)
          exact ⟨⟨fun e => False.elim (empty e), fun e => False.elim (empty e),
            fun e _ _ => False.elim (empty e)⟩⟩
        · let S : W → Prop := fun x => f x = q
          let cell := rootSeseCell r nodes covered strongly allRoots q
          let smaller := subtypeVertices S nodes
          have short : smaller.length < nodes.length :=
            proper_subtype_vertices_shorter nodes r (covered r) (Ne.symm root)
          have valid := everywhere_induced_strong nodes covered allRoots cell.strong
          exact ih smaller.length (by omega) {v // S v} smaller (inducedRelation F S)
            cell.input (Nat.le_refl _) (subtypeVertices_complete nodes (fun v _ => covered v))
            cell.strong (fun v => noLoops v.val) valid
      have quotientCovered : ∀ q, q ∈ nodes.map f := by
        intro q
        obtain ⟨v, same⟩ := component_onto (deleteVertex F r) q
        exact List.mem_map.mpr ⟨v, covered v, same⟩
      obtain ⟨spine⟩ := flat_edge_slots (f r) (nodes.map f) quotientCovered
        (root_skeleton_strong r strongly) (root_skeleton_flat F r)
        (fun q edge => edge.1 rfl) (everywhere_root_skeleton nodes covered strongly allRoots)
      exact ⟨assembledEdgeSlots ports rootEntry spine (fun q => Classical.choice (inner q))⟩
  exact inductiveClaim vertices.length V vertices E h (Nat.le_refl _) complete strong loopless everywhere

/-- The numerical bound is on the listing of actual ordered endpoint
pairs satisfying E, not on an abstract reconstructed edge budget. -/
theorem everywhere_directed_edge_bound {E : V → V → Prop}
    (vertices : FiniteListing V) (strong : Strong E) (loopless : ∀ v, ¬ E v v)
    (everywhere : ∀ root, T1T2Collapse E root) :
    directedEdgeNumber vertices E ≤ 2 * (vertices.elements.length - 1) := by
  classical
  cases shape : vertices.elements with
  | nil =>
      have empty : ∀ v : V, False := fun v => by simpa [shape] using vertices.complete v
      have edgesEmpty : ∀ e : DirectedEdge E, False := fun e => empty e.val.1
      have count := cardinality_empty ⟨edgeListing vertices E⟩ edgesEmpty
      rw [cardinality_from_listing _ (edgeListing vertices E)] at count
      change (edgeListing vertices E).elements.length ≤ _
      rw [count]
      exact Nat.zero_le _
  | cons h tail =>
      obtain ⟨slots⟩ := everywhere_edge_slots h vertices.elements vertices.complete strong loopless everywhere
      simpa only [shape] using edge_slots_bound vertices slots

end ReducibleFlow.Formal

