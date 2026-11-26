module
public import FlatMarkedShellPoolRecurrence

@[expose] public section

/-! Exact recursive pool size for the ACTUAL canonical physical peel. -/
namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {W : Type w}

noncomputable def flatMarkedPermittedPoolSize (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) : Nat :=
  (subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex E h) x p)).elements.length

def GraphIso.permittedPoolLabels {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (h x : V) :
    LabelIso {v // v = h ∨ ¬ Reach (deleteVertex E h) x v}
      {w // w = iso.forward h ∨ ¬ Reach (deleteVertex F (iso.forward h)) (iso.forward x) w} := by
  have member : ∀ v, (v = h ∨ ¬ Reach (deleteVertex E h) x v) ↔
      (iso.forward v = iso.forward h ∨
        ¬ Reach (deleteVertex F (iso.forward h)) (iso.forward x) (iso.forward v)) := by
    intro v
    exact or_congr ⟨congrArg iso.forward, iso_injective iso⟩ (not_congr (iso_reach_iff (iso.deleted h)))
  refine { forward := fun v => ⟨iso.forward v.val, (member v.val).mp v.property⟩
           backward := fun w => ⟨iso.backward w.val, (member (iso.backward w.val)).mpr ?_⟩
           left_inverse := fun v => Subtype.ext (iso.left_inverse v.val)
           right_inverse := fun w => Subtype.ext (iso.right_inverse w.val) }
  simpa only [iso.right_inverse] using w.property

theorem flat_marked_actual_pool_size_step (vertices : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E)
    (focus : ConeFocus E h x e) (valid : T1T2Collapse E e) :
    flatMarkedPermittedPoolSize vertices E h x =
    (subtypeListing vertices (FlatMarkedLimboRegion E h x)).elements.length +
      flatMarkedPermittedPoolSize (subtypeListing vertices (DeletedSCC E x h))
        (flatMarkedFocusCore flat loopless focus.1).val
        ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩ ⟨e, cone_focus_root_scc strong flat focus⟩ := by
  let cones := subtypeListing vertices (DominatorCone E h x)
  let limbos := subtypeListing vertices (FlatMarkedLimboRegion E h x)
  let cores := subtypeListing vertices (DeletedSCC E x h)
  let shell := flatMarkedActualShellData vertices strong flat loopless focus valid
  let iso := flatMarkedActualShellGraphIso vertices strong flat loopless focus valid
  let labels := iso.permittedPoolLabels (.inr (.inr ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩))
    (.inl ⟨x, dominator_cone_self E h x⟩)
  have transport := bijection_listing_length
    (subtypeListing (sumListing cones (sumListing limbos cores)) (fun p =>
      p = .inr (.inr ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩) ∨
      ¬ Reach (deleteVertex (flatMarkedShellRelation shell) (.inr (.inr ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩)))
        (.inl ⟨x, dominator_cone_self E h x⟩) p))
    (subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex E h) x p))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact transport.symm.trans (flat_marked_shell_permitted_pool_size_step cones limbos cores shell)

theorem flat_marked_actual_pool_peel (vertices : FiniteListing V) {h x : V}
    (graph : FlatStrongGraph V h) (different : x ≠ h) (valid : T1T2Collapse graph.val x) :
    ∃ e, ∃ focus : ConeFocus graph.val h x e,
      T1T2Collapse (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 different).val
        ⟨e, cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ ∧
      (subtypeListing vertices (DeletedSCC graph.val x h)).elements.length < vertices.elements.length ∧
      flatMarkedPermittedPoolSize vertices graph.val h x =
        (subtypeListing vertices (FlatMarkedLimboRegion graph.val h x)).elements.length +
        flatMarkedPermittedPoolSize (subtypeListing vertices (DeletedSCC graph.val x h))
          (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 different).val
          ⟨h, Ne.symm different, sameSCC_refl _ h⟩
          ⟨e, cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ := by
  obtain ⟨e, focus, nextValid⟩ := valid_header_has_valid_focus vertices.elements vertices.complete
    graph.property.1 graph.property.2.1 different valid
  exact ⟨e, focus,
    flat_marked_focus_core_next_valid vertices graph.property.1 graph.property.2.1 graph.property.2.2 focus nextValid,
    flat_marked_focus_core_population_strict vertices graph.val h x,
    flat_marked_actual_pool_size_step vertices graph.property.1 graph.property.2.1 graph.property.2.2 focus nextValid⟩

theorem flat_marked_actual_terminal_pool_size (vertices : FiniteListing V) {h : V}
    (graph : FlatStrongGraph V h) :
    flatMarkedPermittedPoolSize vertices graph.val h h = vertices.elements.length :=
  flat_marked_terminal_core_pool_size vertices graph

/-- A complete ACTUAL physical focus peel, with literal residual SCC
carriers. This is a proof witness, not an assumed counting grammar. -/
inductive FlatMarkedActualPoolPeel : (V : Type u) → FiniteListing V →
    (h : V) → FlatStrongGraph V h → V → Nat → List Nat → Prop where
  | terminal {V : Type u} (vertices : FiniteListing V) (h : V) (graph : FlatStrongGraph V h) :
      FlatMarkedActualPoolPeel V vertices h graph h vertices.elements.length []
  | step {V : Type u} (vertices : FiniteListing V) {h x e : V} (graph : FlatStrongGraph V h)
      (focus : ConeFocus graph.val h x e) (valid : T1T2Collapse graph.val e)
      {finalSize : Nat} {gammas : List Nat}
      (rest : FlatMarkedActualPoolPeel {v // DeletedSCC graph.val x h v}
        (subtypeListing vertices (DeletedSCC graph.val x h))
        ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩
        (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1)
        ⟨e, cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ finalSize gammas) :
      FlatMarkedActualPoolPeel V vertices h graph x finalSize
        ((subtypeListing vertices (FlatMarkedLimboRegion graph.val h x)).elements.length :: gammas)

theorem flat_marked_actual_complete_pool_peel (vertices : FiniteListing V) {h x : V}
    (graph : FlatStrongGraph V h) (valid : T1T2Collapse graph.val x) :
    ∃ finalSize gammas, FlatMarkedActualPoolPeel V vertices h graph x finalSize gammas := by
  have complete : ∀ n, ∀ (U : Type u) (listing : FiniteListing U) (root : U)
      (graph : FlatStrongGraph U root) (mark : U), listing.elements.length = n →
      T1T2Collapse graph.val mark →
      ∃ finalSize gammas, FlatMarkedActualPoolPeel U listing root graph mark finalSize gammas := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro U listing root graph mark size valid
      classical
      by_cases terminal : mark = root
      · subst mark
        exact ⟨listing.elements.length, [], .terminal listing root graph⟩
      · obtain ⟨next, focus, nextValid⟩ := valid_header_has_valid_focus listing.elements listing.complete
          graph.property.1 graph.property.2.1 terminal valid
        let coreVertices := subtypeListing listing (DeletedSCC graph.val mark root)
        let coreGraph := flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1
        let coreRoot : {v // DeletedSCC graph.val mark root v} := ⟨root, Ne.symm focus.1, sameSCC_refl _ root⟩
        let coreMark : {v // DeletedSCC graph.val mark root v} := ⟨next, cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩
        have coreValid := flat_marked_focus_core_next_valid listing graph.property.1 graph.property.2.1
          graph.property.2.2 focus nextValid
        have smaller : coreVertices.elements.length < n := by
          have strict := flat_marked_focus_core_population_strict listing graph.val root mark
          simpa only [size] using strict
        obtain ⟨finalSize, gammas, rest⟩ := ih coreVertices.elements.length smaller
          {v // DeletedSCC graph.val mark root v} coreVertices coreRoot coreGraph coreMark rfl coreValid
        exact ⟨finalSize, (subtypeListing listing (FlatMarkedLimboRegion graph.val root mark)).elements.length :: gammas,
          .step listing graph focus nextValid rest⟩
  exact complete vertices.elements.length V vertices h graph x rfl valid

theorem flat_marked_actual_pool_profile_size {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {finalSize : Nat} {gammas : List Nat}
    (peel : FlatMarkedActualPoolPeel V vertices h graph x finalSize gammas) :
    flatMarkedPermittedPoolSize vertices graph.val h x = finalSize + gammas.sum := by
  induction peel with
  | terminal vertices h graph =>
    simpa only [List.sum_nil, Nat.add_zero] using flat_marked_actual_terminal_pool_size vertices graph
  | step vertices graph focus valid rest ih =>
    rw [flat_marked_actual_pool_size_step vertices graph.property.1 graph.property.2.1 graph.property.2.2 focus valid,
      ih, List.sum_cons]
    omega

theorem flat_marked_actual_pool_final_core_limbos (vertices : FiniteListing V) {h x : V}
    (graph : FlatStrongGraph V h) (valid : T1T2Collapse graph.val x) :
    ∃ finalSize gammas, FlatMarkedActualPoolPeel V vertices h graph x finalSize gammas ∧
      flatMarkedPermittedPoolSize vertices graph.val h x = finalSize + gammas.sum := by
  obtain ⟨finalSize, gammas, peel⟩ := flat_marked_actual_complete_pool_peel vertices graph valid
  exact ⟨finalSize, gammas, peel, flat_marked_actual_pool_profile_size peel⟩

theorem flat_marked_actual_pool_final_size_positive {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {finalSize : Nat} {gammas : List Nat}
    (peel : FlatMarkedActualPoolPeel V vertices h graph x finalSize gammas) : 0 < finalSize := by
  induction peel with
  | terminal vertices h _ => exact finite_listing_positive vertices h
  | step _ _ _ _ _ ih => exact ih

end ReducibleFlow.Formal

