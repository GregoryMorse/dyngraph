module
public import FlatMarkedPhysicalChildRecovery
public import FiniteMarkedSelection

@[expose] public section

/-! Complete actual physical profiles commute with graph label isomorphisms,
including every recursive core and each ordered cone/limbo population. -/
namespace ReducibleFlow.Formal
universe u
variable {V W : Type u}

theorem flat_marked_graph_iso_deleted_core {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {h x : V} {j y : W} (roots : iso.forward h = j) (marks : iso.forward x = y) (v : V) :
    DeletedSCC F y j (iso.forward v) ↔ DeletedSCC E x h v := by
  have neq : iso.forward v ≠ iso.forward x ↔ v ≠ x :=
    ⟨fun different same => different (congrArg iso.forward same), fun different same => different (iso_injective iso same)⟩
  have scc := (iso_scc_iff (iso.deleted x) (a := h) (b := v)).symm
  change SameSCC (deleteVertex F (iso.forward x)) (iso.forward h) (iso.forward v) ↔ SameSCC (deleteVertex E x) h v at scc
  simpa only [DeletedSCC, roots, marks] using and_congr neq scc

def flatMarkedGraphIsoCoreLabels {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {h x : V} {j y : W} (roots : iso.forward h = j) (marks : iso.forward x = y) :
    LabelIso {v // DeletedSCC E x h v} {v // DeletedSCC F y j v} :=
  markedSubtypeLabels ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
    (DeletedSCC E x h) (DeletedSCC F y j) (flat_marked_graph_iso_deleted_core iso roots marks)

def flatMarkedGraphIsoInducedCore {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {h x : V} {j y : W} (roots : iso.forward h = j) (marks : iso.forward x = y) :
    GraphIso (inducedRelation E (DeletedSCC E x h)) (inducedRelation F (DeletedSCC F y j)) where
  forward := (flatMarkedGraphIsoCoreLabels iso roots marks).forward
  backward := (flatMarkedGraphIsoCoreLabels iso roots marks).backward
  left_inverse := (flatMarkedGraphIsoCoreLabels iso roots marks).left_inverse
  right_inverse := (flatMarkedGraphIsoCoreLabels iso roots marks).right_inverse
  edge_iff := fun a b => iso.edge_iff a.val b.val

theorem flat_marked_graph_iso_cone_population (source : FiniteListing V) (target : FiniteListing W)
    {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F)
    {h x : V} {j y : W} (roots : iso.forward h = j) (marks : iso.forward x = y) :
    (subtypeListing source (DominatorCone E h x)).elements.length =
      (subtypeListing target (DominatorCone F j y)).elements.length := by
  let labels : LabelIso V W := ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
  let selected := markedSubtypeLabels labels (DominatorCone E h x) (DominatorCone F j y)
    (fun v => by simpa only [DominatorCone, roots, marks] using (iso_dominates_iff iso (root := h) (x := x) (v := v)).symm)
  exact bijection_listing_length _ _ selected.forward selected.backward selected.left_inverse selected.right_inverse

theorem flat_marked_graph_iso_limbo_population (source : FiniteListing V) (target : FiniteListing W)
    {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F)
    {h x : V} {j y : W} (roots : iso.forward h = j) (marks : iso.forward x = y) :
    (subtypeListing source (FlatMarkedLimboRegion E h x)).elements.length =
      (subtypeListing target (FlatMarkedLimboRegion F j y)).elements.length := by
  let labels : LabelIso V W := ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
  have regions : ∀ v, FlatMarkedLimboRegion F j y (iso.forward v) ↔ FlatMarkedLimboRegion E h x v := by
    intro v
    have cone : DominatorCone F j y (iso.forward v) ↔ DominatorCone E h x v := by
      simpa only [DominatorCone, roots, marks] using (iso_dominates_iff iso (root := h) (x := x) (v := v)).symm
    exact and_congr (not_congr cone) (not_congr (flat_marked_graph_iso_deleted_core iso roots marks v))
  let selected := markedSubtypeLabels labels (FlatMarkedLimboRegion E h x) (FlatMarkedLimboRegion F j y) regions
  exact bijection_listing_length _ _ selected.forward selected.backward selected.left_inverse selected.right_inverse

theorem flat_marked_actual_profile_graph_iso {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {c : Nat} {kg : List (Nat × Nat)}
    (profile : FlatMarkedActualShellProfile V vertices h graph x c kg)
    (targetVertices : FiniteListing W) {j y : W} (target : FlatStrongGraph W j)
    (iso : GraphIso graph.val target.val) (roots : iso.forward h = j) (marks : iso.forward x = y) :
    FlatMarkedActualShellProfile W targetVertices j target y c kg := by
  induction profile generalizing W with
  | terminal vertices h graph =>
    have rootMark : y = j := marks.symm.trans roots
    subst y
    have size := bijection_listing_length vertices targetVertices iso.forward iso.backward iso.left_inverse iso.right_inverse
    rw [size, roots]
    exact .terminal targetVertices j target
  | @step U vertices h x e graph focus valid c kg rest ih =>
    have mappedFocus : ConeFocus target.val j y (iso.forward e) := by
      simpa only [roots, marks] using iso_cone_focus_forward iso focus
    have mappedValid : T1T2Collapse target.val (iso.forward e) :=
      (finite_collapse_iff_hu targetVertices.elements targetVertices.complete
        (target.property.1 (iso.forward e))).mpr (iso_hu iso (collapse_hu valid))
    let coreIso := flatMarkedGraphIsoInducedCore iso roots marks
    let targetCore := flatMarkedFocusCore target.property.2.1 target.property.2.2 mappedFocus.1
    have childRoots : coreIso.forward (⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩ : {v // DeletedSCC graph.val x h v}) =
        (⟨j, Ne.symm mappedFocus.1, sameSCC_refl _ j⟩ : {v // DeletedSCC target.val y j v}) := Subtype.ext roots
    have childMarks : coreIso.forward (⟨e, cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ : {v // DeletedSCC graph.val x h v}) =
        (⟨iso.forward e, cone_focus_root_scc target.property.1 target.property.2.1 mappedFocus⟩ : {v // DeletedSCC target.val y j v}) := rfl
    have mappedRest := ih (subtypeListing targetVertices (DeletedSCC target.val y j)) targetCore coreIso childRoots childMarks
    have coneSize := flat_marked_graph_iso_cone_population vertices targetVertices iso roots marks
    have limboSize := flat_marked_graph_iso_limbo_population vertices targetVertices iso roots marks
    rw [coneSize, limboSize]
    exact .step targetVertices target mappedFocus mappedValid mappedRest

theorem flat_marked_physical_frame_profile_step (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) {c : Nat} {rest : List (Nat × Nat)}
    (child : FlatMarkedActualShellProfile (FlatMarkedAllocationCore allocation.tag)
      (subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3)))
      (flatMarkedFrameEntry allocation) data.core focus c rest) :
    FlatMarkedActualShellProfile V vertices h (flatMarkedPhysicalFrameGraph vertices data) x c ((k, g) :: rest) := by
  let graph := flatMarkedPhysicalFrameGraph vertices data
  have physicalFocus := flat_marked_physical_frame_actual_focus vertices data
  let core := flatMarkedFocusCore graph.property.2.1 graph.property.2.2 physicalFocus.1
  let actualVertices := subtypeListing vertices (DeletedSCC graph.val x h)
  have mappedChild : FlatMarkedActualShellProfile {v // DeletedSCC graph.val x h v}
      actualVertices ⟨h, Ne.symm physicalFocus.1, sameSCC_refl _ h⟩ core
      ⟨focus.val, cone_focus_root_scc graph.property.1 graph.property.2.1 physicalFocus⟩ c rest :=
    flat_marked_actual_profile_graph_iso child actualVertices core
      (flatMarkedPhysicalActualChildGraphIso data) rfl rfl
  have conePred : DominatorCone graph.val h x =
      (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1) := by
    funext v
    exact propext (flat_marked_physical_frame_cone_region vertices data v)
  have limboPred : FlatMarkedLimboRegion graph.val h x = (fun v => allocation.tag v = some 2) := by
    funext v
    exact propext (flat_marked_physical_frame_limbo_region vertices data v)
  have coneSize : (subtypeListing vertices (DominatorCone graph.val h x)).elements.length = 1 + k := by
    rw [conePred]
    exact flat_marked_independent_frame_cone_population vertices h x k g groups allocation firstPortal
  have limboSize : (subtypeListing vertices (FlatMarkedLimboRegion graph.val h x)).elements.length = g := by
    rw [limboPred]
    exact flat_marked_independent_frame_limbo_population vertices h k g groups allocation
  have whole := FlatMarkedActualShellProfile.step vertices graph physicalFocus
    (flat_marked_physical_frame_global_next_valid vertices data) mappedChild
  have fillerSize : (subtypeListing vertices (DominatorCone graph.val h x)).elements.length - 1 = k := by omega
  simpa only [fillerSize, limboSize] using whole

end ReducibleFlow.Formal

