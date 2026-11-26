module
public import ExponentialAssemblyBridge
public import AcyclicFibers

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def focusGraftParent (forest : RootedFocusForest V) : Sum Unit V → Sum Unit V
  | .inl _ => .inl ()
  | .inr v => match forest.val v with
    | none => .inl ()
    | some p => .inr p

def FocusGraftArc (forest : RootedFocusForest V) (a b : Sum Unit V) : Prop :=
  b ≠ Sum.inl () ∧ a = focusGraftParent forest b

theorem focus_graft_internal_arc (forest : RootedFocusForest V) (a b : V) :
    FocusGraftArc forest (Sum.inr a) (Sum.inr b) ↔ ForestArc forest b a := by
  cases value : forest.val b with
  | none => simp [FocusGraftArc, focusGraftParent, ForestArc, value]
  | some p => simp [FocusGraftArc, focusGraftParent, ForestArc, value, Eq.comm]

theorem focus_graft_root_arc (forest : RootedFocusForest V) (v : V) :
    FocusGraftArc forest (Sum.inl ()) (Sum.inr v) ↔ forest.val v = none := by
  cases value : forest.val v with
  | none => simp [FocusGraftArc, focusGraftParent, value]
  | some p => simp [FocusGraftArc, focusGraftParent, value]

theorem focus_graft_path_nonroot (forest : RootedFocusForest V) {a b : Sum Unit V}
    (path : Reach (FocusGraftArc forest) a b) (start : a ≠ Sum.inl ()) : b ≠ Sum.inl () := by
  cases path with
  | refl => exact start
  | tail _ edge => exact edge.1

theorem focus_graft_internal_path (forest : RootedFocusForest V) (a b : V)
    (path : Reach (FocusGraftArc forest) (Sum.inr a) (Sum.inr b)) :
    Reach (fun x y => ForestArc forest y x) a b := by
  have general : ∀ {x y : Sum Unit V}, Reach (FocusGraftArc forest) x y →
      ∀ (a b : V), x = Sum.inr a → y = Sum.inr b → Reach (fun s t => ForestArc forest t s) a b := by
    intro x y route
    induction route with
    | refl =>
      intro a b first second
      have same : a = b := Sum.inr.inj (first.symm.trans second)
      exact same ▸ Reach.refl
    | @tail p q before edge ih =>
      intro a b first second
      cases p with
      | inl unit =>
        cases unit
        have impossible := focus_graft_path_nonroot forest before (by rw [first]; intro same; cases same)
        exact False.elim (impossible rfl)
      | inr p =>
        have step : ForestArc forest b p :=
          (focus_graft_internal_arc forest p b).mp (second ▸ edge)
        exact .tail (ih a p first rfl) step
  exact general path a b rfl rfl

theorem focus_graft_acyclic (forest : RootedFocusForest V) : Acyclic (FocusGraftArc forest) := by
  intro a b edge back
  cases b with
  | inl unit => cases unit; exact edge.1 rfl
  | inr b =>
    cases a with
    | inl unit =>
      cases unit
      exact (focus_graft_path_nonroot forest back (by intro same; cases same)) rfl
    | inr a =>
      exact forest.property b a ((focus_graft_internal_arc forest a b).mp edge)
        (reach_reverse (focus_graft_internal_path forest b a back))

theorem focus_graft_flow (vertices : FiniteListing V) (forest : RootedFocusForest V) :
    Flow (FocusGraftArc forest) (Sum.inl ()) := by
  have allVertices : ∀ v : V, Reach (FocusGraftArc forest) (Sum.inl ()) (Sum.inr v) := by
    intro v
    apply (finite_acyclic_wellFounded vertices.elements vertices.complete (acyclic_reverse forest.property)).induction v
    intro v ih
    cases value : forest.val v with
    | none => exact reach_edge ((focus_graft_root_arc forest v).mpr value)
    | some p =>
      exact .tail (ih p value) ((focus_graft_internal_arc forest p v).mpr value)
  intro v
  cases v with
  | inl unit => cases unit; exact .refl
  | inr v => exact allVertices v

/-- Adjoining a fresh root above every actual focus-forest component produces
a genuine rooted tree; reachability follows from finite acyclic descent. -/
def focusTreeGraft (vertices : FiniteListing V) (forest : RootedFocusForest V) :
    RootedParentTree (Sum Unit V) (Sum.inl ()) where
  parent := focusGraftParent forest
  root := rfl
  acyclic := focus_graft_acyclic forest
  flow := focus_graft_flow vertices forest

def deletedTreeFocusValue (tree : RootedParentTree (Sum Unit V) (Sum.inl ())) (v : V) : Option V :=
  match tree.parent (Sum.inr v) with
  | .inl _ => none
  | .inr p => some p

theorem deleted_tree_focus_arc (tree : RootedParentTree (Sum Unit V) (Sum.inl ())) (a b : V) :
    deletedTreeFocusValue tree a = some b ↔ TreeArc tree (Sum.inr b) (Sum.inr a) := by
  cases value : tree.parent (Sum.inr a) with
  | inl unit => cases unit; simp [deletedTreeFocusValue, TreeArc, value]
  | inr p => simp [deletedTreeFocusValue, TreeArc, value, Eq.comm]

def deletedTreeFocus (tree : RootedParentTree (Sum Unit V) (Sum.inl ())) : RootedFocusForest V :=
  ⟨deletedTreeFocusValue tree, by
    intro a b edge back
    have treeEdge := (deleted_tree_focus_arc tree a b).mp edge
    have treePath := reach_map Sum.inr
      (fun x y arc => (deleted_tree_focus_arc tree y x).mp arc) (reach_reverse back)
    exact tree.acyclic (Sum.inr b) (Sum.inr a) treeEdge treePath⟩

theorem deleted_grafted_focus_inverse (vertices : FiniteListing V) (forest : RootedFocusForest V) :
    deletedTreeFocus (focusTreeGraft vertices forest) = forest := by
  apply Subtype.ext
  funext v
  change deletedTreeFocusValue (focusTreeGraft vertices forest) v = forest.val v
  unfold deletedTreeFocusValue
  change (match focusGraftParent forest (Sum.inr v) with | .inl _ => none | .inr p => some p) = forest.val v
  simp only [focusGraftParent]
  cases value : forest.val v <;> rfl

theorem grafted_deleted_tree_inverse (vertices : FiniteListing V)
    (tree : RootedParentTree (Sum Unit V) (Sum.inl ())) :
    focusTreeGraft vertices (deletedTreeFocus tree) = tree := by
  apply rooted_parent_tree_ext
  funext v
  cases v with
  | inl unit => cases unit; exact tree.root.symm
  | inr v =>
    change focusGraftParent (deletedTreeFocus tree) (Sum.inr v) = tree.parent (Sum.inr v)
    simp only [focusGraftParent, deletedTreeFocus, deletedTreeFocusValue]
    cases value : tree.parent (Sum.inr v) with
    | inl unit => cases unit; rfl
    | inr p => rfl

def focusGraftingLabels (vertices : FiniteListing V) :
    LabelIso (RootedFocusForest V) (RootedParentTree (Sum Unit V) (Sum.inl ())) :=
  ⟨focusTreeGraft vertices, deletedTreeFocus,
    deleted_grafted_focus_inverse vertices, grafted_deleted_tree_inverse vertices⟩

theorem grafted_tree_internal_branch (vertices : FiniteListing V) (forest : RootedFocusForest V) (v : V) :
    TreeBranch (focusTreeGraft vertices forest) (Sum.inr v) ↔ ForestBranch forest v := by
  constructor
  · rintro ⟨d, e, different, first, second⟩
    cases d with
    | inl unit => cases unit; exact False.elim (first.1 rfl)
    | inr d =>
      cases e with
      | inl unit => cases unit; exact False.elim (second.1 rfl)
      | inr e =>
        exact ⟨d, e, fun same => different (congrArg Sum.inr same),
          (focus_graft_internal_arc forest v d).mp first,
          (focus_graft_internal_arc forest v e).mp second⟩
  · rintro ⟨d, e, different, first, second⟩
    exact ⟨Sum.inr d, Sum.inr e, fun same => different (Sum.inr.inj same),
      (focus_graft_internal_arc forest v d).mpr first,
      (focus_graft_internal_arc forest v e).mpr second⟩

theorem grafted_tree_root_branch (vertices : FiniteListing V) (forest : RootedFocusForest V) :
    TreeBranch (focusTreeGraft vertices forest) (Sum.inl ()) ↔
      ∃ d e : V, d ≠ e ∧ forest.val d = none ∧ forest.val e = none := by
  constructor
  · rintro ⟨d, e, different, first, second⟩
    cases d with
    | inl unit => cases unit; exact False.elim (first.1 rfl)
    | inr d =>
      cases e with
      | inl unit => cases unit; exact False.elim (second.1 rfl)
      | inr e => exact ⟨d, e, fun same => different (congrArg Sum.inr same),
          (focus_graft_root_arc forest d).mp first, (focus_graft_root_arc forest e).mp second⟩
  · rintro ⟨d, e, different, first, second⟩
    exact ⟨Sum.inr d, Sum.inr e, fun same => different (Sum.inr.inj same),
      (focus_graft_root_arc forest d).mpr first, (focus_graft_root_arc forest e).mpr second⟩

end ReducibleFlow.Formal

