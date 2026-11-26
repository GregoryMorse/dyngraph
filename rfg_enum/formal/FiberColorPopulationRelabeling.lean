module
public import FiberColorPopulationMatrices
public import ColoredLabelIsomorphisms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z q
variable {V : Type u} {C : Type w} {J : Type q}

noncomputable def fiberColorPopulationRowLabels (vertices : FiniteListing V) (tag : V → C)
    (cells : C → Type z) (first second : ∀ v, cells (tag v))
    (same : fiberColorPopulationMatrix vertices tag cells first =
      fiberColorPopulationMatrix vertices tag cells second) (c : C) :
    ColoredLabelIso (splitFiberFunction tag cells first c) (splitFiberFunction tag cells second c) :=
  equalColorSizeLabels (tagFiberListing vertices tag c) (tagFiberListing vertices tag c)
    (splitFiberFunction tag cells first c) (splitFiberFunction tag cells second c)
    ((color_population_vector_eq_iff (tagFiberListing vertices tag c)
      (splitFiberFunction tag cells first c) (splitFiberFunction tag cells second c)).mp (congrFun same c))

/-- Equal joint matrices construct a label map preserving old classes,
with each row's new-cell value matched inside that same class. -/
noncomputable def fiberColorPopulationLabels (vertices : FiniteListing V) (tag : V → C)
    (cells : C → Type z) (first second : ∀ v, cells (tag v))
    (same : fiberColorPopulationMatrix vertices tag cells first =
      fiberColorPopulationMatrix vertices tag cells second) : ColoredLabelIso tag tag :=
  coloredLabelIsoAssemble tag tag (fun c => (fiberColorPopulationRowLabels vertices tag cells first second same c).val)

theorem fiber_function_observation_split (tag : V → C) (cells : C → Type z)
    (values : ∀ v, cells (tag v)) (observation : ∀ c, cells c → J)
    (c : C) (vertex : TagFiber tag c) :
    observation c (splitFiberFunction tag cells values c vertex) =
      observation (tag vertex.val) (values vertex.val) := by
  rcases vertex with ⟨v, named⟩
  cases named
  rfl

theorem fiber_color_population_labels_observation (vertices : FiniteListing V) (tag : V → C)
    (cells : C → Type z) (first second : ∀ v, cells (tag v))
    (same : fiberColorPopulationMatrix vertices tag cells first =
      fiberColorPopulationMatrix vertices tag cells second)
    (observation : ∀ c, cells c → J) (v : V) :
    observation (tag ((fiberColorPopulationLabels vertices tag cells first second same).val.forward v))
      (second ((fiberColorPopulationLabels vertices tag cells first second same).val.forward v)) =
      observation (tag v) (first v) := by
  let rows := fiberColorPopulationRowLabels vertices tag cells first second same (tag v)
  let vertex : TagFiber tag (tag v) := ⟨v, rfl⟩
  have firstSplit := fiber_function_observation_split tag cells first observation (tag v) vertex
  have secondSplit := fiber_function_observation_split tag cells second observation (tag v) (rows.val.forward vertex)
  have matched := congrArg (observation (tag v)) (rows.property vertex)
  exact secondSplit.symm.trans (matched.trans firstSplit)

end ReducibleFlow.Formal

