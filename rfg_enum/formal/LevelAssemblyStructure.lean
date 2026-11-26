module
public import DAGCoverage
public import BipartiteColumns
public import FunctionCounting
public import ProductCounting
public import SumCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

/-- Literal quotient-level data: a cone's focus is another cone or the
level exit; free arcs and virtual-root direct arcs are independent data. -/
structure LevelAssemblyData (C : Type u) (F : Type w) where
  focus : C → Option C
  freeEdges : F → Sum C F → Prop
  direct : Sum C F → Prop

def levelFocusRelation (data : LevelAssemblyData C F) (a b : C) : Prop :=
  data.focus a = some b

def levelFreeRelation (data : LevelAssemblyData C F) (a b : F) : Prop :=
  data.freeEdges a (.inr b)

def levelInternalRelation (data : LevelAssemblyData C F) :
    Sum C F → Sum C F → Prop
  | .inl a, .inl b => levelFocusRelation data a b
  | .inl _, .inr _ => False
  | .inr a, b => data.freeEdges a b

def levelFedRelation (data : LevelAssemblyData C F) :
    Option (Sum C F) → Option (Sum C F) → Prop
  | none, some b => data.direct b
  | some a, some b => levelInternalRelation data a b
  | _, none => False

def LevelConeNode : Option (Sum C F) → Prop
  | some (.inl _) => True
  | _ => False

/-- The conditions in Definition levelasm, before choosing each free's
own escape bit. The return vertex is virtual and has no internal arcs. -/
def LevelAssemblySpec (data : LevelAssemblyData C F) (allowed : C → Prop)
    (ret : Option F) : Prop :=
  Acyclic (levelFocusRelation data) ∧
  Acyclic (levelFreeRelation data) ∧
  (∀ r, ret = some r → ∀ v, ¬ data.freeEdges r v) ∧
  (∀ c, ¬ allowed c → ∃ a, data.focus a = some c) ∧
  ConeAvoidCoverage (levelFedRelation data) none LevelConeNode

abbrev LevelAssembly (C : Type u) (F : Type w) (allowed : C → Prop) (ret : Option F) :=
  {data : LevelAssemblyData C F // LevelAssemblySpec data allowed ret}

noncomputable def levelAssemblyDataListing (cones : FiniteListing C) (frees : FiniteListing F) :
    FiniteListing (LevelAssemblyData C F) := by
  let records := productListing
    (functionListing cones (optionListing cones) none)
    (productListing (matrixListing frees (sumListing cones frees))
      (predicateListing (sumListing cones frees).elements (sumListing cones frees).complete))
  let assemble := fun record : (C → Option C) × (F → Sum C F → Prop) × (Sum C F → Prop) =>
    LevelAssemblyData.mk record.1 record.2.1 record.2.2
  exact listingFromCover (records.elements.map assemble) (fun data =>
    List.mem_map.mpr ⟨(data.focus, data.freeEdges, data.direct),
      records.complete _, by cases data; rfl⟩)

noncomputable def levelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) : FiniteListing (LevelAssembly C F allowed ret) :=
  subtypeListing (levelAssemblyDataListing cones frees) (fun data => LevelAssemblySpec data allowed ret)

theorem level_internal_cone_reach {data : LevelAssemblyData C F} {a : C} {v : Sum C F}
    (path : Reach (levelInternalRelation data) (.inl a) v) :
    ∃ b, v = .inl b ∧ Reach (levelFocusRelation data) a b := by
  induction path with
  | refl => exact ⟨a, rfl, Reach.refl⟩
  | @tail p q before edge ih =>
    obtain ⟨b, same, focusPath⟩ := ih
    subst p
    cases q with
    | inl q => exact ⟨q, rfl, Reach.tail focusPath edge⟩
    | inr q => exact False.elim edge

theorem level_internal_free_reach {data : LevelAssemblyData C F} {v : Sum C F} {b : F}
    (path : Reach (levelInternalRelation data) v (.inr b)) :
    ∃ a, v = .inr a ∧ Reach (levelFreeRelation data) a b := by
  have general : ∀ target, Reach (levelInternalRelation data) v target →
      ∀ f, target = .inr f → ∃ a, v = .inr a ∧ Reach (levelFreeRelation data) a f := by
    intro target walk
    induction walk with
    | refl => intro f same; exact ⟨f, same, Reach.refl⟩
    | @tail p q before edge ih =>
      intro f same
      subst q
      cases p with
      | inl c => exact False.elim edge
      | inr p =>
        obtain ⟨a, origin, freePath⟩ := ih p rfl
        exact ⟨a, origin, Reach.tail freePath edge⟩
  exact general (.inr b) path b rfl

theorem level_internal_acyclic {data : LevelAssemblyData C F}
    (focus : Acyclic (levelFocusRelation data)) (frees : Acyclic (levelFreeRelation data)) :
    Acyclic (levelInternalRelation data) := by
  intro a b edge back
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      obtain ⟨c, same, path⟩ := level_internal_cone_reach back
      have equal : a = c := Sum.inl.inj same
      subst c
      exact focus a b edge path
    | inr b => exact edge
  | inr a =>
    cases b with
    | inl b =>
      obtain ⟨c, impossible, _⟩ := level_internal_cone_reach back
      cases impossible
    | inr b =>
      obtain ⟨c, same, path⟩ := level_internal_free_reach back
      have equal : b = c := Sum.inr.inj same
      subst c
      exact frees a b edge path

theorem level_fed_nonroot_reach {data : LevelAssemblyData C F} {a : Sum C F}
    {v : Option (Sum C F)} (path : Reach (levelFedRelation data) (some a) v) :
    ∃ b, v = some b ∧ Reach (levelInternalRelation data) a b := by
  induction path with
  | refl => exact ⟨a, rfl, Reach.refl⟩
  | @tail p q before edge ih =>
    obtain ⟨b, same, inner⟩ := ih
    subst p
    cases q with
    | none => exact False.elim edge
    | some q => exact ⟨q, rfl, Reach.tail inner edge⟩

theorem level_fed_acyclic {data : LevelAssemblyData C F}
    (focus : Acyclic (levelFocusRelation data)) (frees : Acyclic (levelFreeRelation data)) :
    Acyclic (levelFedRelation data) := by
  have internal := level_internal_acyclic focus frees
  intro a b edge back
  cases b with
  | none => cases a <;> exact edge
  | some b =>
    obtain ⟨c, same, path⟩ := level_fed_nonroot_reach back
    subst a
    exact internal c b edge path

theorem level_assembly_fed_acyclic (allowed : C → Prop) (ret : Option F)
    (assembly : LevelAssembly C F allowed ret) : Acyclic (levelFedRelation assembly.val) :=
  level_fed_acyclic assembly.property.1 assembly.property.2.1

theorem level_assembly_coverage_local (cones : FiniteListing C) (frees : FiniteListing F)
    {data : LevelAssemblyData C F} (focus : Acyclic (levelFocusRelation data))
    (freeGraph : Acyclic (levelFreeRelation data)) :
    ConeAvoidCoverage (levelFedRelation data) none LevelConeNode ↔
      Flow (levelFedRelation data) none ∧
        NoConeSingletonPredecessor (levelFedRelation data) LevelConeNode :=
  dag_cone_coverage_iff (optionListing (sumListing cones frees)).elements
    (optionListing (sumListing cones frees)).complete (level_fed_acyclic focus freeGraph)

end ReducibleFlow.Formal

