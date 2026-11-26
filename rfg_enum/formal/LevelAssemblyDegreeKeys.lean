module
public import LevelAssemblyStructure
public import RefinedCoverageSourceSieve
public import MarkedCoverMonopoly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- A return placeholder is not a physical core target. -/
def LevelPhysicalNode (ret : Option F) : Sum C F → Prop
  | .inl _ => True
  | .inr f => ret ≠ some f

noncomputable def levelPhysicalNodeListing (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) : FiniteListing {v : Sum C F // LevelPhysicalNode ret v} :=
  subtypeListing (sumListing cones frees) (LevelPhysicalNode ret)

def levelCompletedRelation (data : LevelAssemblyData C F) (escape : F → Bool) :
    Option (Sum C F) → Option (Sum C F) → Prop
  | none, some b => data.direct b
  | some (.inl c), none => data.focus c = none
  | some (.inr f), none => escape f = true
  | some a, some b => levelInternalRelation data a b
  | none, none => False

/-- Actual outgoing arcs from a free to the level entry and non-return
nodes. This is a restriction of the completed level graph. -/
def levelFreePhysicalEdges (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) :
    F → Option {v : Sum C F // LevelPhysicalNode ret v} → Prop
  | f, none => escape f = true
  | f, some v => data.freeEdges f v.val

theorem level_free_physical_edges_actual (data : LevelAssemblyData C F) (escape : F → Bool)
    (ret : Option F) (f : F) (v : Option {v : Sum C F // LevelPhysicalNode ret v}) :
    levelFreePhysicalEdges data escape ret f v ↔
      levelCompletedRelation data escape (some (.inr f)) (v.map Subtype.val) := by
  cases v <;> rfl

noncomputable def levelNonReturnDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (f : F) : Nat :=
  selectionSize (levelPhysicalNodeListing cones frees ret).elements (fun v => data.freeEdges f v.val)

noncomputable def levelReturnShot (data : LevelAssemblyData C F) (ret : Option F) (f : F) : Bool :=
  match ret with
  | none => false
  | some r => decide (data.freeEdges f (.inr r))

noncomputable def levelFreeBaseDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (f : F) : Nat :=
  bipartiteOutDegree (optionListing (levelPhysicalNodeListing cones frees ret))
    (levelFreePhysicalEdges data escape ret) f

noncomputable def levelFreeRefinedKey (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (f : F) : Nat × Bool :=
  (levelFreeBaseDegree cones frees data escape ret f, levelReturnShot data ret f)

def LevelFreeEscapeRule (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (escape : F → Bool) : Prop :=
  ∀ f, levelNonReturnDegree cones frees data ret f = 0 → escape f = true

theorem level_free_base_degree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (f : F) :
    levelFreeBaseDegree cones frees data escape ret f =
      levelNonReturnDegree cones frees data ret f + bitValue (escape f) := by
  unfold levelFreeBaseDegree bipartiteOutDegree
  rw [selection_size_option_split]
  cases shape : escape f <;>
    simp [levelFreePhysicalEdges, levelNonReturnDegree, shape, bitValue, Nat.add_comm]

theorem level_nonreturn_degree_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (f : F) :
    levelNonReturnDegree cones frees data ret f = 0 ↔
      ∀ v, LevelPhysicalNode ret v → ¬ data.freeEdges f v := by
  rw [levelNonReturnDegree, selection_size_zero_iff_absent]
  constructor
  · intro absent v physical
    exact absent ⟨v, physical⟩
  · intro absent v
    exact absent v.val v.property

theorem level_return_shot_iff (data : LevelAssemblyData C F) (ret : Option F) (f : F) :
    levelReturnShot data ret f = true ↔ ∃ r, ret = some r ∧ data.freeEdges f (.inr r) := by
  cases ret with
  | none => simp [levelReturnShot]
  | some r => simp [levelReturnShot]

theorem level_zero_degree_forced_escape (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (escape : F → Bool)
    (rule : LevelFreeEscapeRule cones frees data ret escape) (f : F)
    (zero : levelNonReturnDegree cones frees data ret f = 0) :
    levelFreeBaseDegree cones frees data escape ret f = 1 := by
  rw [level_free_base_degree, zero, rule f zero]
  rfl

theorem level_positive_degree_escape_choices (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (escape : F → Bool) (f : F) :
    levelFreeBaseDegree cones frees data escape ret f =
      if escape f then levelNonReturnDegree cones frees data ret f + 1
      else levelNonReturnDegree cones frees data ret f := by
  rw [level_free_base_degree]
  cases escape f <;> simp [bitValue]

theorem level_return_has_zero_nonreturn_degree (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret)
    (r : F) (selected : ret = some r) :
    levelNonReturnDegree cones frees assembly.val ret r = 0 := by
  apply (level_nonreturn_degree_zero cones frees assembly.val ret r).mpr
  intro v _
  exact assembly.property.2.2.1 r selected v

theorem level_return_forced_base_degree (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret)
    (escape : F → Bool) (rule : LevelFreeEscapeRule cones frees assembly.val ret escape)
    (r : F) (selected : ret = some r) :
    levelFreeBaseDegree cones frees assembly.val escape ret r = 1 :=
  level_zero_degree_forced_escape cones frees assembly.val ret escape rule r
    (level_return_has_zero_nonreturn_degree cones frees allowed ret assembly r selected)

theorem level_nonreturn_degree_listing_independent (firstCones secondCones : FiniteListing C)
    (firstFrees secondFrees : FiniteListing F) (data : LevelAssemblyData C F) (ret : Option F) (f : F) :
    levelNonReturnDegree firstCones firstFrees data ret f =
      levelNonReturnDegree secondCones secondFrees data ret f :=
  selection_size_marked_relabel _ _ ⟨id, id, fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => Iff.rfl)

theorem level_free_key_listing_independent (firstCones secondCones : FiniteListing C)
    (firstFrees secondFrees : FiniteListing F) (data : LevelAssemblyData C F) (escape : F → Bool)
    (ret : Option F) (f : F) :
    levelFreeRefinedKey firstCones firstFrees data escape ret f =
      levelFreeRefinedKey secondCones secondFrees data escape ret f := by
  unfold levelFreeRefinedKey
  rw [level_free_base_degree, level_free_base_degree,
    level_nonreturn_degree_listing_independent firstCones secondCones firstFrees secondFrees]

noncomputable def levelFreeRefinedMultiset (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) : List (Nat × Bool) :=
  frees.elements.map (levelFreeRefinedKey cones frees data escape ret)

theorem level_free_refined_multiset_listing_independent (firstCones secondCones : FiniteListing C)
    (firstFrees secondFrees : FiniteListing F) (data : LevelAssemblyData C F)
    (escape : F → Bool) (ret : Option F) :
    (levelFreeRefinedMultiset firstCones firstFrees data escape ret).Perm
      (levelFreeRefinedMultiset secondCones secondFrees data escape ret) := by
  have keys : levelFreeRefinedKey firstCones firstFrees data escape ret =
      levelFreeRefinedKey secondCones secondFrees data escape ret := by
    funext f
    exact level_free_key_listing_independent firstCones secondCones firstFrees secondFrees data escape ret f
  have labels := (List.perm_ext_iff_of_nodup firstFrees.nodup secondFrees.nodup).mpr
    (fun f => ⟨fun _ => secondFrees.complete f, fun _ => firstFrees.complete f⟩)
  unfold levelFreeRefinedMultiset
  rw [keys]
  exact labels.map _

end ReducibleFlow.Formal

