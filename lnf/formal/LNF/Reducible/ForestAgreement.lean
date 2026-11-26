module

public import LNF.Reducible.HavlakLoops

public section

/-! **`forest_agreement`** (round M06, `red:inline:forest_agreement`, part 3): on reducible reachable inputs the
maintained forest is the forest of Tarjan's interval procedure and of Havlak's procedure, and it does not depend on
the DFS.

The paper: "[the maintained forest] is the DFS-relative loop forest of Tarjan's interval analysis, which coincides
with Havlak's forest on reducible inputs; on reducible *reachable* inputs it is moreover independent of the DFS."

`forest_agreement` composes the three proved facts for two valid DFS-based inputs `I`, `K` of the same real graph
with the same entry `r`: every run of Tarjan's program, in every pop order, and of Havlak's program, on `I` and on
`K`, returns one forest (same representatives, loop-parent array and types); the Tarjan forests of `I` and `K` are
equal (DFS independence, `reachable_forest_dfs_independent`); Havlak's forest equals Tarjan's (never taking the
irreducible branch); and the forest has exactly the natural-loop members and the exact static types. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF Classical

universe u
variable {V : Type u} [DecidableEq V]

theorem havlak_run_iff (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {finalState : CollapseState V} (success : collapse I = some finalState) (r : HState V) :
    havlakLoops I r ↔ r = hProj I finalState := by
  obtain ⟨ex, un⟩ := havlak_agrees_collapse I registered unique success
  refine ⟨un r, ?_⟩
  rintro rfl
  obtain ⟨r0, h0⟩ := ex
  have := un r0 h0
  rw [this] at h0
  exact h0

/-- **`forest_agreement`.**  See the module docstring. -/
theorem forest_agreement (I K : CollapseInputs V) (validI : ValidInput I) (validK : ValidInput K)
    (registeredI : ∀ v, v ∈ I.vertices) (uniqueI : I.vertices.Nodup)
    (registeredK : ∀ v, v ∈ K.vertices) (uniqueK : K.vertices.Nodup)
    (r : V) (rootedI : EntryTree I r) (rootedK : EntryTree K r) (sameEdges : I.edge = K.edge)
    (reducible : JReducible I) :
    ∃ (sI sK : TState V) (hI hK : HState V),
      (∀ q, tarjanLoops I q ↔ q = some sI) ∧ (∀ q, tarjanLoops K q ↔ q = some sK) ∧
      (∀ q, havlakLoops I q ↔ q = hI) ∧ (∀ q, havlakLoops K q ↔ q = hK) ∧
      sI.parent = sK.parent ∧ sI.typ = sK.typ ∧
      hI.find = sI.find ∧ hI.parent = sI.parent ∧ (∀ v, hI.typ v = (sI.typ v).toH) ∧
      (∀ v, hI.typ v ≠ HType.irreducible) ∧
      (∀ head v, TransitiveMembers sI.parent head v ↔ NaturalMembers I head v) ∧
      (∀ head v, TransitiveMembers sK.parent head v ↔ NaturalMembers K head v) ∧
      (∀ h, sI.typ h = if (∃ v, sI.parent v = some h) then LoopType.reducible
        else if I.edge h h = true then LoopType.self else LoopType.nonheader) := by
  obtain ⟨left, leftRun⟩ := reducible
  obtain ⟨right, rightRun, sameHeaders, sameTypes, _, _⟩ :=
    reachable_forest_dfs_independent I K validI validK registeredI uniqueI registeredK uniqueK r rootedI rootedK
      sameEdges leftRun
  refine ⟨tProj left, tProj right, hProj I left, hProj K right,
    tarjan_run_iff I registeredI uniqueI leftRun, tarjan_run_iff K registeredK uniqueK rightRun,
    havlak_run_iff I registeredI uniqueI leftRun, havlak_run_iff K registeredK uniqueK rightRun,
    sameHeaders, sameTypes, rfl, rfl, fun v => rfl, ?_,
    fun head v => collapse_members_iff_natural I validI registeredI uniqueI leftRun head v,
    fun head v => collapse_members_iff_natural K validK registeredK uniqueK rightRun head v,
    fun h => collapse_types_by_parent I registeredI uniqueI leftRun h⟩
  intro v
  show (left.types v).toH ≠ HType.irreducible
  cases left.types v <;> simp

end LNF.Reducible
