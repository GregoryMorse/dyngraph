module

public import LNF.Reducible.NaturalLoop
import LNF.Reducible.Parent
public import LNF.Reducible.EntryRoot
import Dominator
import LNF.Reducible.Types

public section

/-! A graph-and-domination characterization of accepted loop families,
independent of DFS on reachable reducible inputs. Agreement with specific
cited Tarjan/Havlak procedures remains a separate refinement obligation. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- Non-head vertices returning to the header entirely through vertices it dominates. -/
def DominatedMembers (I : CollapseInputs V) (head v : V) : Prop :=
  v ≠ head ∧ Dominates (collapseGraph I) none (some head) (some v) ∧
    Reach (inside (fun a b => I.edge a b = true)
      (fun w => Dominates (collapseGraph I) none (some head) (some w))) v head

/-- Accepted DFS-relative natural loops have an exact domination-only description. -/
theorem natural_members_iff_dominated (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (head v : V) :
    NaturalMembers I head v ↔ DominatedMembers I head v := by
  constructor
  · intro natural
    have member := natural_members_captured I registered unique success natural
    refine ⟨natural.1, collapse_header_dominance I registered unique success member, ?_⟩
    apply reach_inside_of_returns (fun a b => I.edge a b = true) (I.jungle.Anc head)
      (fun w => Dominates (collapseGraph I) none (some head) (some w)) head ?_ natural.2.2 Reach.refl
    intro w below returns
    by_cases same : w = head
    · subst w
      exact dominates_self (collapseGraph I) none (some head)
    · exact collapse_header_dominance I registered unique success
        (natural_members_captured I registered unique success ⟨same, below, returns⟩)
  · intro dominated
    refine ⟨dominated.1, augmented_dominator_ancestor I valid head v dominated.2.1, ?_⟩
    exact reach_mono (fun a b edge =>
      ⟨augmented_dominator_ancestor I valid head a edge.1,
       augmented_dominator_ancestor I valid head b edge.2.1, edge.2.2⟩) dominated.2.2

theorem collapse_members_iff_dominated (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) (head v : V) :
    TransitiveMembers state.headers head v ↔ DominatedMembers I head v :=
  (collapse_members_iff_natural I valid registered unique success head v).trans
    (natural_members_iff_dominated I valid registered unique success head v)

/-- Equal real graphs and virtual entry edges give identical accepted loop families. -/
theorem collapse_families_dfs_independent (I K : CollapseInputs V) (validI : ValidInput I)
    (validK : ValidInput K) (registeredI : ∀ v, v ∈ I.vertices) (uniqueI : I.vertices.Nodup)
    (registeredK : ∀ v, v ∈ K.vertices) (uniqueK : K.vertices.Nodup)
    (sameEdges : I.edge = K.edge) (sameGraph : collapseGraph I = collapseGraph K)
    {left right : CollapseState V} (leftRun : collapse I = some left) (rightRun : collapse K = some right)
    (head v : V) : TransitiveMembers left.headers head v ↔ TransitiveMembers right.headers head v := by
  rw [collapse_members_iff_dominated I validI registeredI uniqueI leftRun,
    collapse_members_iff_dominated K validK registeredK uniqueK rightRun]
  simp only [DominatedMembers, sameEdges, sameGraph]

/-- In particular, every valid DFS tree rooted at the same real entry gives the same loop families. -/
theorem reachable_families_dfs_independent (I K : CollapseInputs V) (validI : ValidInput I)
    (validK : ValidInput K) (registeredI : ∀ v, v ∈ I.vertices) (uniqueI : I.vertices.Nodup)
    (registeredK : ∀ v, v ∈ K.vertices) (uniqueK : K.vertices.Nodup)
    (r : V) (rootedI : EntryTree I r) (rootedK : EntryTree K r) (sameEdges : I.edge = K.edge)
    {left right : CollapseState V} (leftRun : collapse I = some left) (rightRun : collapse K = some right)
    (head v : V) : TransitiveMembers left.headers head v ↔ TransitiveMembers right.headers head v := by
  have sameGraph : collapseGraph I = collapseGraph K := by
    rw [collapseGraph_single_entry I r ((single_entry_iff_entry_tree I r).mpr rootedI),
      collapseGraph_single_entry K r ((single_entry_iff_entry_tree K r).mpr rootedK), sameEdges]
  exact collapse_families_dfs_independent I K validI validK registeredI uniqueI registeredK uniqueK
    sameEdges sameGraph leftRun rightRun head v

/-- The same families determine the same immediate-parent map, without equal DFS timestamps. -/
theorem reachable_headers_dfs_independent (I K : CollapseInputs V) (validI : ValidInput I)
    (validK : ValidInput K) (registeredI : ∀ v, v ∈ I.vertices) (uniqueI : I.vertices.Nodup)
    (registeredK : ∀ v, v ∈ K.vertices) (uniqueK : K.vertices.Nodup)
    (r : V) (rootedI : EntryTree I r) (rootedK : EntryTree K r) (sameEdges : I.edge = K.edge)
    {left right : CollapseState V} (leftRun : collapse I = some left) (rightRun : collapse K = some right) :
    left.headers = right.headers :=
  header_family_ext_any_order I.jungle left.headers right.headers
    (collapse_header_strict I registeredI uniqueI leftRun)
    (reachable_families_dfs_independent I K validI validK registeredI uniqueI registeredK uniqueK
      r rootedI rootedK sameEdges leftRun rightRun)

theorem reachable_bodies_dfs_independent (I K : CollapseInputs V) (validI : ValidInput I)
    (validK : ValidInput K) (registeredI : ∀ v, v ∈ I.vertices) (uniqueI : I.vertices.Nodup)
    (registeredK : ∀ v, v ∈ K.vertices) (uniqueK : K.vertices.Nodup)
    (r : V) (rootedI : EntryTree I r) (rootedK : EntryTree K r) (sameEdges : I.edge = K.edge)
    {left right : CollapseState V} (leftRun : collapse I = some left) (rightRun : collapse K = some right)
    (head v : V) : v ∈ left.bodies head ↔ v ∈ right.bodies head := by
  rw [collapse_direct_members_exact I registeredI uniqueI leftRun,
    collapse_direct_members_exact K registeredK uniqueK rightRun,
    reachable_headers_dfs_independent I K validI validK registeredI uniqueI registeredK uniqueK
      r rootedI rootedK sameEdges leftRun rightRun]

theorem reachable_types_dfs_independent (I K : CollapseInputs V) (validI : ValidInput I)
    (validK : ValidInput K) (registeredI : ∀ v, v ∈ I.vertices) (uniqueI : I.vertices.Nodup)
    (registeredK : ∀ v, v ∈ K.vertices) (uniqueK : K.vertices.Nodup)
    (r : V) (rootedI : EntryTree I r) (rootedK : EntryTree K r) (sameEdges : I.edge = K.edge)
    {left right : CollapseState V} (leftRun : collapse I = some left) (rightRun : collapse K = some right) :
    left.types = right.types := by
  funext head
  have bodies := reachable_bodies_dfs_independent I K validI validK registeredI uniqueI registeredK uniqueK
    r rootedI rootedK sameEdges leftRun rightRun head
  have sameEmpty : (left.bodies head).isEmpty = (right.bodies head).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isEmpty_iff, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
    exact ⟨fun empty v member => empty v ((bodies v).mpr member),
      fun empty v member => empty v ((bodies v).mp member)⟩
  rw [collapse_types_exact I registeredI uniqueI leftRun head,
    collapse_types_exact K registeredK uniqueK rightRun head, sameEmpty, sameEdges]

/-- The second DFS execution is derived from the first; headers, types, and both
member notions agree, without assuming the second oracle accepts. -/
theorem reachable_forest_dfs_independent (I K : CollapseInputs V) (validI : ValidInput I)
    (validK : ValidInput K) (registeredI : ∀ v, v ∈ I.vertices) (uniqueI : I.vertices.Nodup)
    (registeredK : ∀ v, v ∈ K.vertices) (uniqueK : K.vertices.Nodup)
    (r : V) (rootedI : EntryTree I r) (rootedK : EntryTree K r) (sameEdges : I.edge = K.edge)
    {left : CollapseState V} (leftRun : collapse I = some left) :
    ∃ right, collapse K = some right ∧ left.headers = right.headers ∧ left.types = right.types ∧
      (∀ head v, v ∈ left.bodies head ↔ v ∈ right.bodies head) ∧
      ∀ head v, TransitiveMembers left.headers head v ↔ TransitiveMembers right.headers head v := by
  have accepted : JReducible K :=
    (single_entry_dfs_independence I K validI validK registeredI uniqueI registeredK uniqueK r
      ((single_entry_iff_entry_tree I r).mpr rootedI) ((single_entry_iff_entry_tree K r).mpr rootedK)
      sameEdges).mp ⟨left, leftRun⟩
  obtain ⟨right, rightRun⟩ := accepted
  exact ⟨right, rightRun,
    reachable_headers_dfs_independent I K validI validK registeredI uniqueI registeredK uniqueK
      r rootedI rootedK sameEdges leftRun rightRun,
    reachable_types_dfs_independent I K validI validK registeredI uniqueI registeredK uniqueK
      r rootedI rootedK sameEdges leftRun rightRun,
    reachable_bodies_dfs_independent I K validI validK registeredI uniqueI registeredK uniqueK
      r rootedI rootedK sameEdges leftRun rightRun,
    reachable_families_dfs_independent I K validI validK registeredI uniqueI registeredK uniqueK
      r rootedI rootedK sameEdges leftRun rightRun⟩

end LNF.Reducible
