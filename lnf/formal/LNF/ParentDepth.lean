module

public import LNF.Jungle
public import Init.Data.List.Perm

public section

/-!
Structural DFS-jungle depth, measured by actual parent arcs from the virtual
root. Timestamp rank is used only to justify termination. Depth is the length
of the literal parent chain, never a timestamp gap or observed update work.
-/

set_option autoImplicit false
namespace LNF
open ReducibleFlow.Formal
universe u
variable {V : Type u}

@[expose] def parentChain (J : Jungle V) (current : Option V) : List V :=
  match current with
  | none => []
  | some node => node :: parentChain J (J.parent node)
termination_by J.pre current
decreasing_by exact J.parent_strict node

@[expose] def parentDepth (J : Jungle V) (current : Option V) : Nat :=
  (parentChain J current).length

theorem parentChain_sound (J : Jungle V) (current : Option V) (ancestor : V)
    (member : ancestor ∈ parentChain J current) :
    ∃ target, current = some target ∧ J.Anc ancestor target := by
  cases selected : current with
  | none =>
    simp only [selected] at member ⊢
    rw [parentChain] at member
    exact False.elim (List.not_mem_nil member)
  | some target =>
    simp only [selected] at member ⊢
    rw [parentChain] at member
    rcases List.mem_cons.mp member with same | earlier
    · subst ancestor
      exact ⟨target, rfl, Reach.refl⟩
    · obtain ⟨parent, link, history⟩ := parentChain_sound J (J.parent target) ancestor earlier
      exact ⟨target, rfl, Reach.tail history link⟩
termination_by J.pre current
decreasing_by simpa only [selected] using J.parent_strict target

theorem parentChain_complete (J : Jungle V) (ancestor target : V) (path : J.Anc ancestor target) :
    ancestor ∈ parentChain J (some target) := by
  by_cases same : ancestor = target
  · subst ancestor
    rw [parentChain]
    exact List.mem_cons_self
  · obtain ⟨parent, edge, history⟩ : ∃ parent, J.parent target = some parent ∧ J.Anc ancestor parent := by
      cases path with
      | refl => exact False.elim (same rfl)
      | @tail parent _ history edge => exact ⟨parent, edge, history⟩
    rw [parentChain, edge]
    exact List.mem_cons_of_mem _ (parentChain_complete J ancestor parent history)
termination_by J.pre (some target)
decreasing_by
  have lower := J.parent_strict target
  rw [edge] at lower
  exact lower

theorem parentChain_mem_iff (J : Jungle V) (ancestor target : V) :
    ancestor ∈ parentChain J (some target) ↔ J.Anc ancestor target := by
  constructor
  · intro member
    obtain ⟨finish, same, path⟩ := parentChain_sound J (some target) ancestor member
    have equal := Option.some.inj same
    subst finish
    exact path
  · exact parentChain_complete J ancestor target

theorem parentChain_nodup (J : Jungle V) (current : Option V) :
    (parentChain J current).Nodup := by
  cases current with
  | none => rw [parentChain]; exact List.nodup_nil
  | some target =>
    rw [parentChain]
    apply List.nodup_cons.mpr
    refine ⟨?_, parentChain_nodup J (J.parent target)⟩
    intro repeated
    obtain ⟨parent, link, reverse⟩ := parentChain_sound J (J.parent target) target repeated
    have weak := ((ancestor_iff_interval J target parent).mp reverse).1
    have strict := J.parent_strict target
    rw [link] at strict
    omega
termination_by J.pre current
decreasing_by exact J.parent_strict target

theorem parentDepth_none (J : Jungle V) : parentDepth J none = 0 := by
  rw [parentDepth, parentChain]
  rfl

theorem parentDepth_some (J : Jungle V) (node : V) :
    parentDepth J (some node) = parentDepth J (J.parent node) + 1 := by
  change (parentChain J (some node)).length = (parentChain J (J.parent node)).length + 1
  rw [parentChain]
  rfl

theorem parentDepth_positive (J : Jungle V) (node : V) : 0 < parentDepth J (some node) := by
  rw [parentDepth_some]
  omega

/-- Every real OR virtual tree arc increases structural depth by exactly one. -/
theorem parentEdge_depth (J : Jungle V) {source target : Option V}
    (edge : parentEdge J.parent source target) :
    parentDepth J target = parentDepth J source + 1 := by
  obtain ⟨node, rfl, link⟩ := edge
  rw [parentDepth_some, link]

theorem realTreeEdge_depth (J : Jungle V) {source target : V}
    (edge : J.realTreeEdge source target) :
    parentDepth J (some target) = parentDepth J (some source) + 1 := by
  rw [parentDepth_some, edge]

theorem ancestor_depth_le (J : Jungle V) {ancestor target : V} (path : J.Anc ancestor target) :
    parentDepth J (some ancestor) ≤ parentDepth J (some target) := by
  induction path with
  | refl => exact Nat.le_refl _
  | tail _ edge ih =>
    have step := realTreeEdge_depth J edge
    omega

theorem proper_ancestor_depth_lt (J : Jungle V) {ancestor target : V}
    (path : J.Anc ancestor target) (different : ancestor ≠ target) :
    parentDepth J (some ancestor) < parentDepth J (some target) := by
  cases path with
  | refl => exact False.elim (different rfl)
  | tail history edge =>
    have before := ancestor_depth_le J history
    have step := realTreeEdge_depth J edge
    omega

/-- Maximum parent-arc depth of the actual finite registered jungle. -/
@[expose] def jungleDepth (J : Jungle V) : List V → Nat
  | [] => 0
  | node :: rest => max (parentDepth J (some node)) (jungleDepth J rest)

theorem parentDepth_le_jungleDepth (J : Jungle V) (vertices : List V) {node : V}
    (member : node ∈ vertices) : parentDepth J (some node) ≤ jungleDepth J vertices := by
  induction vertices with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons first rest ih =>
    rw [jungleDepth]
    rcases List.mem_cons.mp member with same | later
    · subst node
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)

theorem jungleDepth_le_of_bound (J : Jungle V) (vertices : List V) (bound : Nat)
    (all : ∀ node, node ∈ vertices → parentDepth J (some node) ≤ bound) :
    jungleDepth J vertices ≤ bound := by
  induction vertices with
  | nil => exact Nat.zero_le _
  | cons first rest ih =>
    rw [jungleDepth]
    exact Nat.max_le.mpr ⟨all first List.mem_cons_self,
      ih (fun node member => all node (List.mem_cons_of_mem first member))⟩

theorem jungleDepth_positive (J : Jungle V) (vertices : List V) {node : V}
    (member : node ∈ vertices) : 0 < jungleDepth J vertices :=
  Nat.lt_of_lt_of_le (parentDepth_positive J node) (parentDepth_le_jungleDepth J vertices member)

/-- Completeness of the vertex registry, not a wanted depth bound, derives d≤n. -/
theorem parentDepth_le_vertex_count (J : Jungle V) (vertices : List V)
    (registered : ∀ node, node ∈ vertices) (current : Option V) :
    parentDepth J current ≤ vertices.length := by
  exact (parentChain_nodup J current).length_le_of_subset (fun node _ => registered node)

theorem jungleDepth_le_vertex_count (J : Jungle V) (vertices : List V)
    (registered : ∀ node, node ∈ vertices) : jungleDepth J vertices ≤ vertices.length := by
  apply jungleDepth_le_of_bound
  intro node _
  exact parentDepth_le_vertex_count J vertices registered (some node)

end LNF
