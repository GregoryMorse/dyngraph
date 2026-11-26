module
public import HamiltonianStructure

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev RootedCycleOrder (vertices : FiniteListing V) (root : V) :=
  {order : List V // (root :: order).Perm vertices.elements}

theorem functional_walk_same_length {E : V → V → Prop}
    (functional : ∀ a b c, E a b → E a c → b = c)
    {a b : V} {first second : List V} (firstWalk : Walk E a first b)
    (secondWalk : Walk E a second b) (length : first.length = second.length) : first = second := by
  induction firstWalk generalizing second with
  | nil =>
    cases second with
    | nil => rfl
    | cons v rest => simp only [List.length_nil, List.length_cons] at length; omega
  | @cons a d b tail edge walk ih =>
    cases secondWalk with
    | nil => simp only [List.length_cons, List.length_nil] at length; omega
    | @cons _ e _ rest secondEdge secondTail =>
      have same := functional a d e edge secondEdge
      cases same
      exact congrArg (List.cons a) (ih secondTail (by
        simp only [List.length_cons] at length
        omega))

/-- Start the spanning cycle at a prescribed root. The order is the
remaining vertices, not a cyclic word modulo an assumed rotation rule. -/
theorem full_predecessor_root_order_exists (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    {E : V → V → Prop} (loopless : Loopless E) (strong : Strong E)
    (data : SelectedPredecessors E (fun _ => True)) (root : V) :
    ∃ order : RootedCycleOrder vertices root, Walk E root (root :: order.val) root := by
  obtain ⟨next, edge⟩ := finite_strong_outgoing vertices size strong root
  obtain ⟨xs, path⟩ := reach_has_path (strong next root)
  have walk : Walk E root (root :: xs) root := .cons edge (path_to_walk path)
  have rotated : (root :: xs).Perm (xs ++ [root]) :=
    List.perm_append_comm (l₁ := [root]) (l₂ := xs)
  have nodup : (root :: xs).Nodup := rotated.symm.nodup (path_vertices_nodup path)
  let cycle : SimpleCycle E root (root :: xs) := ⟨walk, by simp, nodup⟩
  have permutation : (root :: xs).Perm vertices.elements :=
    (List.perm_ext_iff_of_nodup nodup vertices.nodup).mpr (fun v =>
      ⟨fun _ => vertices.complete v, fun _ => full_predecessor_cycle_covers loopless strong data cycle v⟩)
  exact ⟨⟨xs, permutation⟩, walk⟩

theorem full_predecessor_root_order_unique (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    {E : V → V → Prop} (loopless : Loopless E) (strong : Strong E)
    (data : SelectedPredecessors E (fun _ => True)) (root : V)
    (first second : RootedCycleOrder vertices root)
    (firstWalk : Walk E root (root :: first.val) root)
    (secondWalk : Walk E root (root :: second.val) root) : first = second := by
  have length := first.property.length_eq.trans second.property.length_eq.symm
  have functional : ∀ a b c, E a b → E a c → b = c :=
    fun _ _ _ a b => full_predecessor_unique_outgoing vertices size loopless strong data a b
  have words := functional_walk_same_length functional firstWalk secondWalk length
  exact Subtype.ext (List.cons.inj words).2

noncomputable def selectedGraphCycleOrder (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (root : V) (graph : SelectedHeaderGraph V (fun _ => True)) : RootedCycleOrder vertices root :=
  Classical.choose (full_predecessor_root_order_exists vertices size graph.val.property.1
    graph.val.property.2.1 (graphPredecessors graph.val) root)

theorem selected_graph_cycle_order_walk (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (root : V) (graph : SelectedHeaderGraph V (fun _ => True)) :
    Walk graph.val.val root (root :: (selectedGraphCycleOrder vertices size root graph).val) root :=
  Classical.choose_spec (full_predecessor_root_order_exists vertices size graph.val.property.1
    graph.val.property.2.1 (graphPredecessors graph.val) root)

theorem rooted_cycle_order_length (vertices : FiniteListing V) (root : V) (order : RootedCycleOrder vertices root) :
    order.val.length = vertices.elements.length - 1 := by
  have size := order.property.length_eq
  simp only [List.length_cons] at size
  omega

theorem rooted_cycle_order_excludes_root (vertices : FiniteListing V) (root : V)
    (order : RootedCycleOrder vertices root) : root ∉ order.val :=
  (List.nodup_cons.mp (order.property.symm.nodup vertices.nodup)).1

theorem walks_same_word_start {E F : V → V → Prop} {a c b : V} {xs : List V}
    (first : Walk E a xs b) (second : Walk F c xs b) : a = c := by
  cases first <;> cases second <;> rfl

theorem walks_common_source_edge {E F : V → V → Prop} {a b v : V} {xs : List V}
    (first : Walk E a xs b) (second : Walk F a xs b) (member : v ∈ xs) :
    ∃ w, E v w ∧ F v w := by
  induction first with
  | nil => cases member
  | @cons a d b tail edge walk ih =>
    cases second with
    | @cons _ e _ _ otherEdge otherWalk =>
      have same := walks_same_word_start walk otherWalk
      cases same
      rcases List.mem_cons.mp member with atHead | inTail
      · exact ⟨d, atHead.symm ▸ edge, atHead.symm ▸ otherEdge⟩
      · exact ih otherWalk inTail

/-- A fixed-root spanning order determines every edge of an
all-selected graph. Thus the extraction map does not identify
different cycle graphs. -/
theorem selected_graph_cycle_order_injective (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (root : V)
    (first second : SelectedHeaderGraph V (fun _ => True))
    (same : selectedGraphCycleOrder vertices size root first =
      selectedGraphCycleOrder vertices size root second) : first = second := by
  have firstWalk := selected_graph_cycle_order_walk vertices size root first
  have secondWalk := selected_graph_cycle_order_walk vertices size root second
  rw [← same] at secondWalk
  have common : ∀ a, ∃ b, first.val.val a b ∧ second.val.val a b := fun a =>
    walks_common_source_edge firstWalk secondWalk
      ((selectedGraphCycleOrder vertices size root first).property.mem_iff.mpr (vertices.complete a))
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  apply propext
  obtain ⟨c, firstEdge, secondEdge⟩ := common a
  constructor
  · intro edge
    have equal := full_predecessor_unique_outgoing vertices size first.val.property.1
      first.val.property.2.1 (graphPredecessors first.val) edge firstEdge
    exact equal.symm ▸ secondEdge
  · intro edge
    have equal := full_predecessor_unique_outgoing vertices size second.val.property.1
      second.val.property.2.1 (graphPredecessors second.val) edge secondEdge
    exact equal.symm ▸ firstEdge

end ReducibleFlow.Formal

