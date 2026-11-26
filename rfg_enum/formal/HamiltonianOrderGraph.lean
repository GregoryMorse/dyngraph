module
public import HamiltonianOrders
public import PrueferWordSums

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def wordRelation : List V → V → V → V → Prop
  | [], _, _, _ => False
  | a :: rest, target, u, v =>
    (u = a ∧ v = rest.headD target) ∨ wordRelation rest target u v

theorem word_relation_source_mem {xs : List V} {target a b : V}
    (edge : wordRelation xs target a b) : a ∈ xs := by
  induction xs with
  | nil => exact False.elim edge
  | cons x rest ih =>
    rcases edge with head | tail
    · exact List.mem_cons.mpr (Or.inl head.1)
    · exact List.mem_cons.mpr (Or.inr (ih tail))

theorem word_relation_target_mem {xs : List V} {target a b : V}
    (edge : wordRelation xs target a b) : b ∈ xs.tail ++ [target] := by
  induction xs with
  | nil => exact False.elim edge
  | cons x rest ih =>
    rcases edge with head | tail
    · cases rest with
      | nil => exact List.mem_singleton.mpr head.2
      | cons y rest => exact List.mem_cons.mpr (Or.inl head.2)
    · have member := ih tail
      cases rest with
      | nil => exact False.elim tail
      | cons y rest => exact List.mem_cons.mpr (Or.inr member)

theorem word_relation_outgoing_unique {xs : List V} (nodup : xs.Nodup) {target a b c : V}
    (first : wordRelation xs target a b) (second : wordRelation xs target a c) : b = c := by
  induction xs with
  | nil => exact False.elim first
  | cons x rest ih =>
    obtain ⟨fresh, tailNodup⟩ := List.nodup_cons.mp nodup
    rcases first with head | tail <;> rcases second with otherHead | otherTail
    · exact head.2.trans otherHead.2.symm
    · exact False.elim (fresh (head.1 ▸ word_relation_source_mem otherTail))
    · exact False.elim (fresh (otherHead.1 ▸ word_relation_source_mem tail))
    · exact ih tailNodup tail otherTail

theorem word_relation_incoming_unique {xs : List V} {target a b c : V}
    (nodup : (xs.tail ++ [target]).Nodup)
    (first : wordRelation xs target a c) (second : wordRelation xs target b c) : a = b := by
  induction xs with
  | nil => exact False.elim first
  | cons x rest ih =>
    cases rest with
    | nil =>
      rcases first with head | tail
      · rcases second with otherHead | otherTail
        · exact head.1.trans otherHead.1.symm
        · exact False.elim otherTail
      · exact False.elim tail
    | cons y rest =>
      obtain ⟨fresh, tailNodup⟩ := List.nodup_cons.mp nodup
      rcases first with head | tail <;> rcases second with otherHead | otherTail
      · exact head.1.trans otherHead.1.symm
      · have targetEq : c = y := head.2
        exact False.elim (fresh (targetEq ▸ word_relation_target_mem otherTail))
      · have targetEq : c = y := otherHead.2
        exact False.elim (fresh (targetEq ▸ word_relation_target_mem tail))
      · exact ih tailNodup tail otherTail

theorem word_relation_fresh_end_loopless {xs : List V} (nodup : xs.Nodup)
    (target : V) (fresh : target ∉ xs) : Loopless (wordRelation xs target) := by
  induction xs with
  | nil => exact fun _ edge => edge
  | cons x rest ih =>
    obtain ⟨headFresh, tailNodup⟩ := List.nodup_cons.mp nodup
    intro a edge
    rcases edge with head | tail
    · cases rest with
      | nil => exact fresh (List.mem_singleton.mpr (head.2.symm.trans head.1))
      | cons y rest => exact headFresh (List.mem_cons.mpr (Or.inl (head.1.symm.trans head.2)))
    · exact ih tailNodup (fun member => fresh (List.mem_cons.mpr (Or.inr member))) a tail

theorem word_relation_walk (start : V) (rest : List V) (target : V) :
    Walk (wordRelation (start :: rest) target) start (start :: rest) target := by
  induction rest generalizing start with
  | nil => exact .cons (Or.inl ⟨rfl, rfl⟩) .nil
  | cons next rest ih =>
    exact .cons (Or.inl ⟨rfl, rfl⟩)
      (walk_mono (fun _ _ edge => Or.inr edge) (ih next))

theorem walk_start_headD {E : V → V → Prop} {a b : V} {xs : List V}
    (walk : Walk E a xs b) : a = xs.headD b := by cases walk <;> rfl

theorem word_relation_of_walk {E : V → V → Prop} {a b : V} {xs : List V}
    (walk : Walk E a xs b) : ∀ u v, wordRelation xs b u v → E u v := by
  induction walk with
  | nil => exact fun _ _ edge => False.elim edge
  | @cons a d b rest edge walk ih =>
    intro u v arc
    rcases arc with head | tail
    · have same : v = d := head.2.trans (walk_start_headD walk).symm
      exact head.1.symm ▸ same.symm ▸ edge
    · exact ih u v tail

def cycleOrderRelation (vertices : FiniteListing V) (root : V) (order : RootedCycleOrder vertices root) :
    V → V → Prop := wordRelation (root :: order.val) root

theorem cycle_order_relation_loopless (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (root : V) (order : RootedCycleOrder vertices root) : Loopless (cycleOrderRelation vertices root order) := by
  have nodup := order.property.symm.nodup vertices.nodup
  obtain ⟨rootFresh, tailNodup⟩ := List.nodup_cons.mp nodup
  cases same : order.val with
  | nil =>
    have length := rooted_cycle_order_length vertices root order
    rw [same] at length
    simp only [List.length_nil] at length
    omega
  | cons next rest =>
    intro a edge
    rcases edge with head | tail
    · have rootNext : root = order.val.headD root := head.1.symm.trans head.2
      rw [same] at rootNext
      apply rootFresh
      rw [same]
      exact List.mem_cons.mpr (Or.inl rootNext)
    · exact word_relation_fresh_end_loopless tailNodup root rootFresh a tail

theorem cycle_order_relation_cycle (vertices : FiniteListing V) (root : V)
    (order : RootedCycleOrder vertices root) :
    SimpleCycle (cycleOrderRelation vertices root order) root (root :: order.val) :=
  ⟨word_relation_walk root order.val root, by simp, order.property.symm.nodup vertices.nodup⟩

theorem cycle_order_relation_strong (vertices : FiniteListing V) (root : V)
    (order : RootedCycleOrder vertices root) : Strong (cycleOrderRelation vertices root order) := by
  intro a b
  exact reach_mono (fun _ _ edge => edge.2.2)
    (cycle_vertices_strong (cycle_order_relation_cycle vertices root order) a b
    (order.property.mem_iff.mpr (vertices.complete a))
    (order.property.mem_iff.mpr (vertices.complete b)))

theorem cycle_order_relation_predecessor (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (root : V) (order : RootedCycleOrder vertices root) (v : V) :
    ∃ p, UniquePredecessor (cycleOrderRelation vertices root order) p v := by
  let cycle := cycle_order_relation_cycle vertices root order
  obtain ⟨p, _, edge⟩ := closed_walk_incoming_edge cycle.walk cycle.nonempty
    (order.property.mem_iff.mpr (vertices.complete v))
  have nodup : (order.val ++ [root]).Nodup :=
    (List.perm_append_comm (l₁ := [root]) (l₂ := order.val)).nodup
      (order.property.symm.nodup vertices.nodup)
  refine ⟨p, edge, ?_, ?_⟩
  · intro same
    exact cycle_order_relation_loopless vertices size root order v (same ▸ edge)
  · intro a incoming
    exact Or.inl (word_relation_incoming_unique (xs := root :: order.val) (target := root) nodup incoming edge)

noncomputable def cycleOrderGraph (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (root : V) (order : RootedCycleOrder vertices root) : SelectedHeaderGraph V (fun _ => True) :=
  let graph : SelectedStrongGraph V (fun _ => True) :=
    ⟨cycleOrderRelation vertices root order, cycle_order_relation_loopless vertices size root order,
      cycle_order_relation_strong vertices root order, fun v _ => cycle_order_relation_predecessor vertices size root order v⟩
  ⟨graph, ⟨root, full_predecessor_every_header vertices graph.property.1 graph.property.2.1
    (graphPredecessors graph) root⟩⟩

theorem cycle_order_graph_order (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (root : V) (order : RootedCycleOrder vertices root) :
    selectedGraphCycleOrder vertices size root (cycleOrderGraph vertices size root order) = order :=
  full_predecessor_root_order_unique vertices size
    (cycle_order_relation_loopless vertices size root order) (cycle_order_relation_strong vertices root order)
    (graphPredecessors (cycleOrderGraph vertices size root order).val) root _ order
    (selected_graph_cycle_order_walk vertices size root (cycleOrderGraph vertices size root order))
    (word_relation_walk root order.val root)

theorem graph_cycle_order_graph (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (root : V) (graph : SelectedHeaderGraph V (fun _ => True)) :
    cycleOrderGraph vertices size root (selectedGraphCycleOrder vertices size root graph) = graph :=
  selected_graph_cycle_order_injective vertices size root _ graph (cycle_order_graph_order vertices size root _)

noncomputable def cycleOrderLabels (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (root : V) : LabelIso (SelectedHeaderGraph V (fun _ => True)) (RootedCycleOrder vertices root) :=
  ⟨selectedGraphCycleOrder vertices size root, cycleOrderGraph vertices size root,
    graph_cycle_order_graph vertices size root, cycle_order_graph_order vertices size root⟩

noncomputable def rootedCycleOrderListing (vertices : FiniteListing V) (root : V) :
    FiniteListing (RootedCycleOrder vertices root) :=
  let codes : FiniteListing {word : FixedLengthWord V (vertices.elements.length - 1) //
      (root :: word.val).Perm vertices.elements} :=
    subtypeListing (fixedLengthWordListing vertices (vertices.elements.length - 1)) _
  listingFromCover (codes.elements.map (fun code => ⟨code.val.val, code.property⟩)) (fun order =>
    List.mem_map.mpr ⟨⟨⟨order.val, rooted_cycle_order_length vertices root order⟩, order.property⟩,
      codes.complete _, rfl⟩)

/-- The graph cardinality is the actual number of linear orders of
the other vertices after a prescribed starting root. -/
theorem full_predecessor_cycle_order_count (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (root : V) :
    finiteCardinality ⟨selectedHeaderGraphListing vertices (fun _ => True)⟩ =
      finiteCardinality ⟨rootedCycleOrderListing vertices root⟩ :=
  cardinality_bijection _ _ (cycleOrderLabels vertices size root).forward
    (cycleOrderLabels vertices size root).backward (cycleOrderLabels vertices size root).left_inverse
    (cycleOrderLabels vertices size root).right_inverse

theorem all_selected_mass_rooted_orders (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (root : V) (capacity : V → Nat) :
    selectedPredecessorMass vertices capacity (fun _ => True) =
      finiteCardinality ⟨rootedCycleOrderListing vertices root⟩ *
        (vertices.elements.map capacity).prod := by
  rw [all_selected_mass_count vertices size, full_predecessor_cycle_order_count vertices size root]

end ReducibleFlow.Formal

