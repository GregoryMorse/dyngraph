module
public import TerminalNestedConstruction
public import HamiltonianFactorial

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev FlatHubTerminal (V : Type u) (b : V) :=
  {E : Option V → Option V → Prop // TwoRootTerminal E none (some b) ∧ Acyclic (deleteVertex E none)}

noncomputable def flatHubTerminalListing (vertices : FiniteListing V) (b : V) :
    FiniteListing (FlatHubTerminal V b) :=
  let all := optionVertexListing vertices
  subtypeListing (relationListing all.elements all.complete) _

def orderedFanEnd (vertices : FiniteListing V) (b : V) (order : RootedCycleOrder vertices b) : V :=
  (b :: order.val).getLast (by simp)

def orderedFanPrefix (vertices : FiniteListing V) (b : V) (order : RootedCycleOrder vertices b) : List V :=
  (b :: order.val).dropLast

theorem ordered_fan_word (vertices : FiniteListing V) (b : V) (order : RootedCycleOrder vertices b) :
    orderedFanPrefix vertices b order ++ [orderedFanEnd vertices b order] = b :: order.val :=
  List.dropLast_concat_getLast (by simp)

theorem ordered_fan_head (vertices : FiniteListing V) (b : V) (order : RootedCycleOrder vertices b) :
    (orderedFanPrefix vertices b order).headD (orderedFanEnd vertices b order) = b := by
  have word := ordered_fan_word vertices b order
  have head := congrArg (fun word => word.headD b) word
  cases shape : orderedFanPrefix vertices b order with
  | nil => simpa only [shape, List.nil_append, List.headD_cons, List.headD_nil] using head
  | cons x rest => simpa only [shape, List.cons_append, List.headD_cons] using head

theorem ordered_fan_permutation (vertices : FiniteListing V) (b : V) (order : RootedCycleOrder vertices b) :
    (orderedFanPrefix vertices b order ++ [orderedFanEnd vertices b order]).Perm vertices.elements :=
  ordered_fan_word vertices b order ▸ order.property

theorem ordered_fan_path (vertices : FiniteListing V) (b : V) (order : RootedCycleOrder vertices b) :
    Path (wordRelation (orderedFanPrefix vertices b order) (orderedFanEnd vertices b order))
      b (orderedFanPrefix vertices b order) (orderedFanEnd vertices b order) := by
  have walk : Walk (wordRelation (orderedFanPrefix vertices b order) (orderedFanEnd vertices b order))
      ((orderedFanPrefix vertices b order).headD (orderedFanEnd vertices b order))
      (orderedFanPrefix vertices b order) (orderedFanEnd vertices b order) := by
    cases orderedFanPrefix vertices b order with
    | nil => exact .nil
    | cons x rest => exact word_relation_walk x rest _
  rw [ordered_fan_head] at walk
  exact walk_nodup_is_path walk ((ordered_fan_permutation vertices b order).symm.nodup vertices.nodup)

def orderedFanRelation (vertices : FiniteListing V) (b : V) (order : RootedCycleOrder vertices b) :
    Option V → Option V → Prop := fanRelation (orderedFanPrefix vertices b order) (orderedFanEnd vertices b order)

theorem ordered_fan_terminal (vertices : FiniteListing V) (b : V) (order : RootedCycleOrder vertices b) :
    TwoRootTerminal (orderedFanRelation vertices b order) none (some b) ∧
      Acyclic (deleteVertex (orderedFanRelation vertices b order) none) := by
  have permutation := ordered_fan_permutation vertices b order
  have nodup := permutation.symm.nodup vertices.nodup
  have fresh : orderedFanEnd vertices b order ∉ orderedFanPrefix vertices b order :=
    fun member => (List.nodup_append.mp nodup).2.2 _ member _ (by simp) rfl
  have terminal := fan_relation_terminal vertices permutation
  rw [ordered_fan_head] at terminal
  exact ⟨terminal, hub_root_deleted_acyclic
    (word_relation_fresh_end_acyclic (List.nodup_append.mp nodup).1 _ fresh) _ _⟩

def orderedFanGraph (vertices : FiniteListing V) (b : V) (order : RootedCycleOrder vertices b) :
    FlatHubTerminal V b := ⟨orderedFanRelation vertices b order, ordered_fan_terminal vertices b order⟩

theorem loopless_option_hub_eq {E : Option V → Option V → Prop} (loopless : Loopless E) :
    E = hubRelation (fun p q => E (some p) (some q)) (fun v => E none (some v)) (fun v => E (some v) none) := by
  funext p q
  cases p with
  | none =>
      cases q with
      | none => exact propext ⟨loopless none, False.elim⟩
      | some q => rfl
  | some p => cases q <;> rfl

theorem flat_hub_terminal_order (vertices : FiniteListing V) (b : V) (graph : FlatHubTerminal V b) :
    ∃ z xs, Path (fun p q => graph.val (some p) (some q)) b xs z ∧
      (xs ++ [z]).Perm vertices.elements ∧ graph.val = fanRelation xs z := by
  let old : V → V → Prop := fun p q => graph.val (some p) (some q)
  have acyclic : Acyclic old := by
    intro p q edge back
    exact graph.property.2 (some p) (some q) ⟨by simp, by simp, edge⟩
      (reach_map some (fun _ _ arc => ⟨by simp, by simp, arc⟩) back)
  have hub := loopless_option_hub_eq graph.property.1.loopless
  have terminal : TwoRootTerminal
      (hubRelation old (fun v => graph.val none (some v)) (fun v => graph.val (some v) none)) none (some b) :=
    hub ▸ graph.property.1
  obtain ⟨z, xs, path, order, edges⟩ := hub_terminal_fan_relation vertices acyclic terminal
  exact ⟨z, xs, path, order, hub.trans edges⟩

theorem spine_root_word {b z : V} {xs : List V} (head : b = xs.headD z) :
    b :: (xs ++ [z]).tail = xs ++ [z] := by
  cases xs with
  | nil =>
      simpa only [List.nil_append, List.headD_nil, List.tail_cons, List.tail_nil] using
        congrArg (fun v => [v]) head
  | cons x rest =>
      simpa only [List.cons_append, List.tail_cons, List.headD_cons] using
        congrArg (fun v => v :: (rest ++ [z])) head

theorem spine_tail_rooted_order (vertices : FiniteListing V) {b z : V} {xs : List V}
    (head : b = xs.headD z) (order : (xs ++ [z]).Perm vertices.elements) :
    (b :: (xs ++ [z]).tail).Perm vertices.elements :=
  (spine_root_word head).symm ▸ order

theorem ordered_fan_graph_surjective (vertices : FiniteListing V) (b : V) (graph : FlatHubTerminal V b) :
    ∃ order, orderedFanGraph vertices b order = graph := by
  obtain ⟨z, xs, path, permutation, edges⟩ := flat_hub_terminal_order vertices b graph
  have head := walk_start_headD (path_to_walk path)
  let order : RootedCycleOrder vertices b := ⟨(xs ++ [z]).tail, spine_tail_rooted_order vertices head permutation⟩
  have word : b :: order.val = xs ++ [z] := spine_root_word head
  have prefixEq : orderedFanPrefix vertices b order = xs := by
    simp only [orderedFanPrefix, word, List.dropLast_concat]
  have endEq : orderedFanEnd vertices b order = z := by
    simp only [orderedFanEnd, word]
    rw [List.getLast_append_of_ne_nil _ (by simp)]
    rfl
  refine ⟨order, Subtype.ext ?_⟩
  change fanRelation (orderedFanPrefix vertices b order) (orderedFanEnd vertices b order) = graph.val
  rw [prefixEq, endEq]
  exact edges.symm

theorem ordered_fan_graph_injective (vertices : FiniteListing V) (b : V)
    (first second : RootedCycleOrder vertices b) (same : orderedFanGraph vertices b first = orderedFanGraph vertices b second) :
    first = second := by
  have relation := congrArg Subtype.val same
  let E : V → V → Prop := wordRelation (orderedFanPrefix vertices b first) (orderedFanEnd vertices b first)
  have oldEqual : E = wordRelation (orderedFanPrefix vertices b second) (orderedFanEnd vertices b second) := by
    funext p q
    exact congrFun (congrFun relation (some p)) (some q)
  have permutation := ordered_fan_permutation vertices b first
  have nodup := permutation.symm.nodup vertices.nodup
  have fresh : orderedFanEnd vertices b first ∉ orderedFanPrefix vertices b first :=
    fun member => (List.nodup_append.mp nodup).2.2 _ member _ (by simp) rfl
  have firstPath := ordered_fan_path vertices b first
  have secondPath : Path E b (orderedFanPrefix vertices b second) (orderedFanEnd vertices b second) :=
    oldEqual.symm ▸ ordered_fan_path vertices b second
  obtain ⟨endSame, prefixSame⟩ := spanning_path_order_unique vertices
    (word_relation_fresh_end_acyclic (List.nodup_append.mp nodup).1 _ fresh)
    (fun _ _ _ left right => word_relation_outgoing_unique (List.nodup_append.mp nodup).1 left right)
    firstPath secondPath permutation (ordered_fan_permutation vertices b second)
  apply Subtype.ext
  have wordSame : b :: first.val = b :: second.val :=
    (ordered_fan_word vertices b first).symm.trans
      (((congrArg (fun xs => xs ++ [orderedFanEnd vertices b first]) prefixSame).trans
        (congrArg (fun z => orderedFanPrefix vertices b second ++ [z]) endSame)).trans
          (ordered_fan_word vertices b second))
  exact (List.cons.inj wordSame).2

theorem flat_terminal_fan_factorial (vertices : FiniteListing V) (b : V) :
    finiteCardinality ⟨flatHubTerminalListing vertices b⟩ = Factorial (vertices.elements.length - 1) := by
  classical
  let encode := fun graph : FlatHubTerminal V b => Classical.choose (ordered_fan_graph_surjective vertices b graph)
  have forward : ∀ graph, orderedFanGraph vertices b (encode graph) = graph :=
    fun graph => Classical.choose_spec (ordered_fan_graph_surjective vertices b graph)
  have backward : ∀ order, encode (orderedFanGraph vertices b order) = order := by
    intro order
    exact ordered_fan_graph_injective vertices b _ _ (forward _)
  have count := cardinality_bijection ⟨flatHubTerminalListing vertices b⟩
    ⟨rootedCycleOrderListing vertices b⟩ encode (orderedFanGraph vertices b) forward backward
  exact count.trans (rooted_cycle_order_factorial vertices b)

abbrev FlatTerminalGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // TwoRootTerminal E a b ∧ Acyclic (deleteVertex E a)}

noncomputable def flatTerminalGraphListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (FlatTerminalGraph V a b) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

theorem option_vertex_listing_length (vertices : FiniteListing V) :
    (optionVertexListing vertices).elements.length = 1 + vertices.elements.length := by
  let explicit : FiniteListing (Option V) :=
    ⟨none :: vertices.elements.map some,
      List.nodup_cons.mpr ⟨by simp,
        nodup_map_on vertices.nodup (fun _ _ _ _ same => Option.some.inj same)⟩,
      fun value => by
        cases value with
        | none => exact List.mem_cons_self
        | some v => exact List.mem_cons_of_mem none (List.mem_map.mpr ⟨v, vertices.complete v, rfl⟩)⟩
  have size := listing_length_independent (optionVertexListing vertices) explicit
  simp only [explicit, List.length_cons, List.length_map] at size
  omega

theorem split_root_complement_size (vertices : FiniteListing V) (a : V) :
    (subtypeListing vertices (fun v => v ≠ a)).elements.length = vertices.elements.length - 1 := by
  let old := subtypeListing vertices (fun v => v ≠ a)
  let labels := splitRootLabels a
  have count := bijection_listing_length vertices (optionVertexListing old)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have size := option_vertex_listing_length old
  change (subtypeListing vertices (fun v => v ≠ a)).elements.length = vertices.elements.length - 1
  change vertices.elements.length = (optionVertexListing old).elements.length at count
  change (optionVertexListing old).elements.length = 1 + (subtypeListing vertices (fun v => v ≠ a)).elements.length at size
  omega

noncomputable def flatTerminalForward (vertices : FiniteListing V) {a b : V} (away : b ≠ a)
    (graph : FlatTerminalGraph V a b) : FlatHubTerminal (RootComplement a) ⟨b, away⟩ := by
  let labels := splitRootLabels a
  let target := optionVertexListing (subtypeListing vertices (fun v => v ≠ a))
  let iso := transportedRelationIso labels graph.val
  have terminal := graph_iso_two_root_terminal target iso graph.property.1
  have flat := graph_iso_acyclic (iso.deleted a) graph.property.2
  refine ⟨transportedRelation labels graph.val, ?_, ?_⟩
  · simpa only [iso, transportedRelationIso, labels, split_root_at_mark,
      split_root_away_from_mark away] using terminal
  · simpa only [iso, transportedRelationIso, labels, split_root_at_mark] using flat

noncomputable def flatTerminalBackward (vertices : FiniteListing V) {a b : V} (away : b ≠ a)
    (graph : FlatHubTerminal (RootComplement a) ⟨b, away⟩) : FlatTerminalGraph V a b := by
  let labels := (splitRootLabels a).symm
  let iso := transportedRelationIso labels graph.val
  have terminal := graph_iso_two_root_terminal vertices iso graph.property.1
  have flat := graph_iso_acyclic (iso.deleted none) graph.property.2
  refine ⟨transportedRelation labels graph.val, ?_, ?_⟩
  · simpa only [iso, transportedRelationIso, labels, LabelIso.symm, splitRootLabels, splitRootBackward] using terminal
  · simpa only [iso, transportedRelationIso, labels, LabelIso.symm, splitRootLabels, splitRootBackward] using flat

theorem flat_terminal_graph_roundtrip (vertices : FiniteListing V) {a b : V} (away : b ≠ a)
    (graph : FlatTerminalGraph V a b) :
    flatTerminalBackward vertices away (flatTerminalForward vertices away graph) = graph := by
  apply Subtype.ext
  exact transported_relation_roundtrip (splitRootLabels a) graph.val

theorem flat_terminal_hub_roundtrip (vertices : FiniteListing V) {a b : V} (away : b ≠ a)
    (graph : FlatHubTerminal (RootComplement a) ⟨b, away⟩) :
    flatTerminalForward vertices away (flatTerminalBackward vertices away graph) = graph := by
  apply Subtype.ext
  exact transported_relation_roundtrip (splitRootLabels a).symm graph.val

/-- The flat contribution to the terminal enumeration counts actual
graphs on the original finite label type, with both marks prescribed. -/
theorem flat_terminal_graph_factorial (vertices : FiniteListing V) {a b : V} (away : b ≠ a) :
    finiteCardinality ⟨flatTerminalGraphListing vertices a b⟩ = Factorial (vertices.elements.length - 2) := by
  have count := cardinality_bijection ⟨flatTerminalGraphListing vertices a b⟩
    ⟨flatHubTerminalListing (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩⟩
    (flatTerminalForward vertices away) (flatTerminalBackward vertices away)
    (flat_terminal_graph_roundtrip vertices away) (flat_terminal_hub_roundtrip vertices away)
  rw [flat_terminal_fan_factorial, split_root_complement_size] at count
  have index : vertices.elements.length - 1 - 1 = vertices.elements.length - 2 := by omega
  exact count.trans (congrArg Factorial index)

end ReducibleFlow.Formal

