module
public import TerminalEverywhere
public import EverywhereEdgeBound
public import SigmaCounting
public import WeightedGrouping
public import ConeLabelCounting
public import ForestMassBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def incomingDegree (vertices : FiniteListing V) (E : V → V → Prop) (v : V) : Nat :=
  finiteCardinality ⟨incomingVertexListing vertices E v⟩

theorem directed_edge_number_sum_indegrees (vertices : FiniteListing V) (E : V → V → Prop) :
    directedEdgeNumber vertices E = (vertices.elements.map (incomingDegree vertices E)).sum := by
  let fibers := fun v => incomingVertexListing vertices E v
  have changed := cardinality_bijection ⟨edgeListing vertices E⟩ ⟨sigmaListing vertices fibers⟩
    (fun edge => (⟨edge.val.2, ⟨edge.val.1, edge.property⟩⟩ : Sigma (fun v => {p // E p v})))
    (fun pair => (⟨(pair.snd.val, pair.fst), pair.snd.property⟩ : DirectedEdge E))
    (fun _ => rfl) (fun _ => rfl)
  rw [cardinality_from_listing _ (edgeListing vertices E)] at changed
  exact changed.trans (cardinality_sigma vertices (fun v => ⟨fibers v⟩) _)

theorem at_least_two_predecessor_count (vertices : FiniteListing V) {E : V → V → Prop}
    {v : V} (two : AtLeastTwoPredecessors E v) : 2 ≤ incomingDegree vertices E v := by
  classical
  obtain ⟨p, q, pEdge, qEdge, different⟩ := two
  let f : Bool → {r // E r v} := fun tag => if tag then ⟨q, qEdge⟩ else ⟨p, pEdge⟩
  have injective : ∀ x y, f x = f y → x = y := by
    intro x y same
    cases x <;> cases y
    · rfl
    · exact False.elim (different (congrArg Subtype.val same))
    · exact False.elim (different (congrArg Subtype.val same).symm)
    · rfl
  have bound := cardinality_injection ⟨boolListing⟩ ⟨incomingVertexListing vertices E v⟩ f injective
  rw [cardinality_from_listing _ boolListing] at bound
  exact bound

theorem two_predecessors_small_count_exact (vertices : FiniteListing V) {E : V → V → Prop}
    {v : V} (two : AtLeastTwoPredecessors E v) (small : incomingDegree vertices E v ≤ 2) :
    ExactlyTwoPredecessors E v := by
  classical
  obtain ⟨p, q, pEdge, qEdge, different⟩ := two
  refine ⟨p, q, pEdge, qEdge, different, ?_⟩
  intro r edge
  by_cases atP : r = p
  · exact Or.inl atP
  by_cases atQ : r = q
  · exact Or.inr atQ
  let pp : {t // E t v} := ⟨p, pEdge⟩
  let qq : {t // E t v} := ⟨q, qEdge⟩
  let rr : {t // E t v} := ⟨r, edge⟩
  have pq : pp ≠ qq := fun same => different (congrArg Subtype.val same)
  have pr : pp ≠ rr := fun same => atP (congrArg Subtype.val same).symm
  have qr : qq ≠ rr := fun same => atQ (congrArg Subtype.val same).symm
  have nodup : [pp, qq, rr].Nodup := by simp [pq, pr, qr]
  have bound := nodup.length_le_of_subset
    (fun value _ => (incomingVertexListing vertices E v).complete value)
  have count := cardinality_from_listing ⟨incomingVertexListing vertices E v⟩
    (incomingVertexListing vertices E v)
  change incomingDegree vertices E v = _ at count
  simp only [List.length_cons, List.length_nil] at bound
  omega

theorem sum_saturation_pointwise (labels : List V) (lower upper : V → Nat)
    (pointwise : ∀ v, v ∈ labels → lower v ≤ upper v)
    (total : (labels.map upper).sum ≤ (labels.map lower).sum) :
    ∀ v, v ∈ labels → upper v = lower v := by
  induction labels with
  | nil => simp
  | cons a labels ih =>
      have atA := pointwise a (by simp)
      have tailBounds : ∀ v, v ∈ labels → lower v ≤ upper v :=
        fun v member => pointwise v (List.mem_cons_of_mem a member)
      have tailTotal := sum_map_weight_le labels lower upper tailBounds
      simp only [List.map_cons, List.sum_cons] at total
      have same : upper a = lower a := by omega
      have tailReverse : (labels.map upper).sum ≤ (labels.map lower).sum := by omega
      intro v member
      rcases List.mem_cons.mp member with head | tail
      · exact head ▸ same
      · exact ih tailBounds tailReverse v tail

noncomputable def terminalDegreeFloor (a b v : V) : Nat := by
  classical
  exact if v = a ∨ v = b then 1 else 2

theorem terminal_degree_floor_sum (vertices : FiniteListing V) {a b : V} (different : a ≠ b) :
    (vertices.elements.map (terminalDegreeFloor a b)).sum = 2 * (vertices.elements.length - 1) := by
  classical
  let first : V → Nat := fun v => if v = a then 1 else 0
  let second : V → Nat := fun v => if v = b then 1 else 0
  have localIdentity : ∀ v, terminalDegreeFloor a b v + first v + second v = 2 := by
    intro v
    by_cases atA : v = a <;> by_cases atB : v = b
    · exact False.elim (different (atA.symm.trans atB))
    · simp [terminalDegreeFloor, first, second, atA, different]
    · simp [terminalDegreeFloor, first, second, atB, Ne.symm different]
    · simp [terminalDegreeFloor, first, second, atA, atB]
  have sumIdentity := congrArg List.sum (List.map_congr_left
    (l := vertices.elements) (fun v _ => localIdentity v))
  rw [sum_map_add_weights, sum_map_add_weights,
    sum_map_single_weight vertices.nodup a (vertices.complete a) 1,
    sum_map_single_weight vertices.nodup b (vertices.complete b) 1,
    sum_map_constant] at sumIdentity
  omega

theorem two_root_terminal_exact_indegrees (vertices : FiniteListing V)
    {E : V → V → Prop} {a b : V} (terminal : TwoRootTerminal E a b) :
    ∀ v, incomingDegree vertices E v = terminalDegreeFloor a b v := by
  classical
  obtain ⟨first, second⟩ := two_root_terminal_mark_indegrees vertices terminal
  have lower : ∀ v, terminalDegreeFloor a b v ≤ incomingDegree vertices E v := by
    intro v
    by_cases atA : v = a
    · simpa [terminalDegreeFloor, incomingDegree, atA] using Nat.le_of_eq first.symm
    by_cases atB : v = b
    · simpa [terminalDegreeFloor, incomingDegree, atB] using Nat.le_of_eq second.symm
    simpa [terminalDegreeFloor, atA, atB] using
      at_least_two_predecessor_count vertices (terminal.ordinary v atA atB)
  have upper := everywhere_directed_edge_bound vertices terminal.strong terminal.loopless
    (two_root_terminal_every_header vertices terminal)
  rw [directed_edge_number_sum_indegrees, ← terminal_degree_floor_sum vertices terminal.distinct] at upper
  exact fun v => sum_saturation_pointwise vertices.elements _ _ (fun v _ => lower v) upper v
    (vertices.complete v)

theorem two_root_terminal_ordinary_indegree (vertices : FiniteListing V)
    {E : V → V → Prop} {a b v : V} (terminal : TwoRootTerminal E a b)
    (notFirst : v ≠ a) (notSecond : v ≠ b) : incomingDegree vertices E v = 2 := by
  simpa [terminalDegreeFloor, notFirst, notSecond] using
    two_root_terminal_exact_indegrees vertices terminal v

theorem two_root_terminal_ordinary_predecessors (vertices : FiniteListing V)
    {E : V → V → Prop} {a b v : V} (terminal : TwoRootTerminal E a b)
    (notFirst : v ≠ a) (notSecond : v ≠ b) : ExactlyTwoPredecessors E v :=
  two_predecessors_small_count_exact vertices (terminal.ordinary v notFirst notSecond)
    (Nat.le_of_eq (two_root_terminal_ordinary_indegree vertices terminal notFirst notSecond))

theorem two_root_terminal_exact_edge_number (vertices : FiniteListing V)
    {E : V → V → Prop} {a b : V} (terminal : TwoRootTerminal E a b) :
    directedEdgeNumber vertices E = 2 * (vertices.elements.length - 1) := by
  rw [directed_edge_number_sum_indegrees]
  rw [congrArg List.sum (List.map_congr_left
    (fun v _ => two_root_terminal_exact_indegrees vertices terminal v))]
  exact terminal_degree_floor_sum vertices terminal.distinct

end ReducibleFlow.Formal

