module
public import StandaloneValidHeaderTerminalEvaluator

@[expose] public section

/-! Exact transport of the ORIGINAL terminal predecessor mass classes.
Both root coordinates and the observed predecessor mass are retained;
only the ordinary mass word is sorted. This is the native inner operand
needed by the actual terminal's entry/subset count conversion. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

noncomputable def terminalMassGraphLabels {a b : V} {c d : W}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : labels.forward a = c) (second : labels.forward b = d) :
    LabelIso (TwoRootTerminalGraph V a b) (TwoRootTerminalGraph W c d) where
  forward := transportTwoRootTerminalGraph labels target first second
  backward := transportTwoRootTerminalGraph labels.symm source
    (label_iso_backward_root labels first) (label_iso_backward_root labels second)
  left_inverse := terminal_graph_transport_roundtrip labels source target first second
  right_inverse := fun graph => Subtype.ext (transported_relation_roundtrip labels.symm graph.val)

theorem terminal_mass_class_relabel {a b : V} {c d : W}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : labels.forward a = c) (second : labels.forward b = d)
    (leftMass : V → Nat) (rightMass : W → Nat)
    (masses : ∀ vertex, leftMass vertex = rightMass (labels.forward vertex)) (p : Nat) :
    terminalPredecessorMassClass source leftMass a b p =
      terminalPredecessorMassClass target rightMass c d p := by
  unfold terminalPredecessorMassClass
  apply weighted_sum_relabel _ _ (terminalMassGraphLabels source target labels first second)
  intro graph
  let other := transportTwoRootTerminalGraph labels target first second graph
  have predecessor := terminal_predecessor_graph_iso source target graph other
    (transportedRelationIso labels graph.val) first
  change labels.forward (terminalPredecessor source graph) = terminalPredecessor target other at predecessor
  have observed := masses (terminalPredecessor source graph)
  change leftMass (terminalPredecessor source graph) =
    rightMass (labels.forward (terminalPredecessor source graph)) at observed
  rw [predecessor] at observed
  have weight := graph_mass_relabel source target (transportedRelationIso labels graph.val)
    (fun vertex => 2 ^ leftMass vertex - 1)
    (fun vertex => 2 ^ rightMass vertex - 1) (fun vertex => by rw [masses vertex]; rfl)
  change (if leftMass (terminalPredecessor source graph) = p then _ else 0) =
    (if rightMass (terminalPredecessor target other) = p then _ else 0)
  rw [observed, weight]
  rfl

theorem two_mark_terminal_mass_class_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (a b : Nat) (leftMass : V → Nat) (rightMass : W → Nat)
    (masses : ∀ vertex, leftMass vertex = rightMass (labels.forward vertex)) (p : Nat) :
    terminalPredecessorMassClass (twoMarkVertices source) (twoMarkMass a b leftMass) none (some none) p =
      terminalPredecessorMassClass (twoMarkVertices target) (twoMarkMass a b rightMass) none (some none) p := by
  apply terminal_mass_class_relabel (twoMarkVertices source) (twoMarkVertices target)
    (twoMarkOptionLabels labels) rfl rfl
  intro vertex
  cases vertex with
  | none => rfl
  | some vertex => cases vertex with
    | none => rfl
    | some vertex => exact masses vertex

theorem terminal_mass_class_list_state (vertices : FiniteListing V) (mass : V → Nat)
    (a b p : Nat) :
    terminalPredecessorMassClass (twoMarkVertices vertices) (twoMarkMass a b mass) none (some none) p =
      listTerminalPredecessorMassClass a b (vertices.elements.map mass) p := by
  apply two_mark_terminal_mass_class_relabel vertices
    (finListing (vertices.elements.map mass).length) (listingMassLabels vertices mass) a b
  intro vertex
  have weight := listing_mass_backward_weight vertices mass ((listingMassLabels vertices mass).forward vertex)
  rw [(listingMassLabels vertices mass).left_inverse vertex] at weight
  exact weight.symm

theorem terminal_mass_class_sorted_state (vertices : FiniteListing V) (mass : V → Nat)
    (a b p : Nat) :
    terminalPredecessorMassClass (twoMarkVertices vertices) (twoMarkMass a b mass) none (some none) p =
      listTerminalPredecessorMassClass a b (sortedMassList (vertices.elements.map mass)) p := by
  have reorder := two_mark_terminal_mass_class_relabel vertices (sortedMassVertexListing vertices mass)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ a b mass mass (fun _ => rfl) p
  exact reorder.trans ((terminal_mass_class_list_state (sortedMassVertexListing vertices mass) mass a b p).trans
    (congrArg (fun word => listTerminalPredecessorMassClass a b word p) (sorted_vertex_masses vertices mass)))

theorem arbitrary_terminal_mass_class_sorted_state (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) (p : Nat) :
    terminalPredecessorMassClass vertices mass a b p =
      listTerminalPredecessorMassClass (mass a) (mass b)
        (sortedMassList ((ordinaryTwoMarkListing vertices a b).elements.map (fun vertex => mass vertex.val))) p := by
  classical
  have first : (twoMarkLabels a b different).forward a = none := by simp [twoMarkLabels, twoMarkForward]
  have second : (twoMarkLabels a b different).forward b = some none := by
    simp [twoMarkLabels, twoMarkForward, Ne.symm different]
  have moved := terminal_mass_class_relabel vertices (twoMarkVertices (ordinaryTwoMarkListing vertices a b))
    (twoMarkLabels a b different) first second mass
    (twoMarkMass (mass a) (mass b) (fun vertex => mass vertex.val)) (by
      intro vertex
      by_cases atFirst : vertex = a
      · subst vertex
        simp [twoMarkLabels, twoMarkForward, twoMarkMass, protectedMass]
      · by_cases atSecond : vertex = b
        · subst vertex
          simp [twoMarkLabels, twoMarkForward, twoMarkMass, protectedMass, atFirst]
        · simp [twoMarkLabels, twoMarkForward, twoMarkMass, protectedMass, atFirst, atSecond]) p
  exact moved.trans (terminal_mass_class_sorted_state
    (ordinaryTwoMarkListing vertices a b) (fun vertex => mass vertex.val) (mass a) (mass b) p)

end ReducibleFlow.Formal

