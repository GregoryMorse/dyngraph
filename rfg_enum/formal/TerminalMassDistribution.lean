module
public import TerminalDistributionRecurrence
public import NaturalCoefficientSupport
public import TwoProtectedSignedAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

/-- The manuscript's B distribution: the class is the predecessor's integer mass, so
different labels with equal mass are combined, not counted as distinct output states. -/
noncomputable def terminalPredecessorMassClass (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (p : Nat) : Nat :=
  ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
    if mass (terminalPredecessor vertices graph) = p then
      graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val else 0)).sum

theorem terminal_predecessor_mass_class_labels (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (p : Nat) :
    terminalPredecessorMassClass vertices mass a b p =
      (vertices.elements.map (fun v => if mass v = p then
        terminalPredecessorMass vertices (fun v => 2 ^ mass v - 1) a b v else 0)).sum := by
  have observed := terminal_predecessor_mass_weighted vertices (fun v => 2 ^ mass v - 1) a b
    (fun v => if mass v = p then 1 else 0)
  have graphTerms : terminalPredecessorMassClass vertices mass a b p =
      ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
        graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val *
          (if mass (terminalPredecessor vertices graph) = p then 1 else 0))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    by_cases same : mass (terminalPredecessor vertices graph) = p <;>
      simp only [same, if_true, if_false, Nat.mul_one, Nat.mul_zero]
  refine graphTerms.trans (observed.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  by_cases same : mass v = p <;> simp only [same, if_true, if_false, Nat.mul_one, Nat.mul_zero]

theorem terminal_mass_class_weighted (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (value : Nat → Nat) :
    ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
      graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val *
        value (mass (terminalPredecessor vertices graph)))).sum =
      ((uniqueTermKeys (vertices.elements.map mass)).map (fun p =>
        terminalPredecessorMassClass vertices mass a b p * value p)).sum := by
  exact supported_tag_grouping_nat (twoRootTerminalGraphListing vertices a b).elements
    (uniqueTermKeys (vertices.elements.map mass)) (unique_term_keys_nodup _)
    (fun graph => mass (terminalPredecessor vertices graph))
    (fun graph _ => (mem_unique_term_keys _).mpr
      (List.mem_map.mpr ⟨terminalPredecessor vertices graph, vertices.complete _, rfl⟩))
    (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val) value

theorem terminal_mass_class_total (vertices : FiniteListing V) (mass : V → Nat) (a b : V) :
    ((uniqueTermKeys (vertices.elements.map mass)).map (terminalPredecessorMassClass vertices mass a b)).sum =
      twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b := by
  have total := terminal_mass_class_weighted vertices mass a b (fun _ => 1)
  simp only [Nat.mul_one] at total
  exact total.symm

theorem terminal_mass_class_unsupported (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (p : Nat) (absent : p ∉ vertices.elements.map mass) :
    terminalPredecessorMassClass vertices mass a b p = 0 := by
  unfold terminalPredecessorMassClass
  have zero : ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
      if mass (terminalPredecessor vertices graph) = p then
        graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val else 0)) =
      (twoRootTerminalGraphListing vertices a b).elements.map (fun _ => (0 : Nat)) := by
    apply List.map_congr_left
    intro graph _
    exact if_neg (fun same => absent (List.mem_map.mpr
      ⟨terminalPredecessor vertices graph, vertices.complete _, same⟩))
  rw [zero]
  exact sum_map_constant _ 0 |>.trans (Nat.mul_zero _)

theorem terminal_mass_class_observed_recurrence (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (away : b ≠ a) (p : Nat) :
    terminalPredecessorMassClass vertices mass a b p =
      ((2 ^ mass a - 1) ^ (vertices.elements.length - 1) *
        ((subtypeListing vertices (fun v => v ≠ a)).elements.map (fun v => 2 ^ mass v.val - 1)).prod) *
        ((rootedCycleOrderListing (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩).elements.map
          (fun order => if mass (orderedFanEnd (subtypeListing vertices (fun v => v ≠ a)) ⟨b, away⟩ order).val = p
            then 1 else 0)).sum +
      ((terminalBlockListing vertices a b).elements.map (fun block =>
        terminalBlockObservedTerm vertices (fun v => 2 ^ mass v - 1) block
          (fun v => if mass v = p then 1 else 0))).sum := by
  have counted : terminalPredecessorMassClass vertices mass a b p =
      ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph =>
        graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val *
          (if mass (terminalPredecessor vertices graph) = p then 1 else 0))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    by_cases same : mass (terminalPredecessor vertices graph) = p <;>
      simp only [same, if_true, if_false, Nat.mul_one, Nat.mul_zero]
  exact counted.trans (two_root_terminal_observed_recurrence vertices (fun v => 2 ^ mass v - 1) away
    (fun v => if mass v = p then 1 else 0))

noncomputable def listTerminalPredecessorMassClass (a b : Nat) (ordinary : List Nat) (p : Nat) : Nat :=
  terminalPredecessorMassClass (twoMarkVertices (finListing ordinary.length))
    (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) none (some none) p

theorem list_terminal_mass_class_total (a b : Nat) (ordinary : List Nat) :
    ((uniqueTermKeys (a :: b :: ordinary)).map (listTerminalPredecessorMassClass a b ordinary)).sum =
      listTwoRootTerminalMass a b ordinary := by
  have total := terminal_mass_class_total (twoMarkVertices (finListing ordinary.length))
    (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) none (some none)
  have masses : (twoMarkVertices (finListing ordinary.length)).elements.map
      (twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)) = a :: b :: ordinary := by
    simp only [twoMarkVertices, protectedBlockVertices, List.map_cons, List.map_map,
      Function.comp_def, twoMarkMass, protectedMass]
    exact congrArg (List.cons a ∘ List.cons b) (indexed_mass_values ordinary)
  rw [masses] at total
  exact total

end ReducibleFlow.Formal

