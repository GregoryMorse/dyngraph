module
public import TerminalDistributionEvaluator

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

open Classical

noncomputable def listTerminalMassCompiler (a b : Nat) (ordinary : List Nat) : Nat :=
  let vertices := twoMarkVertices (finListing ordinary.length)
  let mass := twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)
  (vertices.elements.map (terminalPredecessorCompiler vertices (fun v => 2 ^ mass v - 1)
    none (some none))).sum

theorem list_terminal_mass_compiler_exact (a b : Nat) (ordinary : List Nat) :
    listTerminalMassCompiler a b ordinary = listTwoRootTerminalMass a b ordinary :=
  terminal_compiler_total_exact _ _ _ _

noncomputable def listTerminalMassClassCompiler (a b : Nat) (ordinary : List Nat) (p : Nat) : Nat :=
  let vertices := twoMarkVertices (finListing ordinary.length)
  let mass := twoMarkMass a b (fun i => ordinary[i.val]'i.isLt)
  (vertices.elements.map (fun v => if mass v = p then
    terminalPredecessorCompiler vertices (fun v => 2 ^ mass v - 1) none (some none) v else 0)).sum

theorem list_terminal_mass_class_compiler_exact (a b : Nat) (ordinary : List Nat) (p : Nat) :
    listTerminalMassClassCompiler a b ordinary p =
      listTerminalPredecessorMassClass a b ordinary p := by
  rw [listTerminalPredecessorMassClass, terminal_predecessor_mass_class_labels]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  by_cases same : twoMarkMass a b (fun i => ordinary[i.val]'i.isLt) v = p
  · simp only [same, if_true]
    exact terminal_predecessor_compiler_exact _ _ _ _ _
  · simp only [same, if_false]

theorem list_terminal_compiler_mass_classes_total (a b : Nat) (ordinary : List Nat) :
    ((uniqueTermKeys (a :: b :: ordinary)).map (listTerminalMassClassCompiler a b ordinary)).sum =
      listTerminalMassCompiler a b ordinary := by
  have values : (uniqueTermKeys (a :: b :: ordinary)).map (listTerminalMassClassCompiler a b ordinary) =
      (uniqueTermKeys (a :: b :: ordinary)).map (listTerminalPredecessorMassClass a b ordinary) :=
    List.map_congr_left (fun p _ => list_terminal_mass_class_compiler_exact a b ordinary p)
  rw [values, list_terminal_mass_class_total, list_terminal_mass_compiler_exact]

end ReducibleFlow.Formal

