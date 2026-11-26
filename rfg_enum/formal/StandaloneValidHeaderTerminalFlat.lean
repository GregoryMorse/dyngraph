module
public import StandaloneValidHeaderTerminalCounters
public import TerminalMassCompiler

@[expose] public section

/-! The actual terminal's flat branch, with predecessor mass retained.
Its Counter class multiplicity is the number of original positions;
the count is the complete original labeled flat-terminal graph sum. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderCapacity (mass : Nat) : Nat := ((1 : Nat) <<< mass) - 1

def standaloneValidHeaderFanProduct (initial : Nat) (weights : List Nat) : Nat :=
  weights.foldl (fun factor mass => factor * standaloneValidHeaderCapacity mass) initial

theorem standalone_valid_header_fan_product (initial : Nat) (weights : List Nat) :
    standaloneValidHeaderFanProduct initial weights =
      initial * (weights.map standaloneValidHeaderCapacity).prod := by
  induction weights generalizing initial with
  | nil => simp only [standaloneValidHeaderFanProduct, List.foldl_nil,
      List.map_nil, List.prod_nil, Nat.mul_one]
  | cons mass weights ih =>
    change standaloneValidHeaderFanProduct (initial * standaloneValidHeaderCapacity mass) weights = _
    rw [ih, List.map_cons, List.prod_cons, Nat.mul_assoc]

def standaloneValidHeaderTerminalFlatFactor (a b : Nat) (ordinary : List Nat) : Nat :=
  standaloneValidHeaderFanProduct
    (standaloneValidHeaderCapacity a ^ (ordinary.length + 1) * standaloneValidHeaderCapacity b) ordinary

def standaloneValidHeaderTerminalFlatEntries (a b : Nat) (ordinary : List Nat) : FiniteWeightedTable Nat :=
  let flat := standaloneValidHeaderTerminalFlatFactor a b ordinary
  if ordinary = [] then [(b, (flat : Int))] else
    (standaloneValidHeaderMassCounter ordinary).map (fun parent =>
      (parent.fst, parent.snd * (Factorial (ordinary.length - 1) : Int) * (flat : Int)))

theorem standalone_valid_header_terminal_flat_observation (a b : Nat) (ordinary : List Nat)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderTerminalFlatEntries a b ordinary) observe =
      (standaloneValidHeaderTerminalFlatFactor a b ordinary : Int) *
        (if ordinary = [] then observe b else
          (Factorial (ordinary.length - 1) : Int) * (ordinary.map observe).sum) := by
  unfold standaloneValidHeaderTerminalFlatEntries
  by_cases empty : ordinary = []
  · rw [ite_eq_left empty, ite_eq_left empty]
    simp only [weightedTableObservation, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.add_zero]
  · rw [ite_eq_right empty, ite_eq_right empty]
    have terms : weightedTableObservation
        ((standaloneValidHeaderMassCounter ordinary).map (fun parent =>
          (parent.fst, parent.snd * (Factorial (ordinary.length - 1) : Int) *
            (standaloneValidHeaderTerminalFlatFactor a b ordinary : Int)))) observe =
        (standaloneValidHeaderTerminalFlatFactor a b ordinary : Int) *
          (Factorial (ordinary.length - 1) : Int) *
          weightedTableObservation (standaloneValidHeaderMassCounter ordinary) observe := by
      unfold weightedTableObservation
      rw [List.map_map, ← sum_map_mul_left_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro parent _
      simp only [Function.comp_def, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [terms, standalone_valid_header_mass_counter_observation, Int.mul_assoc]

def standaloneValidHeaderRootComplementLabels (V : Type) :
    LabelIso {v : Option V // v ≠ none} V where
  forward v := match v with
    | ⟨none, different⟩ => False.elim (different rfl)
    | ⟨some v, _⟩ => v
  backward v := ⟨some v, by simp⟩
  left_inverse v := by
    rcases v with ⟨v, different⟩
    cases v with
    | none => exact False.elim (different rfl)
    | some v => rfl
  right_inverse _ := rfl

theorem standalone_valid_header_map_erase {A B : Type} [DecidableEq A] [DecidableEq B]
    (labels : LabelIso A B) (word : List A) (root : A) :
    (word.erase root).map labels.forward = (word.map labels.forward).erase (labels.forward root) := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
    by_cases same : head = root
    · subst head
      simp only [List.erase_cons_head, List.map_cons]
    · have different : labels.forward head ≠ labels.forward root :=
        fun equal => same (label_iso_injective labels equal)
      simp only [List.erase_cons, beq_iff_eq, same, different, ite_false, List.map_cons, ih]

theorem standalone_valid_header_endpoint_relabel {A B : Type} [DecidableEq A] [DecidableEq B]
    (source : FiniteListing A) (target : FiniteListing B) (labels : LabelIso A B)
    (root : A) (left : A → Nat) (right : B → Nat)
    (observe : ∀ value, left value = right (labels.forward value)) :
    wordEndpointSum (source.elements.erase root) root left =
      wordEndpointSum (target.elements.erase (labels.forward root)) (labels.forward root) right := by
  have perm := (label_iso_listing_permutation source target labels).erase (labels.forward root)
  rw [← standalone_valid_header_map_erase] at perm
  have lengths := perm.length_eq
  rw [List.length_map] at lengths
  have weights : ((source.elements.erase root).map left).sum =
      ((target.elements.erase (labels.forward root)).map right).sum := by
    have same := permutation_sum_nat (perm.map right)
    rw [List.map_map] at same
    exact (congrArg List.sum (List.map_congr_left (fun value _ => observe value))).trans same
  by_cases empty : source.elements.erase root = []
  · have other : target.elements.erase (labels.forward root) = [] :=
      List.length_eq_zero_iff.mp (by rw [← lengths, empty]; rfl)
    rw [wordEndpointSum, wordEndpointSum, ite_eq_left empty, ite_eq_left other, observe]
  · have other : target.elements.erase (labels.forward root) ≠ [] := by
      intro zero
      exact empty (List.length_eq_zero_iff.mp (by rw [lengths, zero]; rfl))
    rw [wordEndpointSum, wordEndpointSum, ite_eq_right empty, ite_eq_right other, lengths, weights]

theorem standalone_valid_header_terminal_flat_native_formula (a b : Nat) (ordinary : List Nat)
    (observe : Nat → Nat) :
    ((flatTerminalGraphListing (twoMarkVertices (finListing ordinary.length)) none (some none)).elements.map
      (fun graph => graphMassWeight (twoMarkVertices (finListing ordinary.length))
        (fun v => 2 ^ twoMarkMass a b (fun i : Fin ordinary.length => ordinary[i.val]'i.isLt) v - 1) graph.val *
        observe (twoMarkMass a b (fun i : Fin ordinary.length => ordinary[i.val]'i.isLt)
          (terminalPredecessor (twoMarkVertices (finListing ordinary.length))
            ⟨graph.val, graph.property.1⟩)))).sum =
      standaloneValidHeaderTerminalFlatFactor a b ordinary *
        (if ordinary = [] then observe b else
          Factorial (ordinary.length - 1) * (ordinary.map observe).sum) := by
  classical
  let vertices := twoMarkVertices (finListing ordinary.length)
  let mass := twoMarkMass a b (fun i : Fin ordinary.length => ordinary[i.val]'i.isLt)
  let old := subtypeListing vertices (fun v => v ≠ none)
  let target := protectedBlockVertices (finListing ordinary.length)
  let labels := standaloneValidHeaderRootComplementLabels (Option (Fin ordinary.length))
  let root : {v : Option (Option (Fin ordinary.length)) // v ≠ none} := ⟨some none, by simp⟩
  have capacities := weighted_product_relabel old target labels
    (fun v => 2 ^ mass v.val - 1)
    (fun v => 2 ^ protectedMass b (fun i : Fin ordinary.length => ordinary[i.val]'i.isLt) v - 1) (by
      intro v
      rcases v with ⟨v, different⟩
      cases v with
      | none => exact False.elim (different rfl)
      | some v => rfl)
  have endpoint := @standalone_valid_header_endpoint_relabel _ _
    (fun x y => Classical.propDecidable (x = y))
    (fun x y => Classical.propDecidable (x = y)) old target labels root
    (fun v => observe (mass v.val))
    (fun v => observe (protectedMass b (fun i : Fin ordinary.length => ordinary[i.val]'i.isLt) v)) (by
      intro v
      rcases v with ⟨v, different⟩
      cases v with
      | none => exact False.elim (different rfl)
      | some v => rfl)
  have size : vertices.elements.length - 1 = ordinary.length + 1 := by
    simp only [vertices, twoMarkVertices, protectedBlockVertices, List.length_cons, List.length_map,
      fin_listing_length]
    omega
  rw [flat_terminal_observed_mass vertices (fun v => 2 ^ mass v - 1) (by simp)
    (fun v => observe (mass v))]
  rw [rooted_cycle_order_endpoint_sum old root (fun v => observe (mass v.val)),
    capacities, endpoint, size]
  simp only [target, protectedBlockVertices, List.map_cons, List.map_map, Function.comp_def,
    List.prod_cons, mass, twoMarkMass, root, protectedMass, labels, standaloneValidHeaderRootComplementLabels,
    List.erase_cons_head, wordEndpointSum, List.length_map]
  have values := indexed_mass_values ordinary
  have mapped (f : Nat → Nat) :
      ((finListing ordinary.length).elements.map (fun i => f (ordinary[i.val]'i.isLt))) = ordinary.map f := by
    have same := congrArg (fun word : List Nat => word.map f) values
    rw [List.map_map] at same
    exact same
  rw [mapped observe, mapped (fun value => 2 ^ value - 1), fin_listing_length,
    standaloneValidHeaderTerminalFlatFactor, standalone_valid_header_fan_product]
  simp only [standaloneValidHeaderCapacity, Nat.one_shiftLeft]
  have empty : (finListing ordinary.length).elements.map some = [] ↔ ordinary = [] := by
    rw [List.map_eq_nil_iff, ← List.length_eq_zero_iff, fin_listing_length, List.length_eq_zero_iff]
  have capacity : standaloneValidHeaderCapacity = (fun value => 2 ^ value - 1) := by
    funext value
    exact congrArg (fun shifted : Nat => shifted - 1) (Nat.one_shiftLeft value)
  rw [capacity]
  simp only [empty, Nat.mul_assoc]

theorem standalone_valid_header_terminal_flat_graph_observation (a b : Nat) (ordinary : List Nat)
    (observe : Nat → Nat) :
    weightedTableObservation (standaloneValidHeaderTerminalFlatEntries a b ordinary)
      (fun mass => (observe mass : Int)) =
      (((flatTerminalGraphListing (twoMarkVertices (finListing ordinary.length)) none (some none)).elements.map
        (fun graph => graphMassWeight (twoMarkVertices (finListing ordinary.length))
          (fun v => 2 ^ twoMarkMass a b (fun i : Fin ordinary.length => ordinary[i.val]'i.isLt) v - 1) graph.val *
          observe (twoMarkMass a b (fun i : Fin ordinary.length => ordinary[i.val]'i.isLt)
            (terminalPredecessor (twoMarkVertices (finListing ordinary.length))
              ⟨graph.val, graph.property.1⟩)))).sum : Nat) := by
  rw [standalone_valid_header_terminal_flat_native_formula,
    standalone_valid_header_terminal_flat_observation, Int.natCast_mul]
  by_cases empty : ordinary = []
  · rw [ite_eq_left empty, ite_eq_left empty]
  · rw [ite_eq_right empty, ite_eq_right empty, Int.natCast_mul, ← sum_map_nat_cast]

end ReducibleFlow.Formal

