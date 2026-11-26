module
public import InvariantBipartiteEdges
public import PrueferWordSums

@[expose] public section

/-! The literal unrestricted _cross/_graph_ci orbit exponents. Both
directed orientations between different cycles contribute independently. -/
namespace ReducibleFlow.Formal

def unrestrictedCycleCross (left right : List Nat) : Nat :=
  (left.map (fun a => (right.map (fun b => Nat.gcd a b)).sum)).sum

def unrestrictedCycleLowerCross : List Nat → Nat
  | [] => 0
  | a :: rest => (rest.map (fun b => Nat.gcd a b)).sum + unrestrictedCycleLowerCross rest

def unrestrictedGraphCycleExponent (loops : Bool) (parts : List Nat) : Nat :=
  2 * unrestrictedCycleLowerCross parts + parts.sum - (if loops then 0 else parts.length)

theorem unrestricted_cross_cons_right (left right : List Nat) (head : Nat) :
    unrestrictedCycleCross left (head :: right) =
      (left.map (fun a => Nat.gcd a head)).sum + unrestrictedCycleCross left right := by
  induction left with
  | nil => rfl
  | cons a left ih =>
    simp only [unrestrictedCycleCross, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem unrestricted_cross_self (parts : List Nat) :
    unrestrictedCycleCross parts parts = 2 * unrestrictedCycleLowerCross parts + parts.sum := by
  induction parts with
  | nil => rfl
  | cons a parts ih =>
    change Nat.gcd a a + (parts.map (fun b => Nat.gcd a b)).sum +
      unrestrictedCycleCross parts (a :: parts) = _
    rw [unrestricted_cross_cons_right, Nat.gcd_self]
    have symmetry : (parts.map (fun b => Nat.gcd b a)).sum = (parts.map (fun b => Nat.gcd a b)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      exact Nat.gcd_comm b a
    rw [symmetry, ih]
    change a + (parts.map (fun b => Nat.gcd a b)).sum +
      ((parts.map (fun b => Nat.gcd a b)).sum + (2 * unrestrictedCycleLowerCross parts + parts.sum)) =
        2 * ((parts.map (fun b => Nat.gcd a b)).sum + unrestrictedCycleLowerCross parts) + (a + parts.sum)
    omega

theorem unrestricted_cycle_positive_size (parts : List Nat) (positive : ∀ a, a ∈ parts → 0 < a) :
    parts.length ≤ parts.sum := by
  induction parts with
  | nil => simp
  | cons a parts ih =>
    have first := positive a (List.mem_cons_self)
    have tail := ih (fun b member => positive b (List.mem_cons_of_mem a member))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem unrestricted_graph_cycle_exponent_full (loops : Bool) (parts : List Nat) :
    unrestrictedGraphCycleExponent loops parts =
      unrestrictedCycleCross parts parts - (if loops then 0 else parts.length) := by
  rw [unrestricted_cross_self]
  rfl

theorem unrestricted_cycle_kernel_word {I : Type} (indices : FiniteListing I) (sizes : I → Nat) :
    CycleEdgeKernel indices indices sizes sizes =
      unrestrictedCycleCross (indices.elements.map sizes) (indices.elements.map sizes) := by
  unfold CycleEdgeKernel
  change ((indices.elements.flatMap (fun a => indices.elements.map (fun b => (a, b)))).map
    (fun pair => Nat.gcd (sizes pair.fst) (sizes pair.snd))).sum = _
  rw [flat_map_weight_sum]
  simp only [List.map_map, unrestrictedCycleCross, Function.comp_def]

end ReducibleFlow.Formal

