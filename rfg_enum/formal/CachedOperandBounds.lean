module
public import CachedArithmeticExpressions
public import IntegerMagnitudeBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

def CachedIntExpr.intermediates {Address : Type u} (values : Address → Int) : CachedIntExpr Address → List Int
  | .literal value => [value]
  | .read address => [values address]
  | .add first second => (first.eval values + second.eval values) ::
      (first.intermediates values ++ second.intermediates values)
  | .sub first second => (first.eval values - second.eval values) ::
      (first.intermediates values ++ second.intermediates values)
  | .mul first second => (first.eval values * second.eval values) ::
      (first.intermediates values ++ second.intermediates values)

def CachedOperandsBounded {Address : Type u} (expression : CachedIntExpr Address)
    (values : Address → Int) (limit : Nat) : Prop :=
  ∀ value, value ∈ expression.intermediates values → value.natAbs ≤ limit

theorem cached_eval_is_intermediate {Address : Type u} (expression : CachedIntExpr Address) (values : Address → Int) :
    expression.eval values ∈ expression.intermediates values := by
  cases expression <;> exact List.mem_cons_self

theorem cached_operands_value_bound {Address : Type u} (expression : CachedIntExpr Address)
    (values : Address → Int) (limit : Nat) (bounded : CachedOperandsBounded expression values limit) :
    (expression.eval values).natAbs ≤ limit := bounded _ (cached_eval_is_intermediate expression values)

theorem cached_operands_bound_mono {Address : Type u} (expression : CachedIntExpr Address)
    (values : Address → Int) (first second : Nat) (bounded : CachedOperandsBounded expression values first)
    (larger : first ≤ second) : CachedOperandsBounded expression values second :=
  fun value member => Nat.le_trans (bounded value member) larger

theorem cached_literal_operand_bound {Address : Type u} (values : Address → Int) (value : Int) (limit : Nat)
    (bounded : value.natAbs ≤ limit) : CachedOperandsBounded (.literal value) values limit := by
  intro other member
  have same : other = value := List.mem_singleton.mp member
  subst other
  exact bounded

theorem cached_read_operand_bound {Address : Type u} (values : Address → Int) (address : Address) (limit : Nat)
    (bounded : (values address).natAbs ≤ limit) : CachedOperandsBounded (.read address) values limit := by
  intro other member
  have same : other = values address := List.mem_singleton.mp member
  subst other
  exact bounded

theorem cached_add_operand_bound {Address : Type u} (values : Address → Int)
    (first second : CachedIntExpr Address) (firstLimit secondLimit : Nat)
    (firstBound : CachedOperandsBounded first values firstLimit)
    (secondBound : CachedOperandsBounded second values secondLimit) :
    CachedOperandsBounded (.add first second) values (firstLimit + secondLimit) := by
  intro value member
  simp only [CachedIntExpr.intermediates, List.mem_cons, List.mem_append] at member
  rcases member with same | member | member
  · subst value
    have triangle := Int.natAbs_add_le (first.eval values) (second.eval values)
    have left := cached_operands_value_bound first values firstLimit firstBound
    have right := cached_operands_value_bound second values secondLimit secondBound
    omega
  · exact Nat.le_trans (firstBound value member) (by omega)
  · exact Nat.le_trans (secondBound value member) (by omega)

theorem cached_sub_operand_bound {Address : Type u} (values : Address → Int)
    (first second : CachedIntExpr Address) (firstLimit secondLimit : Nat)
    (firstBound : CachedOperandsBounded first values firstLimit)
    (secondBound : CachedOperandsBounded second values secondLimit) :
    CachedOperandsBounded (.sub first second) values (firstLimit + secondLimit) := by
  intro value member
  simp only [CachedIntExpr.intermediates, List.mem_cons, List.mem_append] at member
  rcases member with same | member | member
  · subst value
    have triangle := Int.natAbs_sub_le (first.eval values) (second.eval values)
    have left := cached_operands_value_bound first values firstLimit firstBound
    have right := cached_operands_value_bound second values secondLimit secondBound
    omega
  · exact Nat.le_trans (firstBound value member) (by omega)
  · exact Nat.le_trans (secondBound value member) (by omega)

theorem cached_mul_operand_bound {Address : Type u} (values : Address → Int)
    (first second : CachedIntExpr Address) (firstLimit secondLimit : Nat)
    (firstBound : CachedOperandsBounded first values firstLimit)
    (secondBound : CachedOperandsBounded second values secondLimit)
    (firstPositive : 1 ≤ firstLimit) (secondPositive : 1 ≤ secondLimit) :
    CachedOperandsBounded (.mul first second) values (firstLimit * secondLimit) := by
  intro value member
  simp only [CachedIntExpr.intermediates, List.mem_cons, List.mem_append] at member
  rcases member with same | member | member
  · subst value
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (cached_operands_value_bound first values firstLimit firstBound)
      (cached_operands_value_bound second values secondLimit secondBound)
  · have larger : firstLimit ≤ firstLimit * secondLimit := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left firstLimit secondPositive
    exact Nat.le_trans (firstBound value member) larger
  · have larger : secondLimit ≤ firstLimit * secondLimit := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right secondLimit firstPositive
    exact Nat.le_trans (secondBound value member) larger

theorem cached_list_sum_operand_bound {Address : Type u} (values : Address → Int)
    (terms : List (CachedIntExpr Address)) (limit : Nat)
    (bounded : ∀ term, term ∈ terms → CachedOperandsBounded term values limit) :
    CachedOperandsBounded (cachedListSum terms) values (terms.length * limit) := by
  induction terms with
  | nil =>
    apply cached_literal_operand_bound
    simp only [Int.natAbs_zero, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons first rest ih =>
    have tail := ih (fun term member => bounded term (List.mem_cons.mpr (Or.inr member)))
    have sum := cached_add_operand_bound values first (cachedListSum rest) limit (rest.length * limit)
      (bounded first List.mem_cons_self) tail
    simpa only [cachedListSum, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm] using sum

theorem cached_prefix_sum_operand_bound {Address : Type u} (values : Address → Int)
    (n : Nat) (term : Nat → CachedIntExpr Address) (limit : Nat)
    (bounded : ∀ i, i < n → CachedOperandsBounded (term i) values limit) :
    CachedOperandsBounded (cachedPrefixSum n term) values (n * limit) := by
  have sum := cached_list_sum_operand_bound values ((finListing n).elements.map (fun i => term i.val)) limit (by
    intro expr member
    obtain ⟨i, _, same⟩ := List.mem_map.mp member
    exact same ▸ bounded i.val i.isLt)
  simpa only [List.length_map, fin_listing_length, cachedPrefixSum] using sum

end ReducibleFlow.Formal

