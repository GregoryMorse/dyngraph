module
public import IntegerSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

inductive CachedIntExpr (Address : Type u) where
  | literal : Int → CachedIntExpr Address
  | read : Address → CachedIntExpr Address
  | add : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | sub : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | mul : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address

def CachedIntExpr.eval {Address : Type u} (values : Address → Int) : CachedIntExpr Address → Int
  | .literal value => value
  | .read address => values address
  | .add first second => first.eval values + second.eval values
  | .sub first second => first.eval values - second.eval values
  | .mul first second => first.eval values * second.eval values

def CachedIntExpr.operations {Address : Type u} : CachedIntExpr Address → Nat
  | .literal _ => 0
  | .read _ => 0
  | .add first second => first.operations + second.operations + 1
  | .sub first second => first.operations + second.operations + 1
  | .mul first second => first.operations + second.operations + 1

def CachedIntExpr.references {Address : Type u} : CachedIntExpr Address → List Address
  | .literal _ => []
  | .read address => [address]
  | .add first second => first.references ++ second.references
  | .sub first second => first.references ++ second.references
  | .mul first second => first.references ++ second.references

def cachedListSum {Address : Type u} : List (CachedIntExpr Address) → CachedIntExpr Address
  | [] => .literal 0
  | first :: rest => .add first (cachedListSum rest)

def cachedPrefixSum {Address : Type u} (n : Nat) (term : Nat → CachedIntExpr Address) : CachedIntExpr Address :=
  cachedListSum ((finListing n).elements.map (fun i => term i.val))

theorem cached_expression_eval_agrees {Address : Type u} (expr : CachedIntExpr Address)
    (first second : Address → Int) (agrees : ∀ address, address ∈ expr.references → first address = second address) :
    expr.eval first = expr.eval second := by
  induction expr with
  | literal value => rfl
  | read address => exact agrees address (by simp [CachedIntExpr.references])
  | add left right ihLeft ihRight =>
    have leftEq := ihLeft (fun address member => agrees address (List.mem_append_left _ member))
    have rightEq := ihRight (fun address member => agrees address (List.mem_append_right _ member))
    change left.eval first + right.eval first = left.eval second + right.eval second
    rw [leftEq, rightEq]
  | sub left right ihLeft ihRight =>
    have leftEq := ihLeft (fun address member => agrees address (List.mem_append_left _ member))
    have rightEq := ihRight (fun address member => agrees address (List.mem_append_right _ member))
    change left.eval first - right.eval first = left.eval second - right.eval second
    rw [leftEq, rightEq]
  | mul left right ihLeft ihRight =>
    have leftEq := ihLeft (fun address member => agrees address (List.mem_append_left _ member))
    have rightEq := ihRight (fun address member => agrees address (List.mem_append_right _ member))
    change left.eval first * right.eval first = left.eval second * right.eval second
    rw [leftEq, rightEq]

theorem cached_list_sum_eval {Address : Type u} (terms : List (CachedIntExpr Address)) (values : Address → Int) :
    (cachedListSum terms).eval values = (terms.map (CachedIntExpr.eval values)).sum := by
  induction terms with
  | nil => rfl
  | cons first rest ih => simp only [cachedListSum, CachedIntExpr.eval, List.map_cons, List.sum_cons, ih]

theorem cached_prefix_sum_eval {Address : Type u} (n : Nat) (term : Nat → CachedIntExpr Address)
    (values : Address → Int) :
    (cachedPrefixSum n term).eval values = IntPrefixSum n (fun i => (term i).eval values) := by
  rw [cachedPrefixSum, cached_list_sum_eval, List.map_map]
  rfl

theorem cached_list_sum_operations {Address : Type u} (terms : List (CachedIntExpr Address)) :
    (cachedListSum terms).operations = (terms.map CachedIntExpr.operations).sum + terms.length := by
  induction terms with
  | nil => rfl
  | cons first rest ih =>
    simp only [cachedListSum, CachedIntExpr.operations, List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

theorem cached_prefix_sum_operations {Address : Type u} (n : Nat) (term : Nat → CachedIntExpr Address) :
    (cachedPrefixSum n term).operations =
      (((finListing n).elements.map (fun i => (term i.val).operations)).sum) + n := by
  rw [cachedPrefixSum, cached_list_sum_operations, List.map_map, List.length_map, fin_listing_length]
  rfl

theorem cached_prefix_sum_constant_cost {Address : Type u} (n c : Nat) (term : Nat → CachedIntExpr Address)
    (cost : ∀ i, i < n → (term i).operations = c) :
    (cachedPrefixSum n term).operations = n * (c + 1) := by
  rw [cached_prefix_sum_operations]
  have terms := congrArg List.sum (List.map_congr_left
    (l := (finListing n).elements) (fun i _ => cost i.val i.isLt))
  rw [terms, sum_map_constant, fin_listing_length, Nat.mul_add, Nat.mul_one]

theorem cached_list_sum_reference {Address : Type u} (terms : List (CachedIntExpr Address)) (address : Address) :
    address ∈ (cachedListSum terms).references ↔ ∃ expr, expr ∈ terms ∧ address ∈ expr.references := by
  induction terms with
  | nil =>
    simp only [cachedListSum, CachedIntExpr.references, List.not_mem_nil, false_iff]
    rintro ⟨_, impossible, _⟩
    cases impossible
  | cons first rest ih =>
    simp only [cachedListSum, CachedIntExpr.references, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (member | ⟨expr, member, reference⟩)
      · exact ⟨first, Or.inl rfl, member⟩
      · exact ⟨expr, Or.inr member, reference⟩
    · rintro ⟨expr, same | member, reference⟩
      · subst expr; exact Or.inl reference
      · exact Or.inr ⟨expr, member, reference⟩

theorem cached_prefix_sum_reference {Address : Type u} (n : Nat) (term : Nat → CachedIntExpr Address) (address : Address) :
    address ∈ (cachedPrefixSum n term).references ↔ ∃ i, i < n ∧ address ∈ (term i).references := by
  rw [cachedPrefixSum, cached_list_sum_reference]
  constructor
  · rintro ⟨expr, member, reference⟩
    obtain ⟨i, _, same⟩ := List.mem_map.mp member
    exact ⟨i.val, i.isLt, same ▸ reference⟩
  · rintro ⟨i, bounded, reference⟩
    exact ⟨term i, List.mem_map.mpr ⟨⟨i, bounded⟩, (finListing n).complete _, rfl⟩, reference⟩

end ReducibleFlow.Formal

