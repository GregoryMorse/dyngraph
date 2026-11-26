module
public import CachedExpressionPrograms
public import CachedOperandBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

theorem cached_expression_intermediates_agree {Address : Type u} (expression : CachedIntExpr Address)
    (first second : Address → Int)
    (agrees : ∀ address, address ∈ expression.references → first address = second address) :
    expression.intermediates first = expression.intermediates second := by
  induction expression with
  | literal value => rfl
  | read address =>
    have same := agrees address (by simp only [CachedIntExpr.references, List.mem_singleton])
    simp only [CachedIntExpr.intermediates, same]
  | add left right ihLeft ihRight =>
    have leftRefs := fun address member => agrees address (List.mem_append_left _ member)
    have rightRefs := fun address member => agrees address (List.mem_append_right _ member)
    have leftValue := cached_expression_eval_agrees left first second leftRefs
    have rightValue := cached_expression_eval_agrees right first second rightRefs
    simp only [CachedIntExpr.intermediates, leftValue, rightValue, ihLeft leftRefs, ihRight rightRefs]
  | sub left right ihLeft ihRight =>
    have leftRefs := fun address member => agrees address (List.mem_append_left _ member)
    have rightRefs := fun address member => agrees address (List.mem_append_right _ member)
    have leftValue := cached_expression_eval_agrees left first second leftRefs
    have rightValue := cached_expression_eval_agrees right first second rightRefs
    simp only [CachedIntExpr.intermediates, leftValue, rightValue, ihLeft leftRefs, ihRight rightRefs]
  | mul left right ihLeft ihRight =>
    have leftRefs := fun address member => agrees address (List.mem_append_left _ member)
    have rightRefs := fun address member => agrees address (List.mem_append_right _ member)
    have leftValue := cached_expression_eval_agrees left first second leftRefs
    have rightValue := cached_expression_eval_agrees right first second rightRefs
    simp only [CachedIntExpr.intermediates, leftValue, rightValue, ihLeft leftRefs, ihRight rightRefs]

def cachedExecutionIntermediates {Address : Type u} [DecidableEq Address]
    (expression : Address → CachedIntExpr Address) : List Address → (Address → Int) → List Int
  | [], _ => []
  | target :: rest, values => (expression target).intermediates values ++
      cachedExecutionIntermediates expression rest (cachedStore values target ((expression target).eval values))

theorem cached_sorted_first_references_agree {Address : Type u}
    (domain : Address → Prop) (rank : Address → Nat) (expression : Address → CachedIntExpr Address)
    (meaning values : Address → Int) (target : Address) (rest : List Address)
    (sorted : (target :: rest).Pairwise (fun first second => rank first ≤ rank second))
    (dependencies : ∀ address, address ∈ (expression target).references → domain address ∧ rank address < rank target)
    (initial : ∀ address, domain address → address ∉ target :: rest → values address = meaning address) :
    ∀ address, address ∈ (expression target).references → values address = meaning address := by
  intro address reference
  obtain ⟨valid, earlier⟩ := dependencies address reference
  apply initial address valid
  intro member
  rcases List.mem_cons.mp member with same | later
  · subst address
    omega
  · have ordered := (List.pairwise_cons.mp sorted).1 address later
    omega

theorem cached_program_sorted_operand_bound {Address : Type u} [DecidableEq Address]
    (domain : Address → Prop) (rank : Address → Nat) (expression : Address → CachedIntExpr Address)
    (meaning : Address → Int) (cells : List Address) (values : Address → Int) (limit : Nat)
    (sorted : cells.Pairwise (fun first second => rank first ≤ rank second))
    (correct : ∀ target, target ∈ cells → (expression target).eval meaning = meaning target)
    (dependencies : ∀ target, target ∈ cells → ∀ address, address ∈ (expression target).references →
      domain address ∧ rank address < rank target)
    (semanticBound : ∀ target, target ∈ cells → CachedOperandsBounded (expression target) meaning limit)
    (initial : ∀ address, domain address → address ∉ cells → values address = meaning address) :
    ∀ value, value ∈ cachedExecutionIntermediates expression cells values → value.natAbs ≤ limit := by
  induction cells generalizing values with
  | nil => intro value member; cases member
  | cons target rest ih =>
    have agrees := cached_sorted_first_references_agree domain rank expression meaning values target rest sorted
      (dependencies target List.mem_cons_self) initial
    have evaluated := (cached_expression_eval_agrees (expression target) values meaning agrees).trans
      (correct target List.mem_cons_self)
    have observed := cached_expression_intermediates_agree (expression target) values meaning agrees
    have nextInitial : ∀ address, domain address → address ∉ rest →
        cachedStore values target ((expression target).eval values) address = meaning address := by
      intro address valid missing
      by_cases same : address = target
      · simp only [cachedStore, if_pos same, evaluated]
        exact congrArg meaning same.symm
      · rw [cachedStore, if_neg same]
        apply initial address valid
        simp only [List.mem_cons, not_or]
        exact ⟨same, missing⟩
    have tail := ih (cachedStore values target ((expression target).eval values)) (List.pairwise_cons.mp sorted).2
      (fun address member => correct address (List.mem_cons.mpr (Or.inr member)))
      (fun address member => dependencies address (List.mem_cons.mpr (Or.inr member)))
      (fun address member => semanticBound address (List.mem_cons.mpr (Or.inr member))) nextInitial
    intro value member
    rw [cachedExecutionIntermediates, List.mem_append] at member
    rcases member with head | later
    · rw [observed] at head
      exact semanticBound target List.mem_cons_self value head
    · exact tail value later

theorem cached_program_complete_operand_bound {Address : Type u} [DecidableEq Address]
    (domain : Address → Prop) (rank : Address → Nat) (expression : Address → CachedIntExpr Address)
    (meaning : Address → Int) (cells : List Address) (values : Address → Int) (limit : Nat)
    (members : ∀ address, address ∈ cells ↔ domain address)
    (sorted : cells.Pairwise (fun first second => rank first ≤ rank second))
    (correct : ∀ target, domain target → (expression target).eval meaning = meaning target)
    (dependencies : ∀ target, domain target → ∀ address, address ∈ (expression target).references →
      domain address ∧ rank address < rank target)
    (semanticBound : ∀ target, domain target → CachedOperandsBounded (expression target) meaning limit) :
    ∀ value, value ∈ cachedExecutionIntermediates expression cells values → value.natAbs ≤ limit := by
  apply cached_program_sorted_operand_bound domain rank expression meaning cells values limit sorted
    (fun address member => correct address ((members address).mp member))
    (fun address member => dependencies address ((members address).mp member))
    (fun address member => semanticBound address ((members address).mp member))
  intro address valid missing
  exact False.elim (missing ((members address).mpr valid))

end ReducibleFlow.Formal

