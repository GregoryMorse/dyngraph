module
public import CachedArithmeticExpressions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

def cachedStore {Address : Type u} [DecidableEq Address] (values : Address → Int)
    (target : Address) (value : Int) : Address → Int :=
  fun address => if address = target then value else values address

def executeCachedExpressions {Address : Type u} [DecidableEq Address]
    (expression : Address → CachedIntExpr Address) : List Address → (Address → Int) → (Address → Int)
  | [], values => values
  | target :: rest, values => executeCachedExpressions expression rest
      (cachedStore values target ((expression target).eval values))

def cachedProgramOperations {Address : Type u} (expression : Address → CachedIntExpr Address)
    (cells : List Address) : Nat := (cells.map (fun target => (expression target).operations)).sum

theorem cached_program_sorted_correct {Address : Type u} [DecidableEq Address]
    (domain : Address → Prop) (rank : Address → Nat) (expression : Address → CachedIntExpr Address)
    (meaning : Address → Int) (cells : List Address) (values : Address → Int)
    (bounded : ∀ target, target ∈ cells → domain target)
    (sorted : cells.Pairwise (fun first second => rank first ≤ rank second))
    (correct : ∀ target, target ∈ cells → (expression target).eval meaning = meaning target)
    (dependencies : ∀ target, target ∈ cells → ∀ address, address ∈ (expression target).references →
      domain address ∧ rank address < rank target)
    (initial : ∀ address, domain address → address ∉ cells → values address = meaning address) :
    ∀ address, domain address → executeCachedExpressions expression cells values address = meaning address := by
  induction cells generalizing values with
  | nil =>
    intro address valid
    exact initial address valid (by simp)
  | cons target rest ih =>
    obtain ⟨firstBefore, tailSorted⟩ := List.pairwise_cons.mp sorted
    have evaluated : (expression target).eval values = meaning target := by
      refine (cached_expression_eval_agrees (expression target) values meaning ?_).trans
        (correct target List.mem_cons_self)
      intro address reference
      obtain ⟨valid, earlier⟩ := dependencies target List.mem_cons_self address reference
      apply initial address valid
      intro member
      rcases List.mem_cons.mp member with same | later
      · subst address
        omega
      · have ordered := firstBefore address later
        omega
    apply ih (cachedStore values target ((expression target).eval values))
      (fun address member => bounded address (List.mem_cons.mpr (Or.inr member))) tailSorted
      (fun address member => correct address (List.mem_cons.mpr (Or.inr member)))
      (fun address member => dependencies address (List.mem_cons.mpr (Or.inr member)))
    intro address valid missing
    by_cases same : address = target
    · simp only [cachedStore, if_pos same, evaluated]
      exact congrArg meaning same.symm
    · rw [cachedStore, if_neg same]
      apply initial address valid
      simp only [List.mem_cons, not_or]
      exact ⟨same, missing⟩

theorem cached_program_complete_correct {Address : Type u} [DecidableEq Address]
    (domain : Address → Prop) (rank : Address → Nat) (expression : Address → CachedIntExpr Address)
    (meaning : Address → Int) (cells : List Address) (values : Address → Int)
    (members : ∀ address, address ∈ cells ↔ domain address)
    (sorted : cells.Pairwise (fun first second => rank first ≤ rank second))
    (correct : ∀ target, domain target → (expression target).eval meaning = meaning target)
    (dependencies : ∀ target, domain target → ∀ address, address ∈ (expression target).references →
      domain address ∧ rank address < rank target) :
    ∀ address, domain address → executeCachedExpressions expression cells values address = meaning address := by
  apply cached_program_sorted_correct domain rank expression meaning cells values
    (fun address member => (members address).mp member) sorted
    (fun address member => correct address ((members address).mp member))
    (fun address member => dependencies address ((members address).mp member))
  intro address valid missing
  exact False.elim (missing ((members address).mpr valid))

theorem cached_program_operations_cons {Address : Type u}
    (expression : Address → CachedIntExpr Address) (target : Address) (rest : List Address) :
    cachedProgramOperations expression (target :: rest) =
      (expression target).operations + cachedProgramOperations expression rest := by
  rfl

end ReducibleFlow.Formal

