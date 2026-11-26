module
public import StandaloneValidHeaderScalarMemo

@[expose] public section

/-! Ordered generator summation: each actual cached query runs before
its contribution, and its returned state supplies the next query. -/
namespace ReducibleFlow.Formal

universe u
def standaloneValidHeaderScalarTerms {State : Type u} (query : Nat → State → Int × State)
    (contribution : Nat → Int → Int) : List Nat → State → Int × State
  | [], state => (0, state)
  | k :: indices, state =>
    let first := query k state
    let term := contribution k first.fst
    let later := standaloneValidHeaderScalarTerms query contribution indices first.snd
    (term + later.fst, later.snd)

theorem standalone_valid_header_scalar_terms_models {State : Type u}
    (query : Nat → State → Int × State) (contribution : Nat → Int → Int)
    (value : Nat → Int) (model : State → Prop) (indices : List Nat)
    (callback : ∀ k ∈ indices, ∀ state, model state → (query k state).fst = value k ∧ model (query k state).snd)
    (state : State) (valid : model state) :
    (standaloneValidHeaderScalarTerms query contribution indices state).fst =
        (indices.map (fun k => contribution k (value k))).sum ∧
      model (standaloneValidHeaderScalarTerms query contribution indices state).snd := by
  induction indices generalizing state with
  | nil => exact ⟨rfl, valid⟩
  | cons k indices ih =>
    have first := callback k List.mem_cons_self state valid
    have later := ih (fun i member => callback i (List.mem_cons_of_mem k member)) _ first.2
    constructor
    · change contribution k (query k state).fst + (standaloneValidHeaderScalarTerms query contribution indices _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_scalar_terms_congr {State : Type u}
    (left right : Nat → State → Int × State) (contribution : Nat → Int → Int) (indices : List Nat)
    (same : ∀ k ∈ indices, ∀ state, left k state = right k state) (state : State) :
    standaloneValidHeaderScalarTerms left contribution indices state =
      standaloneValidHeaderScalarTerms right contribution indices state := by
  induction indices generalizing state with
  | nil => rfl
  | cons k indices ih =>
    simp only [standaloneValidHeaderScalarTerms, same k List.mem_cons_self state]
    rw [ih (fun i member => same i (List.mem_cons_of_mem k member))]

theorem standalone_valid_header_scalar_terms_preserves {State : Type u}
    (query : Nat → State → Int × State) (contribution : Nat → Int → Int) (indices : List Nat)
    (retains : State → State → Prop)
    (refl : ∀ state, retains state state)
    (trans : ∀ before middle after, retains before middle → retains middle after → retains before after)
    (step : ∀ k ∈ indices, ∀ state, retains state (query k state).snd) (state : State) :
    retains state (standaloneValidHeaderScalarTerms query contribution indices state).snd := by
  induction indices generalizing state with
  | nil => exact refl state
  | cons k indices ih =>
    have first := step k List.mem_cons_self state
    have later := ih (fun i member => step i (List.mem_cons_of_mem k member)) (query k state).snd
    exact trans state _ _ first later

end ReducibleFlow.Formal

