module
public import StandaloneValidHeaderFMMMarkedRows

@[expose] public section

/-! The literal _fmm_msk3 outer k/i traversal and stateful child-query order.
The recursive callback premises remain explicit until the cache induction. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderFMMMarkedCountObservation (n : Nat)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) : Int :=
  IntPrefixSum (n + 1) (fun m => IntPrefixSum (n + 1) (fun l =>
    IntPrefixSum (n + 1) (fun d => IntPrefixSum (n + 1) (fun o =>
      markedDAGSourceSinkTable n m l d o * observe (m, l, d, o)))))

def StandaloneValidHeaderFMMMarkedCountModels (n : Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) : Prop :=
  (∀ observe, weightedTableObservation table observe =
    standaloneValidHeaderFMMMarkedCountObservation n observe) ∧
  ∀ entry ∈ table, 0 < markedDAGSourceSinkTable n entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2

def standaloneValidHeaderFMMMarkedSkip (n k i : Nat) : Prop :=
  (k < n ∧ i = k) ∨ (k = n ∧ i ≠ k)
@[instance_reducible] def standaloneValidHeaderFMMMarkedSkipDecidable (n k i : Nat) : Decidable (standaloneValidHeaderFMMMarkedSkip n k i) :=
  inferInstanceAs (Decidable ((k < n ∧ i = k) ∨ (k = n ∧ i ≠ k)))

attribute [instance] standaloneValidHeaderFMMMarkedSkipDecidable

def standaloneValidHeaderFMMMarkedStep {S : Type}
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k i : Nat) (current : StandaloneValidHeaderFMMMarkedTable × S) :
    StandaloneValidHeaderFMMMarkedTable × S :=
  if standaloneValidHeaderFMMMarkedSkip n k i then current else
    let isolated := if 1 ≤ i then
      let child := dag (n - k) current.2
      (standaloneValidHeaderFMMMarkedIsolatedRows n k i child.1 current.1, child.2)
      else current
    if k < n then
      let child := marked (n - k) isolated.2
      (standaloneValidHeaderFMMMarkedRemainderRows n k i child.1 isolated.1, child.2)
    else isolated

def standaloneValidHeaderFMMMarkedStepObservation (n k i : Nat)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) : Int :=
  if standaloneValidHeaderFMMMarkedSkip n k i then 0 else
    (if 1 ≤ i then standaloneEverywhereDAGCountObservation (n - k) (fun key =>
      (Binomial (n - 1) (k - 1) : Int) * (Binomial (k - 1) (i - 1) : Int) *
        refinedShootingKernel (k - i) key.1 (n - k - key.1) * observe (k, key.2 + i, 0, 0)) else 0) +
    (if k < n then standaloneValidHeaderFMMMarkedCountObservation (n - k)
      (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation n k i key observe) else 0)

def standaloneValidHeaderFMMMarkedInner {S : Type}
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k : Nat) (indices : List Nat) (current : StandaloneValidHeaderFMMMarkedTable × S) :
    StandaloneValidHeaderFMMMarkedTable × S :=
  indices.foldl (fun current i => standaloneValidHeaderFMMMarkedStep dag marked n k i current) current

def standaloneValidHeaderFMMMarkedTraversal {S : Type}
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n : Nat) (indices : List Nat) (current : StandaloneValidHeaderFMMMarkedTable × S) :
    StandaloneValidHeaderFMMMarkedTable × S :=
  indices.foldl (fun current k => standaloneValidHeaderFMMMarkedInner dag marked n k
    (List.range (k + 1)) current) current

def standaloneValidHeaderFMMMarkedFresh {S : Type}
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n : Nat) (state : S) : StandaloneValidHeaderFMMMarkedTable × S :=
  if n = 1 then ([((1, 1, 0, 0), 1)], state) else
    standaloneValidHeaderFMMMarkedTraversal dag marked n ((List.range n).map (fun k => k + 1)) ([], state)

theorem standalone_valid_header_fmm_marked_schedule_descent (n k i : Nat)
    (positive : 1 ≤ k) (bounded : k ≤ n) (index : i ≤ k)
    (retained : ¬ standaloneValidHeaderFMMMarkedSkip n k i) :
    n - k < n ∧ (k < n → 0 < n - k ∧ i < k) ∧ (k = n → i = k) := by
  unfold standaloneValidHeaderFMMMarkedSkip at retained
  omega

theorem standalone_valid_header_fmm_marked_step_native {S : Type} (valid : S → Prop)
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k i : Nat) (positive : 1 ≤ k) (bounded : k ≤ n)
    (dagModel : ∀ m < n, ∀ state, valid state →
      StandaloneEverywhereDAGCountModels m (dag m state).1 ∧ valid (dag m state).2)
    (markedModel : ∀ m < n, ∀ state, valid state →
      StandaloneValidHeaderFMMMarkedCountModels m (marked m state).1 ∧ valid (marked m state).2)
    (current : StandaloneValidHeaderFMMMarkedTable × S) (currentValid : valid current.2)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedStep dag marked n k i current).1 observe =
      weightedTableObservation current.1 observe + standaloneValidHeaderFMMMarkedStepObservation n k i observe ∧
    valid (standaloneValidHeaderFMMMarkedStep dag marked n k i current).2 := by
  have smaller : n - k < n := by omega
  by_cases skip : standaloneValidHeaderFMMMarkedSkip n k i
  · simp only [standaloneValidHeaderFMMMarkedStep, standaloneValidHeaderFMMMarkedStepObservation,
      ite_eq_left skip, Int.add_zero]
    exact ⟨True.intro, currentValid⟩
  · simp only [standaloneValidHeaderFMMMarkedStep, standaloneValidHeaderFMMMarkedStepObservation,
      ite_eq_right skip]
    by_cases isolated : 1 ≤ i
    · have child := dagModel (n - k) smaller current.2 currentValid
      simp only [ite_eq_left isolated]
      by_cases remainder : k < n
      · have rest := markedModel (n - k) smaller (dag (n - k) current.2).2 child.2
        simp only [ite_eq_left remainder]
        constructor
        · rw [standalone_valid_header_fmm_marked_remainder_rows_native n k i _ _ rest.1.2,
            rest.1.1, standalone_valid_header_fmm_marked_isolated_rows_native n k i _ child.1]
          exact Int.add_assoc _ _ _
        · exact rest.2
      · simp only [ite_eq_right remainder, Int.add_zero]
        exact ⟨standalone_valid_header_fmm_marked_isolated_rows_native n k i _ child.1 _ observe, child.2⟩
    · simp only [ite_eq_right isolated, Int.zero_add]
      by_cases remainder : k < n
      · have rest := markedModel (n - k) smaller current.2 currentValid
        simp only [ite_eq_left remainder]
        constructor
        · rw [standalone_valid_header_fmm_marked_remainder_rows_native n k i _ _ rest.1.2, rest.1.1]
        · exact rest.2
      · simp only [ite_eq_right remainder, Int.add_zero]
        exact ⟨True.intro, currentValid⟩

theorem standalone_valid_header_fmm_marked_inner_native {S : Type} (valid : S → Prop)
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k : Nat) (positive : 1 ≤ k) (bounded : k ≤ n)
    (dagModel : ∀ m < n, ∀ state, valid state →
      StandaloneEverywhereDAGCountModels m (dag m state).1 ∧ valid (dag m state).2)
    (markedModel : ∀ m < n, ∀ state, valid state →
      StandaloneValidHeaderFMMMarkedCountModels m (marked m state).1 ∧ valid (marked m state).2)
    (indices : List Nat) (current : StandaloneValidHeaderFMMMarkedTable × S)
    (currentValid : valid current.2) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedInner dag marked n k indices current).1 observe =
      weightedTableObservation current.1 observe +
        (indices.map (fun i => standaloneValidHeaderFMMMarkedStepObservation n k i observe)).sum ∧
    valid (standaloneValidHeaderFMMMarkedInner dag marked n k indices current).2 := by
  induction indices generalizing current with
  | nil =>
    simp only [standaloneValidHeaderFMMMarkedInner, List.foldl_nil, List.map_nil, List.sum_nil, Int.add_zero]
    exact ⟨True.intro, currentValid⟩
  | cons i rest ih =>
    have step := standalone_valid_header_fmm_marked_step_native valid dag marked n k i
      positive bounded dagModel markedModel current currentValid observe
    have tail := ih (standaloneValidHeaderFMMMarkedStep dag marked n k i current) step.2
    change _ = _ ∧ valid (standaloneValidHeaderFMMMarkedInner dag marked n k rest
      (standaloneValidHeaderFMMMarkedStep dag marked n k i current)).2
    constructor
    · change weightedTableObservation (standaloneValidHeaderFMMMarkedInner dag marked n k rest
        (standaloneValidHeaderFMMMarkedStep dag marked n k i current)).1 observe = _
      rw [tail.1, step.1]
      simp only [List.map_cons, List.sum_cons, Int.add_assoc]
    · exact tail.2

theorem standalone_valid_header_fmm_marked_traversal_native {S : Type} (valid : S → Prop)
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n : Nat)
    (dagModel : ∀ m < n, ∀ state, valid state →
      StandaloneEverywhereDAGCountModels m (dag m state).1 ∧ valid (dag m state).2)
    (markedModel : ∀ m < n, ∀ state, valid state →
      StandaloneValidHeaderFMMMarkedCountModels m (marked m state).1 ∧ valid (marked m state).2)
    (indices : List Nat) (bounds : ∀ k ∈ indices, 1 ≤ k ∧ k ≤ n)
    (current : StandaloneValidHeaderFMMMarkedTable × S) (currentValid : valid current.2)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedTraversal dag marked n indices current).1 observe =
      weightedTableObservation current.1 observe + (indices.map (fun k =>
        ((List.range (k + 1)).map (fun i => standaloneValidHeaderFMMMarkedStepObservation n k i observe)).sum)).sum ∧
    valid (standaloneValidHeaderFMMMarkedTraversal dag marked n indices current).2 := by
  induction indices generalizing current with
  | nil =>
    simp only [standaloneValidHeaderFMMMarkedTraversal, List.foldl_nil, List.map_nil, List.sum_nil, Int.add_zero]
    exact ⟨True.intro, currentValid⟩
  | cons k rest ih =>
    have bound := bounds k (by simp)
    have step := standalone_valid_header_fmm_marked_inner_native valid dag marked n k
      bound.1 bound.2 dagModel markedModel (List.range (k + 1)) current currentValid observe
    have tail := ih (fun j member => bounds j (List.mem_cons_of_mem k member))
      (standaloneValidHeaderFMMMarkedInner dag marked n k (List.range (k + 1)) current) step.2
    change _ = _ ∧ valid (standaloneValidHeaderFMMMarkedTraversal dag marked n rest
      (standaloneValidHeaderFMMMarkedInner dag marked n k (List.range (k + 1)) current)).2
    constructor
    · change weightedTableObservation (standaloneValidHeaderFMMMarkedTraversal dag marked n rest
        (standaloneValidHeaderFMMMarkedInner dag marked n k (List.range (k + 1)) current)).1 observe = _
      rw [tail.1, step.1]
      simp only [List.map_cons, List.sum_cons, Int.add_assoc]
    · exact tail.2

def standaloneValidHeaderFMMMarkedFreshObservation (n : Nat)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) : Int :=
  if n = 1 then observe (1, 1, 0, 0) else
    (((List.range n).map (fun k => k + 1)).map (fun k =>
      ((List.range (k + 1)).map (fun i => standaloneValidHeaderFMMMarkedStepObservation n k i observe)).sum)).sum

theorem standalone_valid_header_fmm_marked_fresh_native {S : Type} (valid : S → Prop)
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S) (n : Nat)
    (dagModel : ∀ m < n, ∀ state, valid state →
      StandaloneEverywhereDAGCountModels m (dag m state).1 ∧ valid (dag m state).2)
    (markedModel : ∀ m < n, ∀ state, valid state →
      StandaloneValidHeaderFMMMarkedCountModels m (marked m state).1 ∧ valid (marked m state).2)
    (state : S) (stateValid : valid state) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedFresh dag marked n state).1 observe =
      standaloneValidHeaderFMMMarkedFreshObservation n observe ∧
    valid (standaloneValidHeaderFMMMarkedFresh dag marked n state).2 := by
  by_cases one : n = 1
  · simp only [standaloneValidHeaderFMMMarkedFresh, standaloneValidHeaderFMMMarkedFreshObservation,
      ite_eq_left one, weightedTableObservation, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.one_mul, Int.add_zero]
    exact ⟨True.intro, stateValid⟩
  · simp only [standaloneValidHeaderFMMMarkedFresh, standaloneValidHeaderFMMMarkedFreshObservation,
      ite_eq_right one]
    have bounds : ∀ k ∈ (List.range n).map (fun k => k + 1), 1 ≤ k ∧ k ≤ n := by
      intro k member
      obtain ⟨j, present, rfl⟩ := List.mem_map.mp member
      have bound := List.mem_range.mp present
      omega
    have all := standalone_valid_header_fmm_marked_traversal_native valid dag marked n
      dagModel markedModel _ bounds ([], state) stateValid observe
    simpa only [weightedTableObservation, List.map_nil, List.sum_nil, Int.zero_add] using all

theorem standalone_valid_header_fmm_marked_fresh_zero {S : Type}
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S) (state : S) :
    standaloneValidHeaderFMMMarkedFresh dag marked 0 state = ([], state) := rfl

theorem standalone_valid_header_fmm_marked_fresh_one {S : Type}
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S) (state : S) :
    standaloneValidHeaderFMMMarkedFresh dag marked 1 state = ([((1, 1, 0, 0), 1)], state) := rfl

end ReducibleFlow.Formal

