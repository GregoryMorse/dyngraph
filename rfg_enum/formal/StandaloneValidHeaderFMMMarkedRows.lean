module
public import StandaloneValidHeaderFMMMarkedShoot

@[expose] public section

/-! Actual _fmm_msk3 isolated-marked-source and marked-remainder sparse
branches. Retain zero guards, ordered items/dh/ro loops and original keys.
Whole recursive table/cache count correspondence remains separate. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderFMMMarkedKey := Nat × Nat × Nat × Nat
abbrev StandaloneValidHeaderFMMMarkedTable := FiniteWeightedTable StandaloneValidHeaderFMMMarkedKey

def standaloneValidHeaderFMMMarkedAdd (key : StandaloneValidHeaderFMMMarkedKey) (weight : Int)
    (table : StandaloneValidHeaderFMMMarkedTable) : StandaloneValidHeaderFMMMarkedTable :=
  if weight = 0 then table else weightedTableInsert (key, weight) table

theorem standalone_valid_header_fmm_marked_add_observation (key : StandaloneValidHeaderFMMMarkedKey)
    (weight : Int) (table : StandaloneValidHeaderFMMMarkedTable) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedAdd key weight table) observe =
      weightedTableObservation table observe + weight * observe key := by
  by_cases zero : weight = 0
  · simp only [standaloneValidHeaderFMMMarkedAdd, zero, ite_true, Int.zero_mul, Int.add_zero]
  · rw [standaloneValidHeaderFMMMarkedAdd, ite_eq_right zero, weighted_table_insert_observation]

def standaloneValidHeaderFMMMarkedIsolatedItem (n k i : Nat) (table : StandaloneValidHeaderFMMMarkedTable)
    (entry : (Nat × Nat) × Int) : StandaloneValidHeaderFMMMarkedTable :=
  standaloneValidHeaderFMMMarkedAdd (k, entry.1.2 + i, 0, 0)
    ((Binomial (n - 1) (k - 1) : Int) * (Binomial (k - 1) (i - 1) : Int) * entry.2 *
      standaloneEverywhereShoot (k - i) entry.1.1 (n - k - entry.1.1)) table

def standaloneValidHeaderFMMMarkedIsolatedRows (n k i : Nat) (child : StandaloneEverywhereDAGTable)
    (table : StandaloneValidHeaderFMMMarkedTable) : StandaloneValidHeaderFMMMarkedTable :=
  child.foldl (standaloneValidHeaderFMMMarkedIsolatedItem n k i) table

theorem standalone_valid_header_fmm_marked_isolated_rows_observation (n k i : Nat)
    (child : StandaloneEverywhereDAGTable) (table : StandaloneValidHeaderFMMMarkedTable)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedIsolatedRows n k i child table) observe =
      weightedTableObservation table observe + weightedTableObservation child (fun key =>
        (Binomial (n - 1) (k - 1) : Int) * (Binomial (k - 1) (i - 1) : Int) *
          standaloneEverywhereShoot (k - i) key.1 (n - k - key.1) * observe (k, key.2 + i, 0, 0)) := by
  induction child generalizing table with
  | nil => simp [standaloneValidHeaderFMMMarkedIsolatedRows, weightedTableObservation]
  | cons entry rest ih =>
    change weightedTableObservation (standaloneValidHeaderFMMMarkedIsolatedRows n k i rest
      (standaloneValidHeaderFMMMarkedIsolatedItem n k i table entry)) observe = _
    rw [ih]
    unfold standaloneValidHeaderFMMMarkedIsolatedItem
    rw [standalone_valid_header_fmm_marked_add_observation]
    simp only [weightedTableObservation, List.map_cons, List.sum_cons, Int.add_assoc,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem standalone_valid_header_fmm_marked_isolated_rows_native (n k i : Nat)
    (child : StandaloneEverywhereDAGTable) (counted : StandaloneEverywhereDAGCountModels (n - k) child)
    (table : StandaloneValidHeaderFMMMarkedTable) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedIsolatedRows n k i child table) observe =
      weightedTableObservation table observe + standaloneEverywhereDAGCountObservation (n - k) (fun key =>
        (Binomial (n - 1) (k - 1) : Int) * (Binomial (k - 1) (i - 1) : Int) *
          refinedShootingKernel (k - i) key.1 (n - k - key.1) * observe (k, key.2 + i, 0, 0)) := by
  rw [standalone_valid_header_fmm_marked_isolated_rows_observation, counted]
  simp only [standalone_everywhere_shoot_kernel]

def standaloneValidHeaderFMMMarkedRemainderTerm (n k i : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (dh ro : Nat) : Int :=
  let rsrc := entry.1.2.2.1 = 0
  let mcov := entry.1.1 - (if rsrc then 1 else 0)
  let free := n - k - entry.1.1 - (if rsrc then 0 else 1)
  (Binomial (n - 1) k : Int) * (Binomial k i : Int) * entry.2 *
    standaloneValidHeaderFMMMarkedShoot (k - i) mcov free dh ro

def standaloneValidHeaderFMMMarkedOnlyRows (n k i dh : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (indices : List Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) : StandaloneValidHeaderFMMMarkedTable :=
  indices.foldl (fun current ro => standaloneValidHeaderFMMMarkedAdd
    (k, entry.1.2.1 + i, entry.1.2.2.1 + dh, entry.1.2.2.2 + ro)
    (standaloneValidHeaderFMMMarkedRemainderTerm n k i entry dh ro) current) table

def standaloneValidHeaderFMMMarkedHitUpdates (n k i : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (indices : List Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) : StandaloneValidHeaderFMMMarkedTable :=
  indices.foldl (fun current dh => standaloneValidHeaderFMMMarkedOnlyRows n k i dh entry (List.range (dh + 1)) current) table

def standaloneValidHeaderFMMMarkedRemainderItem (n k i : Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) (entry : StandaloneValidHeaderFMMMarkedKey × Int) :
    StandaloneValidHeaderFMMMarkedTable :=
  let lower := if entry.1.2.2.1 = 0 then 1 else 0
  standaloneValidHeaderFMMMarkedHitUpdates n k i entry
    ((List.range (k - i + 1 - lower)).map (fun index => lower + index)) table

def standaloneValidHeaderFMMMarkedRemainderRows (n k i : Nat)
    (child table : StandaloneValidHeaderFMMMarkedTable) : StandaloneValidHeaderFMMMarkedTable :=
  child.foldl (standaloneValidHeaderFMMMarkedRemainderItem n k i) table

theorem standalone_valid_header_fmm_marked_only_rows_observation (n k i dh : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (indices : List Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedOnlyRows n k i dh entry indices table) observe =
      weightedTableObservation table observe + (indices.map (fun ro =>
        standaloneValidHeaderFMMMarkedRemainderTerm n k i entry dh ro *
          observe (k, entry.1.2.1 + i, entry.1.2.2.1 + dh, entry.1.2.2.2 + ro))).sum := by
  induction indices generalizing table with
  | nil => simp [standaloneValidHeaderFMMMarkedOnlyRows]
  | cons ro rest ih =>
    change weightedTableObservation (standaloneValidHeaderFMMMarkedOnlyRows n k i dh entry rest
      (standaloneValidHeaderFMMMarkedAdd _ _ table)) observe = _
    rw [ih, standalone_valid_header_fmm_marked_add_observation]
    simp only [List.map_cons, List.sum_cons, Int.add_assoc]

theorem standalone_valid_header_fmm_marked_hit_rows_observation (n k i : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (indices : List Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedHitUpdates n k i entry indices table) observe =
      weightedTableObservation table observe + (indices.map (fun dh =>
        ((List.range (dh + 1)).map (fun ro => standaloneValidHeaderFMMMarkedRemainderTerm n k i entry dh ro *
          observe (k, entry.1.2.1 + i, entry.1.2.2.1 + dh, entry.1.2.2.2 + ro))).sum)).sum := by
  induction indices generalizing table with
  | nil => simp [standaloneValidHeaderFMMMarkedHitUpdates]
  | cons dh rest ih =>
    change weightedTableObservation (standaloneValidHeaderFMMMarkedHitUpdates n k i entry rest
      (standaloneValidHeaderFMMMarkedOnlyRows n k i dh entry (List.range (dh + 1)) table)) observe = _
    rw [ih, standalone_valid_header_fmm_marked_only_rows_observation]
    simp only [List.map_cons, List.sum_cons, Int.add_assoc]

def standaloneValidHeaderFMMMarkedRemainderObservation (n k i : Nat)
    (key : StandaloneValidHeaderFMMMarkedKey) (observe : StandaloneValidHeaderFMMMarkedKey → Int) : Int :=
  (Binomial (n - 1) k : Int) * (Binomial k i : Int) *
    standaloneValidHeaderFMMMarkedHitRows (k - i) (key.1 - if key.2.2.1 = 0 then 1 else 0)
      (n - k - key.1 - if key.2.2.1 = 0 then 0 else 1) key.2.2.1
      (fun dh ro => observe (k, key.2.1 + i, key.2.2.1 + dh, key.2.2.2 + ro))

theorem standalone_valid_header_fmm_marked_remainder_item_observation (n k i : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (table : StandaloneValidHeaderFMMMarkedTable)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedRemainderItem n k i table entry) observe =
      weightedTableObservation table observe + entry.2 * standaloneValidHeaderFMMMarkedRemainderObservation n k i entry.1 observe := by
  unfold standaloneValidHeaderFMMMarkedRemainderItem
  rw [standalone_valid_header_fmm_marked_hit_rows_observation]
  unfold standaloneValidHeaderFMMMarkedRemainderObservation standaloneValidHeaderFMMMarkedHitRows
  apply congrArg (fun weight => weightedTableObservation table observe + weight)
  rw [← Int.mul_assoc, ← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro dh _
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ro _
  simp only [standaloneValidHeaderFMMMarkedRemainderTerm, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem standalone_valid_header_fmm_marked_remainder_rows_observation (n k i : Nat)
    (child table : StandaloneValidHeaderFMMMarkedTable) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedRemainderRows n k i child table) observe =
      weightedTableObservation table observe + weightedTableObservation child
        (fun key => standaloneValidHeaderFMMMarkedRemainderObservation n k i key observe) := by
  induction child generalizing table with
  | nil => simp [standaloneValidHeaderFMMMarkedRemainderRows, weightedTableObservation]
  | cons head rest ih =>
    change weightedTableObservation (standaloneValidHeaderFMMMarkedRemainderRows n k i rest
      (standaloneValidHeaderFMMMarkedRemainderItem n k i table head)) observe = _
    rw [ih, standalone_valid_header_fmm_marked_remainder_item_observation]
    simp only [weightedTableObservation, List.map_cons, List.sum_cons, Int.add_assoc]

def standaloneValidHeaderFMMMarkedRemainderNativeObservation (n k i : Nat)
    (key : StandaloneValidHeaderFMMMarkedKey) (observe : StandaloneValidHeaderFMMMarkedKey → Int) : Int :=
  (Binomial (n - 1) k : Int) * (Binomial k i : Int) *
    IntPrefixSum (k + 1) (fun dh => IntPrefixSum (k + 1) (fun ro =>
      (if key.2.2.1 = 0 → 0 < dh then markedShootingKernel (k - i)
        (key.1 - if key.2.2.1 = 0 then 1 else 0)
        ((n - k - 1) - (key.1 - if key.2.2.1 = 0 then 1 else 0)) dh ro else 0) *
      observe (k, key.2.1 + i, key.2.2.1 + dh, key.2.2.2 + ro)))

theorem standalone_valid_header_fmm_marked_remainder_cell_native (n k i : Nat)
    (key : StandaloneValidHeaderFMMMarkedKey)
    (positive : 0 < markedDAGSourceSinkTable (n - k) key.1 key.2.1 key.2.2.1 key.2.2.2)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedRemainderObservation n k i key observe =
      standaloneValidHeaderFMMMarkedRemainderNativeObservation n k i key observe := by
  have coordinates := standalone_valid_header_fmm_marked_remainder_coordinates
    (n - k) key.1 key.2.1 key.2.2.1 key.2.2.2 positive
  unfold standaloneValidHeaderFMMMarkedRemainderObservation
  rw [standalone_valid_header_fmm_marked_hit_loops_outer_bound (k - i) k _ _ _ (Nat.sub_le _ _), coordinates.1]
  rfl

theorem standalone_valid_header_fmm_marked_remainder_rows_native (n k i : Nat)
    (child table : StandaloneValidHeaderFMMMarkedTable)
    (positive : ∀ entry ∈ child, 0 < markedDAGSourceSinkTable (n - k)
      entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMarkedRemainderRows n k i child table) observe =
      weightedTableObservation table observe + weightedTableObservation child
        (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation n k i key observe) := by
  rw [standalone_valid_header_fmm_marked_remainder_rows_observation]
  apply congrArg (fun weight => weightedTableObservation table observe + weight)
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  dsimp only
  rw [standalone_valid_header_fmm_marked_remainder_cell_native n k i entry.1 (positive entry member) observe]

end ReducibleFlow.Formal

