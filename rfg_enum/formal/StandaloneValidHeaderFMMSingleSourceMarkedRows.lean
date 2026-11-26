module
public import StandaloneValidHeaderFMMIsCoreShapes
public import MarkedSingleSourceArithmetic

@[expose] public section

/-! Literal _fmm_ssmsk3 sparse source-degree loops, including source hit and
source-only-return flags. Whole count/kernel and sm3 memo joins remain separate. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderFMMSingleSourceMarkedKey := Nat × Nat × Nat × Bool × Nat × Bool
abbrev StandaloneValidHeaderFMMSingleSourceMarkedTable := FiniteWeightedTable StandaloneValidHeaderFMMSingleSourceMarkedKey

def standaloneValidHeaderFMMSingleSourceMarkedAdd (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) (weight : Int)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) : StandaloneValidHeaderFMMSingleSourceMarkedTable :=
  if weight = 0 then table else weightedTableInsert (key,weight) table

theorem standalone_valid_header_fmm_single_source_marked_add_observation
    (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) (weight : Int)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSingleSourceMarkedAdd key weight table) observe =
      weightedTableObservation table observe + weight * observe key := by
  unfold standaloneValidHeaderFMMSingleSourceMarkedAdd
  by_cases zero : weight = 0
  · rw [ite_eq_left zero, zero, Int.zero_mul, Int.add_zero]
  · rw [ite_eq_right zero, weighted_table_insert_observation]

def standaloneValidHeaderFMMSingleSourceMarkedDegree (n : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (sourceHit : Bool) (d : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) :
    StandaloneValidHeaderFMMSingleSourceMarkedTable :=
  if entry.1.2.2.1 = 0 then
    standaloneValidHeaderFMMSingleSourceMarkedAdd
      (d,entry.1.2.1,0,true,entry.1.2.2.2,decide (d = 1))
      (entry.2 * (Binomial (n - 1 - entry.1.1) (d - entry.1.1) : Int)) table
  else
    standaloneValidHeaderFMMSingleSourceMarkedAdd
      (d,entry.1.2.1,entry.1.2.2.1,sourceHit,entry.1.2.2.2,false)
      (entry.2 * (Binomial (n - 2 - entry.1.1) (d - entry.1.1 - bitValue sourceHit) : Int)) table

def standaloneValidHeaderFMMSingleSourceMarkedDegrees (n : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (sourceHit : Bool) (degrees : List Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) :
    StandaloneValidHeaderFMMSingleSourceMarkedTable :=
  degrees.foldl (fun current d => standaloneValidHeaderFMMSingleSourceMarkedDegree n entry sourceHit d current) table

def standaloneValidHeaderFMMSingleSourceMarkedItem (n : Nat)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (entry : StandaloneValidHeaderFMMMarkedKey × Int) :
    StandaloneValidHeaderFMMSingleSourceMarkedTable :=
  if entry.1.2.2.1 = 0 then
    standaloneValidHeaderFMMSingleSourceMarkedDegrees n entry true
      ((List.range (n - entry.1.1)).map (fun i => entry.1.1 + i)) table
  else
    [false,true].foldl (fun current sourceHit =>
      standaloneValidHeaderFMMSingleSourceMarkedDegrees n entry sourceHit
        ((List.range (n - (entry.1.1 + bitValue sourceHit))).map (fun i => entry.1.1 + bitValue sourceHit + i)) current) table

-- The child is the original FOUR-coordinate m3 table, never a sm3 table.
def standaloneValidHeaderFMMSingleSourceMarkedProduce (n : Nat) (child : StandaloneValidHeaderFMMMarkedTable)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) : StandaloneValidHeaderFMMSingleSourceMarkedTable :=
  child.foldl (standaloneValidHeaderFMMSingleSourceMarkedItem n) table

def standaloneValidHeaderFMMSingleSourceMarkedDegreeWeight (n : Nat) (key : StandaloneValidHeaderFMMMarkedKey)
    (sourceHit : Bool) (d : Nat) (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) : Int :=
  if key.2.2.1 = 0 then
    (Binomial (n - 1 - key.1) (d - key.1) : Int) * observe (d,key.2.1,0,true,key.2.2.2,decide (d = 1))
  else
    (Binomial (n - 2 - key.1) (d - key.1 - bitValue sourceHit) : Int) *
      observe (d,key.2.1,key.2.2.1,sourceHit,key.2.2.2,false)

def standaloneValidHeaderFMMSingleSourceMarkedRowWeight (n : Nat) (key : StandaloneValidHeaderFMMMarkedKey)
    (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) : Int :=
  if key.2.2.1 = 0 then
    (((List.range (n - key.1)).map (fun i => key.1 + i)).map
      (fun d => standaloneValidHeaderFMMSingleSourceMarkedDegreeWeight n key true d observe)).sum
  else
    ([false,true].map (fun sourceHit =>
      (((List.range (n - (key.1 + bitValue sourceHit))).map (fun i => key.1 + bitValue sourceHit + i)).map
        (fun d => standaloneValidHeaderFMMSingleSourceMarkedDegreeWeight n key sourceHit d observe)).sum)).sum

public theorem sm3DegreeObservation (n : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (sourceHit : Bool) (d : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSingleSourceMarkedDegree n entry sourceHit d table) observe =
      weightedTableObservation table observe + entry.2 * standaloneValidHeaderFMMSingleSourceMarkedDegreeWeight n entry.1 sourceHit d observe := by
  unfold standaloneValidHeaderFMMSingleSourceMarkedDegree standaloneValidHeaderFMMSingleSourceMarkedDegreeWeight
  by_cases zero : entry.1.2.2.1 = 0
  · rw [ite_eq_left zero, ite_eq_left zero, standalone_valid_header_fmm_single_source_marked_add_observation]
    simp only [Int.mul_assoc]
  · rw [ite_eq_right zero, ite_eq_right zero, standalone_valid_header_fmm_single_source_marked_add_observation]
    simp only [Int.mul_assoc]

public theorem sm3DegreesObservation (n : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (sourceHit : Bool) (degrees : List Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSingleSourceMarkedDegrees n entry sourceHit degrees table) observe =
      weightedTableObservation table observe + entry.2 *
        (degrees.map (fun d => standaloneValidHeaderFMMSingleSourceMarkedDegreeWeight n entry.1 sourceHit d observe)).sum := by
  induction degrees generalizing table with
  | nil => simp [standaloneValidHeaderFMMSingleSourceMarkedDegrees, weightedTableObservation]
  | cons d rest ih =>
    change weightedTableObservation (standaloneValidHeaderFMMSingleSourceMarkedDegrees n entry sourceHit rest
      (standaloneValidHeaderFMMSingleSourceMarkedDegree n entry sourceHit d table)) observe = _
    rw [ih, sm3DegreeObservation]
    simp only [List.map_cons, List.sum_cons, Int.mul_add, Int.add_assoc]

theorem standalone_valid_header_fmm_single_source_marked_item_observation (n : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSingleSourceMarkedItem n table entry) observe =
      weightedTableObservation table observe + entry.2 * standaloneValidHeaderFMMSingleSourceMarkedRowWeight n entry.1 observe := by
  unfold standaloneValidHeaderFMMSingleSourceMarkedItem standaloneValidHeaderFMMSingleSourceMarkedRowWeight
  by_cases zero : entry.1.2.2.1 = 0
  · rw [ite_eq_left zero, ite_eq_left zero, sm3DegreesObservation]
  · rw [ite_eq_right zero, ite_eq_right zero]
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [sm3DegreesObservation, sm3DegreesObservation]
    simp only [Int.add_zero, Int.mul_add, Int.add_assoc]

theorem standalone_valid_header_fmm_single_source_marked_produce_observation (n : Nat)
    (child : StandaloneValidHeaderFMMMarkedTable) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSingleSourceMarkedProduce n child table) observe =
      weightedTableObservation table observe + weightedTableObservation child
        (fun key => standaloneValidHeaderFMMSingleSourceMarkedRowWeight n key observe) := by
  induction child generalizing table with
  | nil => simp [standaloneValidHeaderFMMSingleSourceMarkedProduce, weightedTableObservation]
  | cons entry rest ih =>
    change weightedTableObservation (standaloneValidHeaderFMMSingleSourceMarkedProduce n rest
      (standaloneValidHeaderFMMSingleSourceMarkedItem n table entry)) observe = _
    rw [ih, standalone_valid_header_fmm_single_source_marked_item_observation]
    simp only [weightedTableObservation, List.map_cons, List.sum_cons, Int.add_assoc]

def standaloneValidHeaderFMMSingleSourceMarkedFromM3 {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    StandaloneValidHeaderFMMSingleSourceMarkedTable × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  let child := standaloneValidHeaderFMMSharedM3Query (n - 1) cache
  (standaloneValidHeaderFMMSingleSourceMarkedProduce n child.1 [], child.2)

theorem standalone_valid_header_fmm_single_source_marked_actual_m3_input_observation {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMJointCacheModels cache)
    (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).1 observe =
      standaloneValidHeaderFMMMarkedCountObservation (n - 1)
        (fun key => standaloneValidHeaderFMMSingleSourceMarkedRowWeight n key observe) ∧
    StandaloneValidHeaderFMMJointCacheModels (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).2 := by
  have child := standalone_valid_header_fmm_shared_m3_complete_models (n - 1) cache valid.2
  refine ⟨?_, standalone_valid_header_fmm_shared_m3_joint_models (n - 1) cache valid⟩
  change weightedTableObservation (standaloneValidHeaderFMMSingleSourceMarkedProduce n
    (standaloneValidHeaderFMMSharedM3Query (n - 1) cache).1 []) observe = _
  rw [standalone_valid_header_fmm_single_source_marked_produce_observation, child.2.1.1]
  simp only [weightedTableObservation, List.map_nil, List.sum_nil, Int.zero_add]

end ReducibleFlow.Formal

