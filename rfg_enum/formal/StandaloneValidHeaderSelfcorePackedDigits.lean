module
public import StandaloneValidHeaderSelfcoreHistOptions

@[expose] public section

/-! Exact numeral recovery and no-carry addition for actual packed histogram
codes. Bounds come from whole histogram sums, not a checked key prefix. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSelfcoreDecode : Nat → Nat → Nat → List Nat
  | _base,0,_code => []
  | base,width+1,code => code%base::standaloneValidHeaderSelfcoreDecode base width (code/base)

theorem standalone_valid_header_selfcore_packed_decode_ALL_digits
    (base : Nat) (positive : 0<base) (row : List Nat) (bounded : ∀ x ∈ row, x<base) :
    standaloneValidHeaderSelfcoreDecode base row.length (standaloneValidHeaderSelfcoreDigits base row)=row := by
  induction row with
  | nil => rfl
  | cons x rest ih =>
    have small := bounded x List.mem_cons_self
    have tail := ih (fun y member => bounded y (List.mem_cons_of_mem _ member))
    simp only [List.length_cons,standaloneValidHeaderSelfcoreDecode,standaloneValidHeaderSelfcoreDigits,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,Nat.add_mul_div_left _ _ positive,
      Nat.div_eq_of_lt small,Nat.zero_add,tail]

theorem standalone_valid_header_selfcore_packed_code_below_place
    (base : Nat) (row : List Nat) (bounded : ∀ x ∈ row, x<base) :
    standaloneValidHeaderSelfcoreDigits base row<base^row.length := by
  induction row with
  | nil => simp [standaloneValidHeaderSelfcoreDigits]
  | cons x rest ih =>
    have small := bounded x List.mem_cons_self
    have tail := ih (fun y member => bounded y (List.mem_cons_of_mem _ member))
    have up := Nat.mul_le_mul_left base (Nat.succ_le_of_lt tail)
    have head := Nat.add_lt_add_right small (base*standaloneValidHeaderSelfcoreDigits base rest)
    have arranged : base+base*standaloneValidHeaderSelfcoreDigits base rest=
        base*(standaloneValidHeaderSelfcoreDigits base rest+1) := by simp [Nat.mul_add,Nat.add_comm]
    rw [arranged] at head
    simp only [standaloneValidHeaderSelfcoreDigits,List.length_cons,Nat.pow_succ]
    exact Nat.lt_of_lt_of_le head (by simpa only [Nat.mul_comm] using up)

public theorem portPrivate_StandaloneValidHeaderSelfcorePackedDigits_digitBelowSum (row : List Nat) (x : Nat) (member : x∈row) : x≤row.sum := by
  induction row with
  | nil => cases member
  | cons y rest ih =>
    simp only [List.mem_cons] at member
    simp only [List.sum_cons]
    rcases member with same | inside
    · omega
    · have := ih inside; omega

theorem standalone_valid_header_selfcore_actual_histogram_digit_bounds
    (q parts base : Nat) (positiveParts : 0<parts) (row : List Nat)
    (member : row ∈ standaloneValidHeaderSelfcoreHists q parts) (budget : q<base) :
    (∀ x ∈ row, x<base) ∧
      standaloneValidHeaderSelfcoreDecode base row.length (standaloneValidHeaderSelfcorePackLoop base row)=row := by
  have facts := (standalone_valid_header_selfcore_hists_positive_mem q parts positiveParts row).mp member
  have bounded : ∀ x ∈ row, x<base := by
    intro x inside
    have upper := portPrivate_StandaloneValidHeaderSelfcorePackedDigits_digitBelowSum row x inside
    rw [facts.2] at upper
    omega
  refine ⟨bounded,?_⟩
  rw [standalone_valid_header_selfcore_pack_actual_place_loop]
  exact standalone_valid_header_selfcore_packed_decode_ALL_digits base (by omega) row bounded

theorem standalone_valid_header_selfcore_packed_add_exact (base : Nat) (first second : List Nat)
    (same : first.length=second.length) :
    standaloneValidHeaderSelfcoreDigits base (List.zipWith (·+·) first second)=
      standaloneValidHeaderSelfcoreDigits base first+standaloneValidHeaderSelfcoreDigits base second := by
  induction first generalizing second with
  | nil => cases second <;> simp_all [standaloneValidHeaderSelfcoreDigits]
  | cons x rest ih =>
    cases second with
    | nil => simp at same
    | cons y tail =>
      have sizes : rest.length=tail.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using same
      simp only [List.zipWith_cons_cons,standaloneValidHeaderSelfcoreDigits,ih tail sizes,Nat.mul_add]
      omega

public theorem zipSumBound (first second : List Nat) :
    (List.zipWith (·+·) first second).sum≤first.sum+second.sum := by
  induction first generalizing second with
  | nil => simp
  | cons x rest ih =>
    cases second with
    | nil => simp
    | cons y tail =>
      have bound := ih tail
      simp only [List.zipWith_cons_cons,List.sum_cons] at *
      omega

theorem standalone_valid_header_selfcore_packed_add_no_carry_decode
    (base : Nat) (first second : List Nat) (same : first.length=second.length)
    (budget : first.sum+second.sum<base) :
    standaloneValidHeaderSelfcoreDecode base first.length
      (standaloneValidHeaderSelfcoreDigits base first+standaloneValidHeaderSelfcoreDigits base second)=
        List.zipWith (·+·) first second := by
  have widths : (List.zipWith (·+·) first second).length=first.length := by
    simp only [List.length_zipWith,same,Nat.min_self]
  rw [← standalone_valid_header_selfcore_packed_add_exact base first second same,← widths]
  apply standalone_valid_header_selfcore_packed_decode_ALL_digits base (by omega)
  intro x member
  have digit := portPrivate_StandaloneValidHeaderSelfcorePackedDigits_digitBelowSum (List.zipWith (·+·) first second) x member
  have total := zipSumBound first second
  omega

public theorem digitsAppend (base : Nat) (first second : List Nat) :
    standaloneValidHeaderSelfcoreDigits base (first++second)=
      standaloneValidHeaderSelfcoreDigits base first+base^first.length*standaloneValidHeaderSelfcoreDigits base second := by
  induction first with
  | nil => simp [standaloneValidHeaderSelfcoreDigits]
  | cons x rest ih =>
    simp only [List.cons_append,standaloneValidHeaderSelfcoreDigits,ih,List.length_cons,Nat.pow_succ]
    simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.add_assoc]

theorem standalone_valid_header_selfcore_packed_upper_lower_boundary
    (base : Nat) (positive : 0<base) (lower : List Nat) (last : Nat)
    (bounded : ∀ x∈lower, x<base) :
    let code := standaloneValidHeaderSelfcoreDigits base (lower++[last])
    code%base^lower.length=standaloneValidHeaderSelfcoreDigits base lower ∧
      code/base^lower.length=last := by
  have small := standalone_valid_header_selfcore_packed_code_below_place base lower bounded
  have placePositive : 0<base^lower.length := Nat.pow_pos positive
  simp only [digitsAppend,standaloneValidHeaderSelfcoreDigits,Nat.mul_zero,Nat.add_zero,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,Nat.add_mul_div_left _ _ placePositive,
    Nat.div_eq_of_lt small,Nat.zero_add]
  constructor <;> trivial

def standaloneValidHeaderSelfcoreDigitSumLoop : Nat → Nat → Nat → Nat → Nat
  | _base,0,_work,total => total
  | base,width+1,work,total => standaloneValidHeaderSelfcoreDigitSumLoop base width (work/base) (total+work%base)

theorem standalone_valid_header_selfcore_actual_divmod_digit_sum_loop (base width code total : Nat) :
    standaloneValidHeaderSelfcoreDigitSumLoop base width code total=
      total+(standaloneValidHeaderSelfcoreDecode base width code).sum := by
  induction width generalizing code total with
  | zero => simp [standaloneValidHeaderSelfcoreDigitSumLoop,standaloneValidHeaderSelfcoreDecode]
  | succ width ih =>
    simp only [standaloneValidHeaderSelfcoreDigitSumLoop,standaloneValidHeaderSelfcoreDecode,ih,List.sum_cons,Nat.add_assoc]

theorem standalone_valid_header_selfcore_actual_histogram_digit_sum_recovered
    (base : Nat) (positive : 0<base) (row : List Nat) (bounded : ∀ x∈row,x<base) :
    standaloneValidHeaderSelfcoreDigitSumLoop base row.length (standaloneValidHeaderSelfcoreDigits base row) 0=row.sum := by
  rw [standalone_valid_header_selfcore_actual_divmod_digit_sum_loop,
    standalone_valid_header_selfcore_packed_decode_ALL_digits base positive row bounded,Nat.zero_add]

end ReducibleFlow.Formal

