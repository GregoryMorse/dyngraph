module
public import StandaloneValidHeaderSelfcoreMidSchedule
public import NumericMultinomialWeights

@[expose] public section

/-! Actual _sc_hists/_sc_hist_options and packed lower-digit loop.
Parts zero retains its literal source behavior; packed DP calls use positive parts. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSelfcoreHists : Nat → Nat → List (List Nat)
  | _q,0 => [[]]
  | q,1 => [[q]]
  | q,parts+2 => (List.range (q+1)).flatMap (fun first =>
      (standaloneValidHeaderSelfcoreHists (q-first) (parts+1)).map (fun rest => first::rest))
termination_by _q parts => parts

def standaloneValidHeaderSelfcoreHistWeight (q : Nat) (row : List Nat) : Nat :=
  (row.foldl (fun state x => (state.1*Binomial state.2 x,state.2-x)) (1,q)).1

def standaloneValidHeaderSelfcoreHistOptions (q parts : Nat) : List (List Nat × Nat) :=
  (standaloneValidHeaderSelfcoreHists q parts).map (fun h => (h,standaloneValidHeaderSelfcoreHistWeight q h))

def standaloneValidHeaderSelfcoreDigits : Nat → List Nat → Nat
  | _base,[] => 0
  | base,x::rest => x+base*standaloneValidHeaderSelfcoreDigits base rest

def standaloneValidHeaderSelfcorePackLoop (base : Nat) (row : List Nat) : Nat :=
  (row.foldl (fun state x => (state.1+x*state.2,state.2*base)) (0,1)).1

theorem standalone_valid_header_selfcore_hists_positive_complete_iterator (q parts : Nat) (positive : 0<parts) :
    standaloneValidHeaderSelfcoreHists q parts=numericWeakCompositions parts q := by
  induction parts generalizing q with
  | zero => omega
  | succ parts ih =>
    cases parts with
    | zero => simp only [standaloneValidHeaderSelfcoreHists.eq_def,numericWeakCompositions]
    | succ parts =>
      simp only [standaloneValidHeaderSelfcoreHists,numericWeakCompositions]
      apply congrArg (List.flatMap · (List.range (q+1)))
      funext first
      rw [ih (q-first) (by omega)]

theorem standalone_valid_header_selfcore_hists_positive_mem (q parts : Nat) (positive : 0<parts) (row : List Nat) :
    row ∈ standaloneValidHeaderSelfcoreHists q parts ↔ row.length=parts ∧ row.sum=q := by
  rw [standalone_valid_header_selfcore_hists_positive_complete_iterator q parts positive]
  exact numeric_weak_compositions_mem parts q row

theorem standalone_valid_header_selfcore_hists_positive_nodup (q parts : Nat) (positive : 0<parts) :
    (standaloneValidHeaderSelfcoreHists q parts).Nodup := by
  rw [standalone_valid_header_selfcore_hists_positive_complete_iterator q parts positive]
  exact numeric_weak_compositions_nodup parts q

public theorem weightLoop (row : List Nat) (ways rem : Nat) :
    row.foldl (fun state x => (state.1*Binomial state.2 x,state.2-x)) (ways,rem)=
      (ways*numericSequentialMultinomial rem row,rem-row.sum) := by
  induction row generalizing ways rem with
  | nil => simp [numericSequentialMultinomial]
  | cons x rest ih =>
    simp only [List.foldl_cons,ih,numericSequentialMultinomial,List.sum_cons]
    exact Prod.ext (Nat.mul_assoc _ _ _) (by omega)

theorem standalone_valid_header_selfcore_hist_weight_actual_multinomial (q : Nat) (row : List Nat) :
    standaloneValidHeaderSelfcoreHistWeight q row=numericSequentialMultinomial q row := by
  simp only [standaloneValidHeaderSelfcoreHistWeight,weightLoop,Nat.one_mul]

theorem standalone_valid_header_selfcore_hist_options_WHOLE_ordered_weights (q parts : Nat) (positive : 0<parts) :
    standaloneValidHeaderSelfcoreHistOptions q parts=
      (numericWeakCompositions parts q).map (fun row => (row,numericSequentialMultinomial q row)) := by
  simp only [standaloneValidHeaderSelfcoreHistOptions,
    standalone_valid_header_selfcore_hists_positive_complete_iterator q parts positive,
    standalone_valid_header_selfcore_hist_weight_actual_multinomial]

public theorem packLoop (base : Nat) (row : List Nat) (code place : Nat) :
    row.foldl (fun state x => (state.1+x*state.2,state.2*base)) (code,place)=
      (code+place*standaloneValidHeaderSelfcoreDigits base row,place*base^row.length) := by
  induction row generalizing code place with
  | nil => simp [standaloneValidHeaderSelfcoreDigits]
  | cons x rest ih =>
    simp only [List.foldl_cons,ih,standaloneValidHeaderSelfcoreDigits,List.length_cons,Nat.pow_succ]
    simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc]

theorem standalone_valid_header_selfcore_pack_actual_place_loop (base : Nat) (row : List Nat) :
    standaloneValidHeaderSelfcorePackLoop base row=standaloneValidHeaderSelfcoreDigits base row := by
  simp only [standaloneValidHeaderSelfcorePackLoop,packLoop,Nat.one_mul,Nat.zero_add]

def standaloneValidHeaderSelfcoreHistPackedOptions (q parts base : Nat) : Option (List (Nat × Nat × Nat)) :=
  if 0<parts then some ((standaloneValidHeaderSelfcoreHistOptions q parts).map (fun entry =>
    (entry.1.getLastD 0,entry.2,standaloneValidHeaderSelfcorePackLoop base entry.1.dropLast))) else none

theorem standalone_valid_header_selfcore_hist_packed_options_WHOLE_source_loop
    (q parts base : Nat) (positive : 0<parts) :
    standaloneValidHeaderSelfcoreHistPackedOptions q parts base=some
      ((numericWeakCompositions parts q).map (fun row =>
        (row.getLastD 0,numericSequentialMultinomial q row,standaloneValidHeaderSelfcoreDigits base row.dropLast))) := by
  simp only [standaloneValidHeaderSelfcoreHistPackedOptions,ite_eq_left positive,
    standalone_valid_header_selfcore_hist_options_WHOLE_ordered_weights q parts positive,List.map_map,
    Function.comp_def,standalone_valid_header_selfcore_pack_actual_place_loop]

end ReducibleFlow.Formal

