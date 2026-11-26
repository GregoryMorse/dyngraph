module
public import StandaloneValidHeaderSelfcoreReverseRecurrence

@[expose] public section

/-! Literal context-ID reverse body. Sufficient fuel is derived from strict
parent ID descent at all orders; it is not a finite-prefix certificate. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSelfcoreContextShotGuard (width : Nat) (previousShot : Option Nat) (a : Nat) : Bool :=
  if 1≤width then match previousShot with
    | none => true
    | some g => decide (g=(if 0<a then 1 else 0))
  else true

def standaloneValidHeaderSelfcoreCidValue : Nat → List StandaloneValidHeaderSelfcoreContextRow → Nat → Nat → Int
  | 0,_contexts,_cid,_code => 0
  | fuel+1,contexts,cid,code =>
    match contexts[cid]? with
    | none => 0
    | some row => if row.depth=0 then 1 else
      (((standaloneValidHeaderSelfcoreHistPackedOptions row.q row.depth row.base).getD []).map (fun option =>
        let step := standaloneValidHeaderSelfcoreBoundaryStep row.base (row.depth-1) code row.q option.1 option.2.2
        if standaloneValidHeaderSelfcoreContextShotGuard (row.depth-1) row.previousShot step.1 then
          let lift := standaloneValidHeaderSelfcoreLift row.t step.1 step.2.1
          if lift≠0 then (option.2.1 : Int)*lift*standaloneValidHeaderSelfcoreCidValue fuel contexts row.parent.toNat step.2.2 else 0
        else 0)).sum

theorem standalone_valid_header_selfcore_cid_ALL_sufficient_fuel_packed_value
    (fuel : Nat) (state : StandaloneValidHeaderSelfcoreContextState) (base : Nat)
    (frames : List (List Nat × Nat)) (cid code : Nat)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames cid) (enough : cid<fuel) :
    standaloneValidHeaderSelfcoreCidValue fuel state.contexts cid code=
      standaloneValidHeaderSelfcorePackedReverse base frames.reverse code := by
  induction fuel generalizing base frames cid code with
  | zero => omega
  | succ fuel ih =>
    cases represented with
    | root id hit read =>
      simp only [standaloneValidHeaderSelfcoreCidValue,read,standaloneValidHeaderSelfcoreContextRootRow,
        ite_true,List.reverse_nil,standaloneValidHeaderSelfcorePackedReverse]
    | child previous parent id qgt t prior hit read earlier =>
      have parentEnough : parent<fuel := by omega
      have parentValue : ∀ nextCode, standaloneValidHeaderSelfcoreCidValue fuel state.contexts parent nextCode=
          standaloneValidHeaderSelfcorePackedReverse base previous.reverse nextCode :=
        fun nextCode => ih base previous parent nextCode prior parentEnough
      simp only [standaloneValidHeaderSelfcoreCidValue,read,standaloneValidHeaderSelfcoreContextChildRow,
        Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,Nat.add_sub_cancel,Int.toNat_natCast,
        List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
        standaloneValidHeaderSelfcorePackedReverse,List.length_reverse,parentValue,
        standaloneValidHeaderSelfcoreContextShotGuard,standaloneValidHeaderSelfcoreReverseGuard,List.head?_reverse]
      rfl

def standaloneValidHeaderSelfcoreCidPureValue (state : StandaloneValidHeaderSelfcoreContextState) (cid code : Nat) : Int :=
  standaloneValidHeaderSelfcoreCidValue (cid+1) state.contexts cid code

theorem standalone_valid_header_selfcore_cid_sufficient_fuel_independent
    (firstFuel secondFuel : Nat) (state : StandaloneValidHeaderSelfcoreContextState) (base : Nat)
    (frames : List (List Nat × Nat)) (cid code : Nat)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames cid)
    (firstEnough : cid<firstFuel) (secondEnough : cid<secondFuel) :
    standaloneValidHeaderSelfcoreCidValue firstFuel state.contexts cid code=
      standaloneValidHeaderSelfcoreCidValue secondFuel state.contexts cid code :=
  (standalone_valid_header_selfcore_cid_ALL_sufficient_fuel_packed_value firstFuel state base frames cid code represented firstEnough).trans
    (standalone_valid_header_selfcore_cid_ALL_sufficient_fuel_packed_value secondFuel state base frames cid code represented secondEnough).symm

theorem standalone_valid_header_selfcore_actual_context_cid_ALL_code_values
    (qgts : List (List Nat)) (degrees : List Nat) (base code : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state) :
    let result := standaloneValidHeaderSelfcoreContextQuery qgts degrees base state
    standaloneValidHeaderSelfcoreCidPureValue result.2 result.1 code=
      standaloneValidHeaderSelfcorePackedReverse base (qgts.zip degrees).reverse code := by
  have prefixModel := (standalone_valid_header_selfcore_context_WHOLE_query_prefix_recovery qgts degrees base state owned unique).1
  exact standalone_valid_header_selfcore_cid_ALL_sufficient_fuel_packed_value _ _ base _ _ code prefixModel (Nat.lt_succ_self _)

theorem standalone_valid_header_selfcore_actual_cold_context_cid_code_zero_value
    (qgts : List (List Nat)) (degrees : List Nat) (base : Nat) :
    let result := standaloneValidHeaderSelfcoreContextQuery qgts degrees base ⟨[],[],[]⟩
    standaloneValidHeaderSelfcoreCidPureValue result.2 result.1 0=standaloneValidHeaderSelfcoreFsumPacked base qgts degrees :=
  standalone_valid_header_selfcore_actual_context_cid_ALL_code_values qgts degrees base 0 _
    standalone_valid_header_selfcore_context_empty_owned standalone_valid_header_selfcore_context_empty_unique_ids

end ReducibleFlow.Formal

