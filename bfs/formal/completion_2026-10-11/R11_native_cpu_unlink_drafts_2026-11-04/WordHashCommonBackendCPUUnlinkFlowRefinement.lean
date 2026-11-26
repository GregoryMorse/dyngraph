module
public import WordHashCommonBackendCPUUnlinkLeaves

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnlinkFlowRefinement

def outcome {Reference : Type} (fuel nullable missing matched : Reference → Bool)
    (load clear proceed : Reference → Reference) (reference : Reference) : Reference × Bool :=
  if fuel reference then (reference,false) else if nullable reference then (reference,false) else
    let loaded:=load reference
    if missing loaded then (loaded,false) else if matched loaded then (clear loaded,false) else (proceed loaded,true)

theorem compose {State View Reference : Type}
    (bank : State → View → Prop) (core : View → Reference → Prop) (cached : View → Prop) (marked : View → Bool → Prop)
    (fuel nullable missing matched : State → (State × Bool) × Nat)
    (load clear proceed done again : State → State × Nat)
    (fuelRef nullableRef missingRef matchedRef : Reference → Bool) (loadRef clearRef proceedRef : Reference → Reference) (budget : Nat)
    (fuel_correct : ∀ state view reference,bank state view → core view reference → cached view →
      ∃ following,bank (fuel state).1.1 following ∧ core following reference ∧ cached following ∧ (fuel state).1.2=fuelRef reference ∧ (fuel state).2≤77)
    (nullable_correct : ∀ state view reference,bank state view → core view reference → cached view →
      ∃ following,bank (nullable state).1.1 following ∧ core following reference ∧ cached following ∧ (nullable state).1.2=nullableRef reference ∧ (nullable state).2≤77)
    (missing_correct : ∀ state view reference,bank state view → core view reference → cached view →
      ∃ following,bank (missing state).1.1 following ∧ core following reference ∧ cached following ∧ (missing state).1.2=missingRef reference ∧ (missing state).2≤77)
    (matched_correct : ∀ state view reference,bank state view → core view reference → cached view →
      ∃ following,bank (matched state).1.1 following ∧ core following reference ∧ cached following ∧ (matched state).1.2=matchedRef reference ∧ (matched state).2≤117)
    (load_correct : ∀ state view reference,bank state view → core view reference → cached view →
      ∃ following,bank (load state).1 following ∧ core following (loadRef reference) ∧ cached following ∧ (load state).2≤budget+55)
    (clear_correct : ∀ state view reference,bank state view → core view reference → cached view →
      ∃ following,bank (clear state).1 following ∧ core following (clearRef reference) ∧ cached following ∧ (clear state).2≤budget+55)
    (proceed_correct : ∀ state view reference,bank state view → core view reference → cached view →
      ∃ following,bank (proceed state).1 following ∧ core following (proceedRef reference) ∧ cached following ∧ (proceed state).2≤budget+2295)
    (done_correct : ∀ state view reference,bank state view → core view reference → cached view →
      ∃ following,bank (done state).1 following ∧ core following reference ∧ cached following ∧ marked following false ∧ (done state).2≤8)
    (again_correct : ∀ state view reference,bank state view → core view reference → cached view →
      ∃ following,bank (again state).1 following ∧ core following reference ∧ cached following ∧ marked following true ∧ (again state).2≤8)
    (state : State) (view : View) (reference : Reference) (represented : bank state view) (original : core view reference) (cache : cached view) :
    let result:=WordHashCommonBackendUnlinkFlow.flow fuel nullable missing matched load clear proceed done again state
    let expected:=outcome fuelRef nullableRef missingRef matchedRef loadRef clearRef proceedRef reference
    ∃ following,bank result.1 following ∧ core following expected.1 ∧ cached following ∧ marked following expected.2 ∧ result.2≤2*budget+2706 := by
  obtain ⟨fv,fb,fc,fk,fo,fh⟩:=fuel_correct state view reference represented original cache
  dsimp only
  unfold WordHashCommonBackendUnlinkFlow.flow outcome
  dsimp only
  rw [fo]
  cases hf : fuelRef reference with
  | true =>
    simp only [ite_true]
    obtain ⟨v,b,c,k,m,h⟩:=done_correct (fuel state).1.1 fv reference fb fc fk
    exact ⟨v,b,c,k,m,by omega⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    obtain ⟨nv,nb,nc,nk,no,nh⟩:=nullable_correct (fuel state).1.1 fv reference fb fc fk
    rw [no]
    cases hn : nullableRef reference with
    | true =>
      simp only [ite_true]
      obtain ⟨v,b,c,k,m,h⟩:=done_correct (nullable (fuel state).1.1).1.1 nv reference nb nc nk
      exact ⟨v,b,c,k,m,by omega⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      obtain ⟨lv,lb,lc,lk,lh⟩:=load_correct (nullable (fuel state).1.1).1.1 nv reference nb nc nk
      obtain ⟨mv,mb,mc,mk,mo,mh⟩:=missing_correct (load (nullable (fuel state).1.1).1.1).1 lv (loadRef reference) lb lc lk
      rw [mo]
      cases hm : missingRef (loadRef reference) with
      | true =>
        simp only [ite_true]
        obtain ⟨v,b,c,k,m,h⟩:=done_correct (missing (load (nullable (fuel state).1.1).1.1).1).1.1 mv (loadRef reference) mb mc mk
        exact ⟨v,b,c,k,m,by omega⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        obtain ⟨qv,qb,qc,qk,qo,qh⟩:=matched_correct (missing (load (nullable (fuel state).1.1).1.1).1).1.1 mv (loadRef reference) mb mc mk
        rw [qo]
        cases hq : matchedRef (loadRef reference) with
        | true =>
          simp only [ite_true]
          obtain ⟨cv,cb,cc,ck,ch⟩:=clear_correct (matched (missing (load (nullable (fuel state).1.1).1.1).1).1.1).1.1 qv (loadRef reference) qb qc qk
          obtain ⟨v,b,c,k,m,h⟩:=done_correct (clear (matched (missing (load (nullable (fuel state).1.1).1.1).1).1.1).1.1).1 cv (clearRef (loadRef reference)) cb cc ck
          exact ⟨v,b,c,k,m,by omega⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          obtain ⟨cv,cb,cc,ck,ch⟩:=proceed_correct (matched (missing (load (nullable (fuel state).1.1).1.1).1).1.1).1.1 qv (loadRef reference) qb qc qk
          obtain ⟨v,b,c,k,m,h⟩:=again_correct (proceed (matched (missing (load (nullable (fuel state).1.1).1.1).1).1.1).1.1).1 cv (proceedRef (loadRef reference)) cb cc ck
          exact ⟨v,b,c,k,m,by omega⟩

end DynamicLexBFS.WordHashCommonBackendCPUUnlinkFlowRefinement
