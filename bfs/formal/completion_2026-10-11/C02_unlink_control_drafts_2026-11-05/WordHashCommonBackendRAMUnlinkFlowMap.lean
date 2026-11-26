module
public import WordHashCommonBackendUnlinkFlow

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMUnlinkFlowMap
universe u v

def action {A : Type u} {B : Type v} (project : A→B) (result : A×Nat) : B×Nat :=
  (project result.1,result.2)

def guard {A : Type u} {B : Type v} (project : A→B) (result : (A×Bool)×Nat) : (B×Bool)×Nat :=
  ((project result.1.1,result.1.2),result.2)

theorem map_flow {A : Type u} {B : Type v} (project : A→B)
    (fuel nullable missing matched : A→(A×Bool)×Nat) (load clear proceed done again : A→A×Nat)
    (rawFuel rawNullable rawMissing rawMatched : B→(B×Bool)×Nat) (rawLoad rawClear rawProceed rawDone rawAgain : B→B×Nat)
    (fuelEq : ∀ state,guard project (fuel state)=rawFuel (project state))
    (nullableEq : ∀ state,guard project (nullable state)=rawNullable (project state))
    (missingEq : ∀ state,guard project (missing state)=rawMissing (project state))
    (matchedEq : ∀ state,guard project (matched state)=rawMatched (project state))
    (loadEq : ∀ state,action project (load state)=rawLoad (project state))
    (clearEq : ∀ state,action project (clear state)=rawClear (project state))
    (proceedEq : ∀ state,action project (proceed state)=rawProceed (project state))
    (doneEq : ∀ state,action project (done state)=rawDone (project state))
    (againEq : ∀ state,action project (again state)=rawAgain (project state)) (state : A) :
    action project (WordHashCommonBackendUnlinkFlow.flow fuel nullable missing matched load clear proceed done again state)=
      WordHashCommonBackendUnlinkFlow.flow rawFuel rawNullable rawMissing rawMatched rawLoad rawClear rawProceed rawDone rawAgain (project state) := by
  simp only [WordHashCommonBackendUnlinkFlow.flow, ←fuelEq, ←nullableEq,
    ←missingEq, ←matchedEq, ←loadEq, ←clearEq, ←proceedEq, ←doneEq, ←againEq,
    guard, action]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

end DynamicLexBFS.WordHashCommonBackendRAMUnlinkFlowMap
