module
public import WordHashCommonBackendOwnedCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedBranchReturn

def prepend {S T : Type} (before : S×Nat) (tail : (S×T)×Nat) : (S×T)×Nat :=
  (tail.1,before.2+tail.2)

theorem prefix_fields {S T : Type} (before : S×Nat) (tail : (S×T)×Nat) :
    (prepend before tail).1=tail.1 ∧ (prepend before tail).2=before.2+tail.2 := ⟨rfl,rfl⟩

def branch {S T : Type} (tested : (S×Bool)×Nat) (yes no : S→(S×T)×Nat) : (S×T)×Nat :=
  let tail:=if tested.1.2 then yes tested.1.1 else no tested.1.1
  (tail.1,tested.2+tail.2+1)

theorem branch_correct {S T : Type} (tested : (S×Bool)×Nat) (yes no : S→(S×T)×Nat)
    (post : S→T→Prop) (testBound yesBound noBound : Nat)
    (yesPost : tested.1.2=true→post (yes tested.1.1).1.1 (yes tested.1.1).1.2)
    (noPost : tested.1.2=false→post (no tested.1.1).1.1 (no tested.1.1).1.2)
    (testCost : tested.2≤testBound) (yesCost : (yes tested.1.1).2≤yesBound) (noCost : (no tested.1.1).2≤noBound) :
    post (branch tested yes no).1.1 (branch tested yes no).1.2 ∧
    (branch tested yes no).2≤testBound+max yesBound noBound+1 := by
  cases choice : tested.1.2 with
  | false =>
    simp only [branch,choice,Bool.false_eq_true,ite_false]
    exact ⟨noPost choice,by have bound:=Nat.le_max_right yesBound noBound;omega⟩
  | true =>
    simp only [branch,choice,ite_true]
    exact ⟨yesPost choice,by have bound:=Nat.le_max_left yesBound noBound;omega⟩

end DynamicLexBFS.WordHashCommonBackendOwnedBranchReturn
