module
public import WordHashCommonBackendCPUOwnedSinglePut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUConditional

theorem compose {S I R : Type} (relation : S→I→R→Prop) (flag expected : Bool)
    (yes no : S) (yesInput noInput : I) (yesReference noReference : R)
    (before yesCost noCost beforeBound yesBound noBound : Nat)
    (chosen : flag=expected) (yesCorrect : relation yes yesInput yesReference) (noCorrect : relation no noInput noReference)
    (hb : before≤beforeBound) (hy : yesCost≤yesBound) (hn : noCost≤noBound) :
    relation (if flag then yes else no) (if expected then yesInput else noInput) (if expected then yesReference else noReference) ∧
      before+(if flag then yesCost else noCost)≤beforeBound+(if expected then yesBound else noBound) := by
  rw [chosen]
  cases expected with
  | false => simpa only [Bool.false_eq_true,ite_false] using And.intro noCorrect (Nat.add_le_add hb hn)
  | true => simpa only [ite_true] using And.intro yesCorrect (Nat.add_le_add hb hy)

end DynamicLexBFS.WordHashCommonBackendCPUConditional
