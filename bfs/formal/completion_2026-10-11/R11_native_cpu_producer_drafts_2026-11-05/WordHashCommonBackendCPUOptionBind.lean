module
public import WordHashCommonBackendCPUCandidate

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOptionBind

def run {S B T : Type} (selected : S×Option B) (candidate : B→S×Option T) : S×Option T :=
  match selected.2 with
  | none => (selected.1,none)
  | some bits => candidate bits

def cost {S B : Type} (before : Nat) (selected : S×Option B) (candidate : B→Nat) : Nat :=
  before+(match selected.2 with | none => 0 | some bits => candidate bits)

theorem correct_cost {S B T : Type} (selected : S×Option B) (candidate : B→S×Option T)
    (post : S→Option T→Prop) (before firstBound lastBound : Nat) (candidateCost : B→Nat)
    (noneCase : selected.2=none→post selected.1 none)
    (someCase : ∀ bits,selected.2=some bits→post (candidate bits).1 (candidate bits).2)
    (firstCost : before≤firstBound) (lastCost : ∀ bits,candidateCost bits≤lastBound) :
    post (run selected candidate).1 (run selected candidate).2 ∧ cost before selected candidateCost≤firstBound+lastBound := by
  cases chosen : selected.2 with
  | none =>
    simp only [run,cost,chosen,Nat.add_zero]
    exact ⟨noneCase chosen,Nat.le_trans firstCost (Nat.le_add_right _ _)⟩
  | some bits =>
    simp only [run,cost,chosen]
    exact ⟨someCase bits chosen,Nat.add_le_add firstCost (lastCost bits)⟩

theorem valid_after {S B T : Type} (selected : S×Option B) (candidate : B→S×Option T) (P : S→Prop)
    (ready : P selected.1) (made : ∀ bits,P (candidate bits).1) : P (run selected candidate).1 := by
  cases chosen : selected.2 with
  | none => simpa only [run,chosen] using ready
  | some bits => simpa only [run,chosen] using made bits

end DynamicLexBFS.WordHashCommonBackendCPUOptionBind
