module
public import WordHashCommonBackendCPUStateLoop

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMEdgeLoop

-- A comparison theorem, instantiated below with both actual stored-state loops.
theorem cost_le {S : Type} (step original : S→(S×Bool)×Nat) (measure : S→Nat)
    (decreases : ∀ current,¬(step current).1.2=true→measure (step current).1.1<measure current)
    (oldDecreases : ∀ current,¬(original current).1.2=true→measure (original current).1.1<measure current)
    (same : ∀ current,(step current).1=(original current).1)
    (bound : ∀ current,(step current).2≤2*(original current).2) (state : S) :
    (WordHashCommonBackendCPUFuelLoop.run step measure decreases state).2≤
      2*(WordHashCommonBackendCPUFuelLoop.run original measure oldDecreases state).2 := by
  generalize equation : measure state=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    rw [WordHashCommonBackendCPUFuelLoop.equation,WordHashCommonBackendCPUFuelLoop.equation]
    dsimp only
    rw [same state]
    split
    · exact bound state
    · rename_i continuing
      have rest:=ih _ (oldDecreases state continuing) (original state).1.1 rfl
      have first:=bound state
      rw [Nat.mul_add]
      exact Nat.add_le_add first rest

end DynamicLexBFS.WordHashCommonBackendRAMEdgeLoop
