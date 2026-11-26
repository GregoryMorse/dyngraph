module
public import AuxStep

@[expose] public section

/-! Fill parent and level fields along the computed new suffix. Every
parent read is from the already settled prefix, and every loop visit is
charged. The full order and distance function are specification parameters. -/
namespace DynamicLexBFS.AuxRun
open Completion ActualDistances AuxFields IndexedCost
variable {α : Type} [DecidableEq α]

def run (position : PositionStore.Store α) (rank : RankStore.Store α) (pred : α → List α) (r : α) :
    State α → List α → State α × Nat
  | state, [] => (state,0)
  | state, v :: vs =>
    let changed := AuxStep.advance state position rank pred r v
    let rest := run position rank pred r changed.1 vs
    (rest.1,changed.2+rest.2+1)

theorem run_correct_cost (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (state : State α) (position : PositionStore.Store α) (rank : RankStore.Store α)
    (pred : α → List α) (d : α → Nat)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V (pre ++ suffix))
    (hd : ShortestOn E r (pre ++ suffix) d)
    (hm : Model state pre (ParentState.first E r (pre ++ suffix)) d)
    (hp : PrefixVisited.Positions position (pre ++ suffix))
    (hrank : RankStore.Model rank (pre ++ suffix))
    (he : ∀ v p, p ∈ pred v ↔ E p v = true) :
    Model (run position rank pred r state suffix).1 (pre ++ suffix)
      (ParentState.first E r (pre ++ suffix)) d ∧
      (run position rank pred r state suffix).2 ≤
        4*mass (fun v => (pred v).length) suffix+9*suffix.length := by
  induction suffix generalizing pre state with
  | nil =>
    refine ⟨?_,?_⟩
    · simpa only [run,List.append_nil] using hm
    · simp [run,mass]
  | cons v vs ih =>
    have ha := AuxStep.advance_correct_cost E r v V pre vs state position rank pred d hr hn ho hd hm hp hrank (he v)
    have ho' : RootedOrder E r V ((pre ++ [v]) ++ vs) := by
      simpa only [List.append_assoc,List.singleton_append] using ho
    have hd' : ShortestOn E r ((pre ++ [v]) ++ vs) d := by
      simpa only [List.append_assoc,List.singleton_append] using hd
    have hm' : Model (AuxStep.advance state position rank pred r v).1 (pre ++ [v])
        (ParentState.first E r ((pre ++ [v]) ++ vs)) d := by
      simpa only [List.append_assoc,List.singleton_append] using ha.1
    have hp' : PrefixVisited.Positions position ((pre ++ [v]) ++ vs) := by
      simpa only [List.append_assoc,List.singleton_append] using hp
    have hrank' : RankStore.Model rank ((pre ++ [v]) ++ vs) := by
      simpa only [List.append_assoc,List.singleton_append] using hrank
    have ht := ih (pre ++ [v]) (AuxStep.advance state position rank pred r v).1 ho' hd' hm' hp' hrank'
    refine ⟨?_,?_⟩
    · simpa only [run,List.append_assoc,List.singleton_append] using ht.1
    · have hstep := ha.2
      have htail := ht.2
      simp only [run,mass,List.length_cons]
      omega

end DynamicLexBFS.AuxRun
