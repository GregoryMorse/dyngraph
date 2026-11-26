module
public import PaperActiveOrder

@[expose] public section

/-! Compose actual enumeration and deferred global order/rank maintenance
with the SAME costed stored certificate update. No old/new suffix contract
is an execution input. The old models later discharge the selected bounds. -/
namespace DynamicLexBFS.PaperActiveCore
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def order (state : OrderCore.State α) (hs : StoredExecutable.Supported state.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result (List α × OrderCore.State α) :=
  let T := (state.globalOrder.position pivot).getD 0
  let gathered := PaperActiveOrder.gather state.globalOrder state.machine pivot (state.registered+1)
  let changed := PaperStoredComposition.update state.machine.base state.machine.done T hs gathered.value.2
    ins pivot y r state.globalOrder.position succ pred state.registered
  let ordered := PaperActiveOrder.replace state.globalOrder pivot changed.value.1
  ⟨(changed.value.1,⟨changed.value.2,ordered.value,state.registered⟩),
    gathered.words+changed.words+ordered.words+64,gathered.requests+changed.requests+ordered.requests+1⟩

theorem order_refines (state : OrderCore.State α) (hs : StoredExecutable.Supported state.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    (order state hs ins pivot y r succ pred).value=((DeferredOrder.update state hs ins pivot y r succ pred).suffix,
      (DeferredOrder.update state hs ins pivot y r succ pred).state) ∧
    units (order state hs ins pivot y r succ pred) ≤ 134217728*((DeferredOrder.update state hs ins pivot y r succ pred).charge+1) := by
  have hg := PaperActiveOrder.gather_refines state.globalOrder state.machine pivot (state.registered+1)
  have hc := PaperStoredComposition.update_refines state.machine.base state.machine.done
    ((state.globalOrder.position pivot).getD 0) hs (StoredEnumeration.build state.globalOrder state.machine pivot (state.registered+1)).input
    ins pivot y r state.globalOrder.position succ pred state.registered
  have ho := PaperActiveOrder.replace_refines state.globalOrder pivot
    (StoredExecutable.update state.machine.base state.machine.done ((state.globalOrder.position pivot).getD 0) hs
      (StoredEnumeration.build state.globalOrder state.machine pivot (state.registered+1)).input
      ins pivot y r state.globalOrder.position succ pred state.registered).suffix
  refine ⟨by simp only [order,hg.1,hc.1,ho.1,DeferredOrder.update],?_⟩
  simp only [order,hg.1,hc.1,DeferredOrder.update,units]
  simp only [units] at hg hc ho
  omega

def rank (state : RankCore.State α) (hs : StoredExecutable.Supported state.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result (List α × RankCore.State α) :=
  let T := (state.core.globalOrder.position pivot).getD 0
  let changed := order state.core hs ins pivot y r succ pred
  let ranked := PaperOuterModel.rankReplace state.rank T state.core.globalOrder.count changed.value.1
  ⟨(changed.value.1,⟨changed.value.2,ranked.value⟩),changed.words+ranked.words+64,changed.requests+ranked.requests+1⟩

theorem rank_refines (state : RankCore.State α) (hs : StoredExecutable.Supported state.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    (rank state hs ins pivot y r succ pred).value=((DeferredRank.update state hs ins pivot y r succ pred).suffix,
      (DeferredRank.update state hs ins pivot y r succ pred).state) ∧
    units (rank state hs ins pivot y r succ pred) ≤ 268435456*((DeferredRank.update state hs ins pivot y r succ pred).charge+1) := by
  have ho := order_refines state.core hs ins pivot y r succ pred
  have hr := PaperOuterModel.rankReplace_refines state.rank ((state.core.globalOrder.position pivot).getD 0)
    state.core.globalOrder.count (DeferredOrder.update state.core hs ins pivot y r succ pred).suffix
  refine ⟨by simp only [rank,ho.1,hr.1,DeferredRank.update],?_⟩
  simp only [rank,ho.1,DeferredRank.update,units]
  simp only [units] at ho hr
  omega

theorem order_visited_represents (state : OrderCore.State α) (hs : StoredExecutable.Supported state.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    ∃ marked, (DeferredOrder.update state hs ins pivot y r succ pred).state.machine.visited=
      PaperPrefixView.view state.globalOrder.position ((state.globalOrder.position pivot).getD 0) marked := by
  have h := PaperPrefixView.finish_represents succ pred r state.registered
    ((state.globalOrder.position pivot).getD 0+1) ((state.globalOrder.position pivot).getD 0)
    state.globalOrder.position
    (StoredUpdate.start (StoredExecutable.correct state.machine.base state.machine.done
      ((state.globalOrder.position pivot).getD 0) hs
      (StoredEnumeration.build state.globalOrder state.machine pivot (state.registered+1)).input ins pivot y)
      state.globalOrder.position ((state.globalOrder.position pivot).getD 0)) (fun _ => false) rfl
  simpa only [DeferredOrder.update,StoredExecutable.update] using h

theorem rank_visited_represents (state : RankCore.State α) (hs : StoredExecutable.Supported state.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    ∃ marked, (DeferredRank.update state hs ins pivot y r succ pred).state.core.machine.visited=
      PaperPrefixView.view state.core.globalOrder.position ((state.core.globalOrder.position pivot).getD 0) marked := by
  simpa only [DeferredRank.update] using order_visited_represents state.core hs ins pivot y r succ pred

end DynamicLexBFS.PaperActiveCore
