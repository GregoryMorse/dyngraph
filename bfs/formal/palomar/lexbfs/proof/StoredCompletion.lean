module
public import StoredMachine

@[expose] public section

/-! Complete executable suffix continuation with persistent certificate
recording and cell-map maintenance. Its order projection is the earlier
verified indexed continuation; its actual stored history is preserved by
each computed pivot. Ghost histories are never scanned by this loop. -/
namespace DynamicLexBFS.StoredCompletion
open History Completion StoredMachine
variable {α : Type} [DecidableEq α]

structure Result (α : Type) where
  suffix : List α
  state : State α
  charge : Nat

def finish (succ pred : α → List α) (r : α) : Nat → Nat → State α → Result α
  | 0, _, state => ⟨[],state,0⟩
  | fuel+1, time, state =>
    let front := IndexedFront.peek state.base.partition
    match front.1 with
    | none => ⟨[],state,front.2⟩
    | some (source,v) =>
      let reached := IndexedReach.test pred r state.visited v
      if reached.1 then
        let advanced := advance succ state source v time
        let result := finish succ pred r fuel (time+1) advanced.1
        ⟨v :: result.suffix,result.state,front.2+reached.2+advanced.2+result.charge+2⟩
      else ⟨[],state,front.2+reached.2⟩

/-- Projection is an unconditional equation of the actual programs. It
does not require that an order or certificate has been supplied as output. -/
theorem finish_projection (succ pred : α → List α) (r : α) (fuel time : Nat) (state : State α) :
    (finish succ pred r fuel time state).suffix =
      (IndexedCompletion.finish succ pred r fuel (project state)).suffix ∧
    project (finish succ pred r fuel time state).state =
      (IndexedCompletion.finish succ pred r fuel (project state)).machine := by
  induction fuel generalizing time state with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    cases hp : (IndexedFront.peek state.base.partition).1 with
    | none =>
      have hp' : (IndexedFront.peek (project state).partition).1 = none := hp
      simp only [finish,IndexedCompletion.finish,hp,hp']
      simp
    | some pair =>
      rcases pair with ⟨source,v⟩
      have hp' : (IndexedFront.peek (project state).partition).1 = some (source,v) := hp
      by_cases hb : (IndexedReach.test pred r state.visited v).1 = true
      · have hi := ih (time+1) (advance succ state source v time).1
        rw [advance_projection] at hi
        have hb' : (IndexedReach.test pred r (project state).visited v).1 = true := hb
        simp only [finish,IndexedCompletion.finish,hp,hp',ite_eq_left hb,ite_eq_left hb']
        exact ⟨congrArg (List.cons v) hi.1,hi.2⟩
      · have hb' : ¬ (IndexedReach.test pred r (project state).visited v).1 = true := hb
        simp only [finish,IndexedCompletion.finish,hp,hp',ite_eq_right hb,ite_eq_right hb']
        simp

theorem finish_model (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (fuel time : Nat) (state : State α) (seen : List α) (h : Tree α)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hn : ∀ v, (succ v).Nodup)
    (hm : Model state seen h) :
    Model (finish succ pred r fuel time state).state
      (seen ++ (finish succ pred r fuel time state).suffix)
      (run E time (finish succ pred r fuel time state).suffix h) := by
  induction fuel generalizing time state seen h with
  | zero => simpa [finish,run] using hm
  | succ fuel ih =>
    cases hp : (IndexedFront.peek state.base.partition).1 with
    | none => simpa [finish,hp,run] using hm
    | some pair =>
      rcases pair with ⟨source,v⟩
      by_cases hb : (IndexedReach.test pred r state.visited v).1 = true
      · have hs := advance_correct_cost E succ state seen h source v time hm hp (ha v) (hn v)
        have hi := ih (time+1) (advance succ state source v time).1 (seen ++ [v])
          (History.step E v time h) hs.1
        simp only [finish,hp,ite_eq_left hb,run]
        simpa only [List.append_assoc,List.singleton_append] using hi
      · simpa [finish,hp,hb,run] using hm

/-- Complete order, exact reachable coverage and the actual persistent
certificate all refer to this SAME computed continuation. Its input is a
valid old stored boundary state, not a correct new suffix or history. -/
theorem finish_correct (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V seen : List α) (time fuel : Nat) (h : Tree α) (state : State α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : Ready E r V seen h) (hm : Model state seen h) (hfuel : (remaining V seen).length ≤ fuel) :
    let out := finish succ pred r fuel time state
    Execution.Valid E r seen time out.suffix h ∧
    Ready E r V (seen ++ out.suffix) (run E time out.suffix h) ∧
    Terminal E r (seen ++ out.suffix) (run E time out.suffix h) ∧
    (∀ w, Reachable E r w ↔ w ∈ seen ++ out.suffix) ∧
    Model out.state (seen ++ out.suffix) (run E time out.suffix h) := by
  have hp := finish_projection succ pred r fuel time state
  have hc := IndexedCompletion.finish_correct E succ pred r V seen time fuel h (project state)
    hsucc hsn hpred hclosed hr hm.1 hfuel
  dsimp only at hc
  rw [← hp.1] at hc
  exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,finish_model E succ pred r fuel time state seen h hsucc hsn hm⟩

end DynamicLexBFS.StoredCompletion
