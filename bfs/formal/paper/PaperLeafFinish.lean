module
public import PaperLeafStep

@[expose] public section

/-! S03.cost, LEX:thm:complexity: a complete word/request meter for the SAME
resumed suffix procedure. Fuel and all unsuccessful exits are included.
The old selected counter is used only after universal normalization has
been proved, and its suffix-degree bound comes from the graph invariant. -/
namespace DynamicLexBFS.PaperLeafFinish
open PaperVerifierMeter History Completion
variable {α : Type} [DecidableEq α]

def finish (succ pred : α → List α) (r : α) :
    Nat → Nat → LeafMachine.State α → Result (List α × LeafMachine.State α)
  | 0,_,state => ⟨([],state),64,0⟩
  | fuel+1,time,state =>
    let front := PaperRecordingFront.peek state.base.partition
    match front.value with
    | none => ⟨([],state),front.words+64,front.requests⟩
    | some (source,v) =>
      let reached := PaperLeafReach.test pred r state.visited v
      if reached.value then
        let advanced := PaperLeafStep.advance succ state source v time
        let out := finish succ pred r fuel (time+1) advanced.value
        ⟨(v::out.value.1,out.value.2),
          front.words+reached.words+advanced.words+out.words+64,
          front.requests+reached.requests+advanced.requests+out.requests⟩
      else ⟨([],state),front.words+reached.words+64,front.requests+reached.requests⟩

theorem finish_refines (succ pred : α → List α) (r : α) (fuel time : Nat)
    (state : LeafMachine.State α) :
    (finish succ pred r fuel time state).value=
        ((LeafCompletion.finish succ pred r fuel time state).suffix,
         (LeafCompletion.finish succ pred r fuel time state).state) ∧
      units (finish succ pred r fuel time state) ≤
        131072*(LeafCompletion.finish succ pred r fuel time state).charge+64 := by
  induction fuel generalizing time state with
  | zero => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | succ fuel ih =>
    have hp := PaperRecordingFront.peek_refines state.base.partition
    have hc := PaperLeafReach.peek_charge_positive state.base.partition
    cases hf : (IndexedFront.peek state.base.partition).1 with
    | none =>
      refine ⟨?_,?_⟩
      · simp only [finish,hp.1,hf,LeafCompletion.finish]
      · simp only [finish,hp.1,hf,LeafCompletion.finish,units]
        simp only [units] at hp
        omega
    | some pair =>
      rcases pair with ⟨source,v⟩
      have ht := PaperLeafReach.test_refines pred r state.visited v
      by_cases hb : (IndexedReach.test pred r state.visited v).1=true
      · have ha := PaperLeafStep.advance_refines succ state source v time
        have hn := PaperLeafStep.advance_normalizes succ state source v time
        have hi := ih (time+1) (LeafMachine.advance succ state source v time).1
        refine ⟨?_,?_⟩
        · simp only [finish,hp.1,hf,ht.1,ite_eq_left hb,ha.1,LeafCompletion.finish,hi.1]
        · simp only [finish,hp.1,hf,ht.1,ite_eq_left hb,ha.1,LeafCompletion.finish,units]
          simp only [units] at hp ht hn hi
          omega
      · refine ⟨?_,?_⟩
        · simp only [finish,hp.1,hf,ht.1,ite_eq_right hb,LeafCompletion.finish]
        · simp only [finish,hp.1,hf,ht.1,ite_eq_right hb,LeafCompletion.finish,units]
          simp only [units] at hp ht
          omega

theorem correct_client_bound (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V seen : List α) (time fuel : Nat) (h : Tree α) (state : LeafMachine.State α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w=true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v=true) (hclosed : Closed E V)
    (hr : Ready E r V seen h) (hm : LeafMachine.Model state seen h)
    (hfuel : (remaining V seen).length ≤ fuel) :
    let out := finish succ pred r fuel time state
    Execution.Valid E r seen time out.value.1 h ∧
    Ready E r V (seen++out.value.1) (run E time out.value.1 h) ∧
    Terminal E r (seen++out.value.1) (run E time out.value.1 h) ∧
    (∀ w, Reachable E r w ↔ w ∈ seen++out.value.1) ∧
    LeafMachine.Model out.value.2 (seen++out.value.1) (run E time out.value.1 h) ∧
    units out ≤ 8388608*((remaining V seen).length+
      IndexedCost.mass (fun v => (succ v).length) (remaining V seen)+
      IndexedCost.mass (fun v => (pred v).length) (remaining V seen)+1) := by
  have hp := finish_refines succ pred r fuel time state
  have hcorrect := LeafCompletion.finish_correct_cost E succ pred r V seen time fuel h state
    hsucc hsn hpred hclosed hr hm hfuel
  dsimp only
  rw [hp.1]
  refine ⟨hcorrect.1,hcorrect.2.1,hcorrect.2.2.1,hcorrect.2.2.2.1,hcorrect.2.2.2.2.1,?_⟩
  have hc := hcorrect.2.2.2.2.2
  omega

end DynamicLexBFS.PaperLeafFinish
