module
public import LeafMachine
public import StoredCost

@[expose] public section

/-! Complete recorded continuation with maintained leaf lookup. Projection
and the exact extra charge are equations between executable programs. -/
namespace DynamicLexBFS.LeafCompletion
open History Completion LeafMachine IndexedCost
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

theorem finish_projection (succ pred : α → List α) (r : α) (fuel time : Nat) (state : State α) :
    (finish succ pred r fuel time state).suffix =
      (StoredCompletion.finish succ pred r fuel time (project state)).suffix ∧
    project (finish succ pred r fuel time state).state =
      (StoredCompletion.finish succ pred r fuel time (project state)).state ∧
    (finish succ pred r fuel time state).charge =
      (StoredCompletion.finish succ pred r fuel time (project state)).charge +
        5 * (finish succ pred r fuel time state).suffix.length := by
  induction fuel generalizing time state with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ fuel ih =>
    cases hp : (IndexedFront.peek state.base.partition).1 with
    | none =>
      have hp' : (IndexedFront.peek (project state).base.partition).1 = none := hp
      simp only [finish,StoredCompletion.finish,hp,hp']
      simp [project]
    | some pair =>
      rcases pair with ⟨source,v⟩
      have hp' : (IndexedFront.peek (project state).base.partition).1 = some (source,v) := hp
      by_cases hb : (IndexedReach.test pred r state.visited v).1 = true
      · have hi := ih (time+1) (advance succ state source v time).1
        have ha := advance_projection succ state source v time
        rw [ha.1] at hi
        have hb' : (IndexedReach.test pred r (project state).visited v).1 = true := hb
        simp only [finish,StoredCompletion.finish,hp,hp',ite_eq_left hb,ite_eq_left hb']
        refine ⟨congrArg (List.cons v) hi.1,hi.2.1,?_⟩
        simp only [List.length_cons,hi.2.2,ha.2]
        dsimp only [project]
        omega
      · have hb' : ¬ (IndexedReach.test pred r (project state).visited v).1 = true := hb
        simp only [finish,StoredCompletion.finish,hp,hp',ite_eq_right hb,ite_eq_right hb']
        simp [project]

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

theorem finish_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V seen : List α) (time fuel : Nat) (h : Tree α) (state : State α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : Ready E r V seen h) (hm : Model state seen h) (hfuel : (remaining V seen).length ≤ fuel) :
    let out := finish succ pred r fuel time state
    Execution.Valid E r seen time out.suffix h ∧
    Ready E r V (seen ++ out.suffix) (run E time out.suffix h) ∧
    Terminal E r (seen ++ out.suffix) (run E time out.suffix h) ∧
    (∀ w, Reachable E r w ↔ w ∈ seen ++ out.suffix) ∧
    Model out.state (seen ++ out.suffix) (run E time out.suffix h) ∧
    out.charge ≤ 50 * mass (fun v => (succ v).length) (remaining V seen) +
      2 * mass (fun v => (pred v).length) (remaining V seen) + 45 * (remaining V seen).length + 6 := by
  have hp := finish_projection succ pred r fuel time state
  have hmodel := model_project state seen h hm
  have hc := StoredCompletion.finish_correct E succ pred r V seen time fuel h (project state)
    hsucc hsn hpred hclosed hr hmodel hfuel
  have hcost := StoredCost.finish_linear_charge E succ pred r V seen time fuel h (project state)
    hsucc hsn hpred hr hmodel
  dsimp only at hc
  rw [← hp.1] at hc
  have hunique := List.nodup_append.mp hc.2.1.unique
  have hsubset : (finish succ pred r fuel time state).suffix ⊆ remaining V seen := by
    intro v hv
    apply (mem_remaining V seen v).mpr
    refine ⟨hc.2.1.subset (List.mem_append_right seen hv),?_⟩
    exact fun hs => hunique.2.2 v hs v hv rfl
  have hlength := hunique.2.1.length_le_of_subset hsubset
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,
    finish_model E succ pred r fuel time state seen h hsucc hsn hm,?_⟩
  rw [hp.2.2]
  omega

end DynamicLexBFS.LeafCompletion
