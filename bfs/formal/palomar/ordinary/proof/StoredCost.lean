module
public import StoredCompletion

@[expose] public section

/-! Same-program suffix-sensitive selected charge for the continuation
that records its persistent certificate and cell map. Input preparation,
leaf/rest and auxiliary indices, reclamation and physical representation
time remain separate obligations. -/
namespace DynamicLexBFS.StoredCost
open History Completion StoredMachine IndexedCost
variable {α : Type} [DecidableEq α]

def vertexCharge (succ pred : α → List α) (v : α) :=
  50 * (succ v).length + 2 * (pred v).length + 40

theorem finish_charge_bound (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V seen : List α) (time fuel : Nat) (h : Tree α) (state : State α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true)
    (hr : Ready E r V seen h) (hm : Model state seen h) :
    (StoredCompletion.finish succ pred r fuel time state).charge ≤
      mass (vertexCharge succ pred) (remaining V seen) + 6 := by
  induction fuel generalizing time state seen h with
  | zero => simp [StoredCompletion.finish]
  | succ fuel ih =>
    have hpeek : (IndexedFront.peek state.base.partition).2 ≤ 4 :=
      IndexedCost.peek_charge (project state) seen h hm.1
    cases hp : (IndexedFront.peek state.base.partition).1 with
    | none =>
      simp only [StoredCompletion.finish,hp]
      omega
    | some pair =>
      rcases pair with ⟨source,v⟩
      have hfront := IndexedCompletion.model_front (project state) seen h source v hm.1 hp
      have hvm := ((ready_front E r V seen h hr v).mp hfront).1
      have hreach := IndexedReach.test_correct_cost E pred r state.visited seen v
        (hpred v) (IndexedCompletion.model_seen (project state) seen h hm.1)
      by_cases hb : (IndexedReach.test pred r state.visited v).1 = true
      · have hreached := hreach.1.mp hb
        have ha := advance_correct_cost E succ state seen h source v time hm hp (hsucc v) (hsn v)
        have hready := ready_step E r V seen h hr v time hfront hreached
        have hi := ih (seen ++ [v]) (time+1) (History.step E v time h)
          (advance succ state source v time).1 hready ha.1
        have hdrop := remove_mass (vertexCharge succ pred) (remaining V seen) v hvm
        rw [← remaining_next] at hdrop
        simp only [StoredCompletion.finish,hp,ite_eq_left hb]
        have ht := hreach.2
        have hadvance := ha.2.2
        change (50 * (succ v).length + 2 * (pred v).length + 40) +
          mass (vertexCharge succ pred) (remaining V (seen ++ [v])) ≤
          mass (vertexCharge succ pred) (remaining V seen) at hdrop
        omega
      · have hmember := member_mass (vertexCharge succ pred) (remaining V seen) v hvm
        have ht := hreach.2
        simp only [StoredCompletion.finish,hp,ite_eq_right hb]
        change 50 * (succ v).length + 2 * (pred v).length + 40 ≤
          mass (vertexCharge succ pred) (remaining V seen) at hmember
        omega

omit [DecidableEq α] in
theorem mass_formula (succ pred : α → List α) (xs : List α) :
    mass (vertexCharge succ pred) xs =
      50 * mass (fun v => (succ v).length) xs +
      2 * mass (fun v => (pred v).length) xs + 40 * xs.length := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp only [mass,vertexCharge,ih,List.length_cons]; omega

theorem finish_linear_charge (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V seen : List α) (time fuel : Nat) (h : Tree α) (state : State α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true)
    (hr : Ready E r V seen h) (hm : Model state seen h) :
    (StoredCompletion.finish succ pred r fuel time state).charge ≤
      50 * mass (fun v => (succ v).length) (remaining V seen) +
      2 * mass (fun v => (pred v).length) (remaining V seen) +
      40 * (remaining V seen).length + 6 := by
  simpa only [mass_formula] using
    finish_charge_bound E succ pred r V seen time fuel h state hsucc hsn hpred hr hm

/-- Correct complete suffix, actual stored history and selected charge
are proved together for the same program and the same old boundary state. -/
theorem finish_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V seen : List α) (time fuel : Nat) (h : Tree α) (state : State α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : Ready E r V seen h) (hm : Model state seen h) (hfuel : (remaining V seen).length ≤ fuel) :
    let out := StoredCompletion.finish succ pred r fuel time state
    Execution.Valid E r seen time out.suffix h ∧
    Terminal E r (seen ++ out.suffix) (run E time out.suffix h) ∧
    (∀ w, Reachable E r w ↔ w ∈ seen ++ out.suffix) ∧
    Model out.state (seen ++ out.suffix) (run E time out.suffix h) ∧
    out.charge ≤ 50 * mass (fun v => (succ v).length) (remaining V seen) +
      2 * mass (fun v => (pred v).length) (remaining V seen) + 40 * (remaining V seen).length + 6 := by
  have hc := StoredCompletion.finish_correct E succ pred r V seen time fuel h state hsucc hsn hpred hclosed hr hm hfuel
  exact ⟨hc.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2,
    finish_linear_charge E succ pred r V seen time fuel h state hsucc hsn hpred hr hm⟩

end DynamicLexBFS.StoredCost
