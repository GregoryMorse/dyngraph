module
public import IndexedCompletion

@[expose] public section


/-! Charge the SAME indexed continuation against only the initially
remaining vertices and their adjacency lists. No retained-prefix scan,
correct final suffix or desired total cost is assumed. Physical allocator,
reclamation and certificate-recording costs remain separate obligations. -/
namespace DynamicLexBFS.IndexedCost
open History Completion IndexedMachine
variable {α : Type} [DecidableEq α]

def mass (weight : α → Nat) : List α → Nat
  | [] => 0
  | v :: vs => weight v + mass weight vs

omit [DecidableEq α] in
theorem filter_mass_le (weight : α → Nat) (keep : α → Bool) (xs : List α) :
    mass weight (xs.filter keep) ≤ mass weight xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons v vs ih =>
    cases he : keep v <;> simp only [List.filter_cons,he,Bool.false_eq_true,ite_false,ite_true,mass] <;> omega

theorem remove_mass (weight : α → Nat) (xs : List α) (v : α) (hv : v ∈ xs) :
    weight v + mass weight (xs.filter (fun w => w != v)) ≤ mass weight xs := by
  induction xs with
  | nil => simp at hv
  | cons w ws ih =>
    by_cases hw : w = v
    · subst w
      have h := filter_mass_le weight (fun w => w != v) ws
      simp only [List.filter_cons,bne_self_eq_false,Bool.false_eq_true,ite_false,mass]
      omega
    · have ht : v ∈ ws := (List.mem_cons.mp hv).resolve_left (Ne.symm hw)
      have h := ih ht
      have hb : (w != v) = true := by simp [hw]
      simp only [List.filter_cons,hb,ite_true,mass]
      omega

omit [DecidableEq α] in
theorem member_mass (weight : α → Nat) (xs : List α) (v : α) (hv : v ∈ xs) : weight v ≤ mass weight xs := by
  induction xs with
  | nil => simp at hv
  | cons w ws ih =>
    rcases List.mem_cons.mp hv with he | hv
    · simp only [mass,← he]
      omega
    · have h := ih hv
      simp only [mass]
      omega

def vertexCharge (succ pred : α → List α) (v : α) := 40 * (succ v).length + 2 * (pred v).length + 26

omit [DecidableEq α] in
theorem peek_charge (machine : Machine α) (seen : List α) (h : Tree α)
    (hm : Model machine seen h) : (IndexedFront.peek machine.partition).2 ≤ 4 := by
  obtain ⟨cells,order,hvalid,_⟩ := hm
  cases order with
  | nil => simp [IndexedFront.peek_empty machine.partition cells hvalid]
  | cons c cs =>
    have hn := (hvalid.live c).mpr (by simp)
    cases he : cells c with
    | nil => exact False.elim (hn he)
    | cons v vs => simp [IndexedFront.peek_front machine.partition cells c cs v vs hvalid he]

theorem finish_charge_bound (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V seen : List α) (t fuel : Nat) (h : Tree α) (machine : Machine α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true)
    (hr : Ready E r V seen h) (hm : Model machine seen h) :
    (IndexedCompletion.finish succ pred r fuel machine).charge ≤
      mass (vertexCharge succ pred) (remaining V seen) + 6 := by
  induction fuel generalizing seen t h machine with
  | zero => simp [IndexedCompletion.finish]
  | succ fuel ih =>
    have hpeek := peek_charge machine seen h hm
    cases hp : (IndexedFront.peek machine.partition).1 with
    | none =>
      simp only [IndexedCompletion.finish,hp]
      omega
    | some pair =>
      rcases pair with ⟨c,v⟩
      have hfront := IndexedCompletion.model_front machine seen h c v hm hp
      have hvm := ((ready_front E r V seen h hr v).mp hfront).1
      have hreach := IndexedReach.test_correct_cost E pred r machine.visited seen v
        (hpred v) (IndexedCompletion.model_seen machine seen h hm)
      by_cases hb : (IndexedReach.test pred r machine.visited v).1 = true
      · have hreached := hreach.1.mp hb
        have ha := advance_correct_cost E succ machine seen h c v t hm hr.members hp (hsucc v) (hsn v)
        have hready := ready_step E r V seen h hr v t hfront hreached
        have hi := ih (seen ++ [v]) (t+1) (History.step E v t h) (advance succ machine v).1 hready ha.1
        have hdrop := remove_mass (vertexCharge succ pred) (remaining V seen) v hvm
        rw [← remaining_next] at hdrop
        simp only [IndexedCompletion.finish,hp,ite_eq_left hb]
        have ht := hreach.2
        have hadvance := ha.2.2
        change (40 * (succ v).length + 2 * (pred v).length + 26) +
          mass (vertexCharge succ pred) (remaining V (seen ++ [v])) ≤
          mass (vertexCharge succ pred) (remaining V seen) at hdrop
        omega
      · have hmember := member_mass (vertexCharge succ pred) (remaining V seen) v hvm
        have ht := hreach.2
        simp only [IndexedCompletion.finish,hp,ite_eq_right hb]
        change 40 * (succ v).length + 2 * (pred v).length + 26 ≤
          mass (vertexCharge succ pred) (remaining V seen) at hmember
        omega

omit [DecidableEq α] in
theorem mass_formula (succ pred : α → List α) (xs : List α) :
    mass (vertexCharge succ pred) xs =
      40 * mass (fun v => (succ v).length) xs +
      2 * mass (fun v => (pred v).length) xs + 26 * xs.length := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp only [mass,vertexCharge,ih,List.length_cons]; omega

theorem finish_linear_charge (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V seen : List α) (t fuel : Nat) (h : Tree α) (machine : Machine α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true)
    (hr : Ready E r V seen h) (hm : Model machine seen h) :
    (IndexedCompletion.finish succ pred r fuel machine).charge ≤
      40 * mass (fun v => (succ v).length) (remaining V seen) +
      2 * mass (fun v => (pred v).length) (remaining V seen) +
      26 * (remaining V seen).length + 6 := by
  simpa only [mass_formula] using finish_charge_bound E succ pred r V seen t fuel h machine hsucc hsn hpred hr hm

end DynamicLexBFS.IndexedCost
