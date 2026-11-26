module
public import StoredFocus

@[expose] public section

namespace DynamicLexBFS.NamedReplay
open History
variable {α : Type} [DecidableEq α]

def rowWork (succ : α → List α) (order : List α) : Nat :=
  (order.map (fun v => (succ v).length)).sum

def advance (succ : α → List α) (state : StoredMachine.State α) (v : α) (time : Nat) :
    Option (StoredMachine.State α) × Nat :=
  let focused := StoredFocus.focus state v
  match focused.1 with
  | none => (none,focused.2.2+1)
  | some source =>
      let next := StoredMachine.advance succ focused.2.1 source v time
      (some next.1,focused.2.2+next.2+1)

theorem advance_correct_cost (E : α → α → Bool) (succ : α → List α)
    (state : StoredMachine.State α) (seen : List α) (h : Tree α) (v : α) (time : Nat)
    (hm : StoredMachine.Model state seen h) (hf : Partition.Front v (fringe h))
    (ha : ∀ w, w ∈ succ v ↔ E v w = true) (hn : (succ v).Nodup) :
    ∃ next, (advance succ state v time).1 = some next ∧
      StoredMachine.Model next (seen ++ [v]) (History.step E v time h) ∧
      (advance succ state v time).2 ≤ 50*(succ v).length+53 := by
  obtain ⟨source,hs,hfocused,hpeek,hcost⟩ := StoredFocus.focus_correct_cost state seen h v hm hf
  have ha' := StoredMachine.advance_correct_cost E succ (StoredFocus.focus state v).2.1
    seen h source v time hfocused (congrArg Prod.fst hpeek) ha hn
  refine ⟨(StoredMachine.advance succ (StoredFocus.focus state v).2.1 source v time).1,?_,ha'.1,?_⟩
  · simp only [advance,hs]
  · simp only [advance,hs]
    rw [hcost]
    have hbound := ha'.2.2
    omega

def replay (succ : α → List α) : Nat → List α → StoredMachine.State α →
    Option (StoredMachine.State α) × Nat
  | _,[],state => (some state,1)
  | time,v :: vs,state =>
      let first := advance succ state v time
      match first.1 with
      | none => (none,first.2+1)
      | some next =>
          let tail := replay succ (time+1) vs next
          (tail.1,first.2+tail.2+1)

theorem replay_cons (succ : α → List α) (time : Nat) (v : α) (vs : List α)
    (state next : StoredMachine.State α) (hs : (advance succ state v time).1 = some next) :
    replay succ time (v :: vs) state =
      let tail := replay succ (time+1) vs next
      (tail.1,(advance succ state v time).2+tail.2+1) := by
  simp only [replay,hs]

theorem replay_correct_cost (E : α → α → Bool) (succ : α → List α) (r : α)
    (state : StoredMachine.State α) (seen order : List α) (h : Tree α) (time : Nat)
    (hm : StoredMachine.Model state seen h) (hv : Execution.Valid E r seen time order h)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hn : ∀ v, (succ v).Nodup) :
    ∃ next, (replay succ time order state).1 = some next ∧
      StoredMachine.Model next (seen ++ order) (run E time order h) ∧
      (replay succ time order state).2 ≤ 50*rowWork succ order+54*order.length+1 := by
  induction order generalizing state seen h time with
  | nil =>
    refine ⟨state,rfl,?_,?_⟩
    · simpa only [List.append_nil,run] using hm
    · exact Nat.le_refl 1
  | cons v vs ih =>
    obtain ⟨middle,hs,hmiddle,hcost⟩ := advance_correct_cost E succ state seen h v time hm hv.1 (ha v) (hn v)
    obtain ⟨last,ht,hlast,htcost⟩ := ih middle (seen ++ [v]) (History.step E v time h)
      (time+1) hmiddle hv.2.2
    refine ⟨last,?_,?_,?_⟩
    · rw [replay_cons succ time v vs state middle hs]
      exact ht
    · simpa only [List.append_assoc,List.singleton_append,run] using hlast
    · rw [replay_cons succ time v vs state middle hs]
      change (advance succ state v time).2+(replay succ (time+1) vs middle).2+1 ≤ _
      simp only [rowWork,List.map_cons,List.sum_cons,List.length_cons] at htcost ⊢
      omega

end DynamicLexBFS.NamedReplay
