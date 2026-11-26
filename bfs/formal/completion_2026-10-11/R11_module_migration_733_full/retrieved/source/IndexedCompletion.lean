module
public import IndexedMachine

@[expose] public section


/-! Executable indexed continuation. The loop reads a front member,
scans its incoming neighbors for reachability and uses the checked
neighbor pass after a pop. History and seen lists remain specifications. -/
namespace DynamicLexBFS.IndexedCompletion
open History Completion IndexedMachine
variable {α : Type} [DecidableEq α]

structure Result (α : Type) where
  suffix : List α
  machine : Machine α
  charge : Nat

def finish (succ pred : α → List α) (r : α) : Nat → Machine α → Result α
  | 0, machine => ⟨[],machine,0⟩
  | fuel+1, machine =>
    let front := IndexedFront.peek machine.partition
    match front.1 with
    | none => ⟨[],machine,front.2⟩
    | some (_,v) =>
      let reached := IndexedReach.test pred r machine.visited v
      if reached.1 then
        let advanced := advance succ machine v
        let result := finish succ pred r fuel advanced.1
        ⟨v :: result.suffix,result.machine,front.2 + reached.2 + advanced.2 + result.charge + 1⟩
      else ⟨[],machine,front.2 + reached.2⟩

omit [DecidableEq α] in
theorem model_none (machine : Machine α) (seen : List α) (h : Tree α)
    (hm : Model machine seen h) (hp : (IndexedFront.peek machine.partition).1 = none) : fringe h = [] := by
  obtain ⟨cells,order,hvalid,hcells,_⟩ := hm
  have ho := (IndexedFront.peek_none machine.partition cells order hvalid).mp hp
  exact (CellwiseReplay.empty_iff hcells).mp (by simp [ho])

omit [DecidableEq α] in
theorem model_front (machine : Machine α) (seen : List α) (h : Tree α) (c : Nat) (v : α)
    (hm : Model machine seen h) (hp : (IndexedFront.peek machine.partition).1 = some (c,v)) :
    Partition.Front v (fringe h) := by
  obtain ⟨cells,order,hvalid,hcells,_⟩ := hm
  obtain ⟨cs,vs,ho,hC⟩ := IndexedFront.peek_some machine.partition cells order c v hvalid hp
  apply (IndexedSplit.cellwise_front _ _ v hcells).mp
  rw [ho]
  exact ⟨cells c,cs.map cells,rfl,by simp [hC]⟩

omit [DecidableEq α] in
theorem model_seen (machine : Machine α) (seen : List α) (h : Tree α)
    (hm : Model machine seen h) : IndexedReach.Seen machine.visited seen := by
  obtain ⟨_,_,_,_,hs,_⟩ := hm
  exact hs

theorem finish_correct (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V seen : List α) (t fuel : Nat) (h : Tree α) (machine : Machine α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : Ready E r V seen h) (hm : Model machine seen h)
    (hfuel : (remaining V seen).length ≤ fuel) :
    let out := finish succ pred r fuel machine
    Execution.Valid E r seen t out.suffix h ∧
    Ready E r V (seen ++ out.suffix) (run E t out.suffix h) ∧
    Terminal E r (seen ++ out.suffix) (run E t out.suffix h) ∧
    (∀ w, Reachable E r w ↔ w ∈ seen ++ out.suffix) ∧
    Model out.machine (seen ++ out.suffix) (run E t out.suffix h) := by
  induction fuel generalizing seen t h machine with
  | zero =>
    have hempty : remaining V seen = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hfr : fringe h = [] := (ready_empty_fringe E r V seen h hr).mpr hempty
    have ht : Terminal E r seen h := Or.inl (by simp [choose,hfr])
    simpa only [finish,run,List.append_nil] using
      And.intro (show Execution.Valid E r seen t [] h from True.intro)
        ⟨hr,ht,stop_covers E r V seen h hclosed hr ht,hm⟩
  | succ fuel ih =>
    cases hp : (IndexedFront.peek machine.partition).1 with
    | none =>
      have hfr := model_none machine seen h hm hp
      have ht : Terminal E r seen h := Or.inl (by simp [choose,hfr])
      simpa only [finish,hp,run,List.append_nil] using
        And.intro (show Execution.Valid E r seen t [] h from True.intro)
          ⟨hr,ht,stop_covers E r V seen h hclosed hr ht,hm⟩
    | some pair =>
      rcases pair with ⟨c,v⟩
      have hfront := model_front machine seen h c v hm hp
      have hreach := (IndexedReach.test_correct_cost E pred r machine.visited seen v
        (hpred v) (model_seen machine seen h hm)).1
      by_cases hb : (IndexedReach.test pred r machine.visited v).1 = true
      · have hreached := hreach.mp hb
        have ha := advance_correct_cost E succ machine seen h c v t hm hr.members hp (hsucc v) (hsn v)
        have hready := ready_step E r V seen h hr v t hfront hreached
        have hvm := ((ready_front E r V seen h hr v).mp hfront).1
        have hlt : (remaining V (seen ++ [v])).length < (remaining V seen).length := by
          rw [remaining_next,List.length_filter_lt_length_iff_exists]
          exact ⟨v,hvm,by simp⟩
        have hi := ih (seen ++ [v]) (t+1) (History.step E v t h) (advance succ machine v).1
          hready ha.1 (by omega)
        simp only [finish,hp,ite_eq_left hb,Execution.Valid,run]
        refine ⟨⟨hfront,hreached,hi.1⟩,?_⟩
        simpa only [List.append_assoc,List.singleton_append] using hi.2
      · have hnot : ¬Execution.Reached E r seen v := fun he => hb (hreach.mpr he)
        have hcov := CellwiseReplay.front_stop_covers E r V seen h hclosed hr v hfront hnot
        have ht := CellwiseReplay.coverage_terminal E r V seen h hr hcov
        simpa only [finish,hp,ite_eq_right hb,run,List.append_nil] using
          And.intro (show Execution.Valid E r seen t [] h from True.intro) ⟨hr,ht,hcov,hm⟩

end DynamicLexBFS.IndexedCompletion
