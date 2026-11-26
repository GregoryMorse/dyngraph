module
public import OrdinaryBFSLayerOffer

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Record the first successful occurrence of each eligible
neighbor of one emitted vertex. The record is a proof witness for the
executed scan and describes the order of pending children. -/
namespace DynamicLexBFS.OrdinaryBFSLayerScan
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan OrdinaryBFSLayerOffer
variable {α : Type} [DecidableEq α]

def push (s : Queues α) (q v : α) (parent : α → Option α) : Queues α :=
  schedule s q v 0 none (decide (parent v = some q))

def record (q : α) (parent : α → Option α) : Queues α → List α → Queues α
  | s, [] => s
  | s, v::vs => record q parent (push s q v parent) vs

def nonchildren (parent : α → Option α) (q : α) (xs : List α) : List α :=
  xs.filter (fun v => decide (parent v ≠ some q))

theorem scheduled_push (s : Queues α) (q v : α) (lvl : Nat) (depth : Option Nat)
    (parent : α → Option α) (future : depth ≠ some lvl) :
    schedule s q v lvl depth (decide (parent v = some q)) = push s q v parent := by
  by_cases own : parent v = some q <;> simp [schedule,push,future,own]

theorem push_here (s : Queues α) (q v : α) (parent : α → Option α) : (push s q v parent).here = s.here := by
  by_cases own : parent v = some q <;> simp [push,schedule,own]

theorem record_here (s : Queues α) (q : α) (parent : α → Option α) (xs : List α) :
    (record q parent s xs).here = s.here := by
  induction xs generalizing s with
  | nil => rfl
  | cons v vs ih => exact (ih (push s q v parent)).trans (push_here s q v parent)

theorem record_elsewhere (s : Queues α) (q p : α) (parent : α → Option α) (xs : List α) (different : p ≠ q) :
    (record q parent s xs).later p = s.later p := by
  induction xs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    rw [record,ih]
    by_cases own : parent v = some q <;> simp [push,schedule,own,setRow,different]

theorem record_row (s : Queues α) (q : α) (parent : α → Option α) (xs : List α) :
    (record q parent s xs).later q =
      if xs = [] then s.later q else some (bucket s.later q ++ nonchildren parent q xs) := by
  induction xs generalizing s with
  | nil => simp [record]
  | cons v vs ih =>
    rw [record,ih]
    by_cases own : parent v = some q
    · cases vs <;> simp [push,schedule,own,setRow,bucket,nonchildren]
    · cases vs <;> simp [push,schedule,own,setRow,bucket,nonchildren,List.append_assoc]

theorem record_exclude (s : Queues α) (q v : α) (parent : α → Option α) (xs : List α) :
    (record q parent s xs).exclude v = true ↔ s.exclude v = true ∨ v ∈ xs := by
  induction xs generalizing s with
  | nil => simp [record]
  | cons w ws ih =>
    rw [record,ih]
    have tag : (push s q w parent).exclude = mark s.exclude w := schedule_marks s q w 0 none _
    rw [tag]
    by_cases same : v = w <;> simp [mark,same]

theorem record_monitor (s : Queues α) (q v : α) (parent : α → Option α) (xs : List α) :
    (record q parent s xs).monitor v = true ↔ s.monitor v = true ∨ (v ∈ xs ∧ parent v = some q) := by
  induction xs generalizing s with
  | nil => simp [record]
  | cons w ws ih =>
    rw [record,ih]
    by_cases same : v = w
    · subst w
      by_cases own : parent v = some q <;> simp [push,schedule,own,mark]
    · by_cases own : parent w = some q <;> simp [push,schedule,own,mark,same]

structure NewHits (s : Queues α) (select : α → Bool) (seen hits : List α) : Prop where
  nodup : hits.Nodup
  inOrder : hits.Sublist seen
  exact : ∀ v, v ∈ hits ↔ v ∈ seen ∧ s.exclude v = false ∧ select v = true

theorem scan_record (base before : Numbering α) (done row : List α) (s : Queues α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q : α) (lvl : Nat)
    (out : ScanResult α) (written : Prefix base before done) (fresh : q ∉ done)
    (positive : ∀ p i, (place before q).index p = some i → 0 < i)
    (future : ∀ v ∈ row, s.exclude v = false →
      eligible depth parent q lvl (done ++ [q]) (bucket s.here owner) v = true → depth v ≠ some lvl)
    (run : scanRow (place before q) depth parent owner q lvl s row = some out) :
    ∃ hits, NewHits s (eligible depth parent q lvl (done ++ [q]) (bucket s.here owner)) row hits ∧
      out.queues = record q parent s hits := by
  let n := place before q
  induction row generalizing s out with
  | nil =>
    cases run
    exact ⟨[],⟨by simp,List.Sublist.refl _,by simp⟩,rfl⟩
  | cons v vs ih =>
    cases first : offer s n depth parent owner q v lvl with
    | none => simp [scanRow,n,first] at run
    | some t =>
      cases rest : scanRow n depth parent owner q lvl t vs with
      | none => simp [scanRow,n,first,rest] at run
      | some tail =>
        have step := offer_decision base before done s t depth parent owner q v lvl written fresh positive first
        simp [scanRow,n,first,rest] at run
        cases run
        let selected := eligible depth parent q lvl (done ++ [q]) (bucket s.here owner)
        by_cases hit : s.exclude v = false ∧ selected v = true
        · have late := future v (by simp) hit.1 hit.2
          have eq : t = push s q v parent := by
            rw [scheduled_push s q v lvl (depth v) parent late] at step
            exact step.trans (ite_eq_left hit)
          have fixed : t.here = s.here := eq ▸ push_here s q v parent
          have tag : t.exclude = mark s.exclude v := by rw [eq]; exact schedule_marks s q v 0 none _
          obtain ⟨later,picked,shape⟩ := ih t tail (by
            intro w mem unmarked take
            apply future w (List.mem_cons_of_mem v mem)
            · rw [tag] at unmarked
              by_cases equal : w = v
              · simp [mark,equal] at unmarked
              · simpa [mark,equal] using unmarked
            · simpa only [fixed] using take) rest
          have facts : NewHits t selected vs later := by simpa only [fixed] using picked
          have noRepeat : v ∉ later := by
            intro mem
            have off := ((facts.exact v).mp mem).2.1
            simp [tag,mark] at off
          refine ⟨v::later,⟨List.nodup_cons.mpr ⟨noRepeat,facts.nodup⟩,facts.inOrder.cons_cons _,?_⟩,?_⟩
          · intro w
            by_cases same : w = v
            · subst w
              simp [hit.1,hit.2,selected]
            · simp [same,facts.exact,tag,mark,selected]
          · simpa only [record,eq] using shape
        · have eq : t = s := step.trans (ite_eq_right hit)
          clear step
          subst t
          obtain ⟨later,picked,shape⟩ :=
            ih s tail (fun w mem => future w (List.mem_cons_of_mem v mem)) rest
          refine ⟨later,⟨picked.nodup,picked.inOrder.cons _,?_⟩,shape⟩
          intro w
          rw [picked.exact]
          by_cases same : w = v
          · subst w
            simp [show ¬(s.exclude v = false ∧
              eligible depth parent q lvl (done ++ [q]) (bucket s.here owner) v = true) from hit]
          · simp [same]

end DynamicLexBFS.OrdinaryBFSLayerScan
