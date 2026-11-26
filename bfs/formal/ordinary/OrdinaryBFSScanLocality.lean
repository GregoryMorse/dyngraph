module
public import OrdinaryBFSCountedChildren

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. An emitted child's adjacency scan can touch its own
bucket and monitor its own children. A previously excluded vertex
retains its monitor bit. -/
namespace DynamicLexBFS.OrdinaryBFSScanLocality
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan
open OrdinaryBFSInsertionScanFrame OrdinaryBFSParentBody OrdinaryBFSCountedChildren
variable {α : Type} [DecidableEq α]

structure Local (before after : Queues α) (parent : α → Option α) (q : α) : Prop where
  here : ∀ p, p ≠ q → after.here p = before.here p
  excluded : ∀ v, before.exclude v = true → after.exclude v = true
  monitor : ∀ v, before.exclude v = true ∨ parent v ≠ some q → after.monitor v = before.monitor v

omit [DecidableEq α] in
theorem local_refl (s : Queues α) (parent : α → Option α) (q : α) :
    Local s s parent q := ⟨fun _ _ => rfl,fun _ h => h,fun _ _ => rfl⟩

omit [DecidableEq α] in
theorem local_trans (s t u : Queues α) (parent : α → Option α) (q : α)
    (first : Local s t parent q) (second : Local t u parent q) : Local s u parent q := by
  refine ⟨fun p ne => (second.here p ne).trans (first.here p ne),
    fun p marked => second.excluded p (first.excluded p marked),?_⟩
  intro v protects
  have remains := protects.imp (first.excluded v) id
  exact (second.monitor v remains).trans (first.monitor v protects)

theorem offer_local (s t : Queues α) (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner q v : α) (lvl : Nat) (run : offer s n depth parent owner q v lvl = some t) :
    Local s t parent q := by
  by_cases ignored : v = q ∨ s.exclude v = true
  · have same : s = t := by simpa [offer,ignored] using run
    subst t
    exact local_refl s parent q
  rcases offer_outcome s t n depth parent owner q v lvl run with idle | changed
  · subst t
    exact local_refl s parent q
  · subst t
    have unmarked : s.exclude v ≠ true := fun marked => ignored (Or.inr marked)
    refine ⟨?_,?_,?_⟩
    · intro p different
      by_cases level : depth v = some lvl <;> by_cases same : parent v = some q <;>
        simp [schedule,level,same,setRow,different]
    · intro w marked
      rw [schedule_marks]
      by_cases same : w = v <;> simp [mark,same,marked]
    · intro w protects
      by_cases level : depth v = some lvl
      · simp [schedule,level]
      · by_cases same : parent v = some q
        · by_cases hit : w = v
          · subst w
            exact False.elim (protects.elim unmarked (fun different => different same))
          · simp [schedule,level,same,mark,hit]
        · simp [schedule,level,same]

theorem scan_local (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner q : α) (lvl : Nat) (seen : List α) (s : Queues α) (out : ScanResult α)
    (run : scanRow n depth parent owner q lvl s seen = some out) : Local s out.queues parent q := by
  induction seen generalizing s out with
  | nil =>
    cases run
    exact local_refl s parent q
  | cons v vs ih =>
    cases first : offer s n depth parent owner q v lvl with
    | none => simp [scanRow,first] at run
    | some t =>
      cases rest : scanRow n depth parent owner q lvl t vs with
      | none => simp [scanRow,first,rest] at run
      | some final =>
        simp [scanRow,first,rest] at run
        cases run
        exact local_trans s t final.queues parent q (offer_local s t n depth parent owner q v lvl first)
          (ih t final rest)

theorem emitted_queue_local (succ : α → List α) (r owner v : α) (lvl : Nat) (s : State α) (out : Result α)
    (run : emitChild succ r owner v lvl s = some out) : Local s.queues out.state.queues out.state.tree.parent v := by
  let picked := decide (v ∈ bucket s.queues.here owner)
  let watched := s.queues.monitor v
  let changed := OrdinaryBFSChildEdit.edit r s.tree owner v lvl picked watched
  let n := place s.numbering v
  change (if (picked || watched) = true then
    (scanRow n changed.1.level changed.1.parent owner v lvl s.queues (succ v)).map
      (fun item => (⟨⟨changed.1,n,item.queues⟩,1,item.inspected,changed.2⟩ : Result α))
    else some ⟨⟨changed.1,n,s.queues⟩,1,0,changed.2⟩) = some out at run
  by_cases active : (picked || watched) = true
  · rw [ite_eq_left active] at run
    cases scanned : scanRow n changed.1.level changed.1.parent owner v lvl s.queues (succ v) with
    | none => simp [scanned] at run
    | some stats =>
      simp only [scanned,Option.map_some,Option.some.injEq] at run
      subst out
      exact scan_local n changed.1.level changed.1.parent owner v lvl (succ v) s.queues stats scanned
  · rw [ite_eq_right active] at run
    cases run
    exact local_refl s.queues changed.1.parent v

end DynamicLexBFS.OrdinaryBFSScanLocality
