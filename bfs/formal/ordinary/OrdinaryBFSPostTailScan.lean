module
public import OrdinaryBFSFirstLayerTree

@[expose] public section

set_option autoImplicit false

/-! BFS:23–24. The old tail children are emitted with only numbering
writes. The head's subsequent adjacency scan can create later offers,
while its current-layer bucket table is preserved. -/
namespace DynamicLexBFS.OrdinaryBFSPostTailScan
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSParentBody OrdinaryBFSParentLoop
open OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan OrdinaryBFSInsertionScanFrame
open OrdinaryBFSInsertionWindow OrdinaryBFSFirstLayerTree OrdinaryBFSChildEdit
variable {α : Type} [DecidableEq α]

theorem offer_keeps_here (s t : Queues α) (n : Numbering α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q v : α) (lvl : Nat)
    (apart : depth v = some lvl → parent v ≠ some q)
    (out : offer s n depth parent owner q v lvl = some t) : t.here = s.here := by
  by_cases same : depth v = some lvl
  · have nParent := apart same
    have noJump : ¬lvl+1 < lvl := by omega
    have noLower : lvl ≠ lvl+1 := by omega
    have quiet : offer s n depth parent owner q v lvl = some s := by simp [offer,same,nParent,noJump,noLower]
    have settled : t = s := Option.some.inj (out.symm.trans quiet)
    rw [settled]
  · rcases offer_outcome s t n depth parent owner q v lvl out with idle | work
    · rw [idle]
    · rw [work]
      by_cases chosen : parent v = some q <;> simp [schedule,same,chosen]

theorem scan_keeps_here (s : Queues α) (n : Numbering α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q : α) (lvl : Nat)
    (row : List α) (out : ScanResult α) (apart : ∀ v ∈ row, depth v = some lvl → parent v ≠ some q)
    (run : scanRow n depth parent owner q lvl s row = some out) : out.queues.here = s.here := by
  induction row generalizing s out with
  | nil => cases run; rfl
  | cons v vs ih =>
    cases first : offer s n depth parent owner q v lvl with
    | none => simp [scanRow,first] at run
    | some t =>
      cases rest : scanRow n depth parent owner q lvl t vs with
      | none => simp [scanRow,first,rest] at run
      | some restOut =>
        have stable := offer_keeps_here s t n depth parent owner q v lvl (apart v (by simp)) first
        have after := ih t restOut (fun z mem => apart z (List.mem_cons_of_mem v mem)) rest
        simp [scanRow,first,rest] at run
        cases run
        exact after.trans stable

theorem offer_keeps_monitor (s t : Queues α) (n : Numbering α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q v w : α) (lvl : Nat)
    (apart : parent w ≠ some q) (out : offer s n depth parent owner q v lvl = some t) :
    t.monitor w = s.monitor w := by
  rcases offer_outcome s t n depth parent owner q v lvl out with idle | work
  · rw [idle]
  · rw [work]
    by_cases level : depth v = some lvl
    · simp [schedule,level]
    · by_cases same : parent v = some q
      · have other : w ≠ v := fun equal => apart (equal.symm ▸ same)
        simp [schedule,level,same,mark,other]
      · simp [schedule,level,same]

theorem scan_keeps_monitor (s : Queues α) (n : Numbering α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q w : α) (lvl : Nat)
    (row : List α) (out : ScanResult α) (apart : parent w ≠ some q)
    (run : scanRow n depth parent owner q lvl s row = some out) : out.queues.monitor w = s.monitor w := by
  induction row generalizing s out with
  | nil => cases run; rfl
  | cons v vs ih =>
    cases first : offer s n depth parent owner q v lvl with
    | none => simp [scanRow,first] at run
    | some t =>
      cases rest : scanRow n depth parent owner q lvl t vs with
      | none => simp [scanRow,first,rest] at run
      | some restOut =>
        have after := ih t restOut rest
        simp [scanRow,first,rest] at run
        cases run
        exact after.trans (offer_keeps_monitor s t n depth parent owner q v w lvl apart first)

theorem quiet_children (succ : α → List α) (r owner : α) (lvl : Nat)
    (s : OrdinaryBFSParentBody.State α) (row : List α)
    (quiet : ∀ v ∈ row, v ∉ bucket s.queues.here owner ∧ s.queues.monitor v = false) :
    runChildren succ r owner lvl s row = some ⟨{s with numbering := emit s.numbering row},row.length,0,0⟩ := by
  induction row generalizing s with
  | nil => rfl
  | cons v vs ih =>
    let after := {s with numbering := place s.numbering v}
    obtain ⟨notPromoted,notWatched⟩ := quiet v (by simp)
    have first : emitChild succ r owner v lvl s = some ⟨after,1,0,0⟩ := by
      simp [emitChild,notPromoted,notWatched,edit,after]
    have kept (z : α) (mem : z ∈ vs) : z ∉ bucket after.queues.here owner ∧ after.queues.monitor z = false :=
      quiet z (List.mem_cons_of_mem v mem)
    have rest := ih after kept
    simp [runChildren,first,rest,emit,after,Nat.add_comm]

theorem head_emission_trace (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (h : Valid E r old) (s : OrdinaryBFSParentBody.State α)
    (rel : Linked r old s.tree) (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (promoted : y ∈ bucket s.queues.here x)
    (quiet : s.queues.monitor y = false) (out : Result α)
    (emitted : emitChild succ r x y target s = some out) :
    VirtualTree.fields r out.state.tree = AuxFields.put (oldFields old) y (some x) (some target) ∧
      out.state.queues.here = s.queues.here ∧
      out.state.tree = (edit r s.tree x y target true false).1 ∧
      out.state.numbering = place s.numbering y ∧
      (∀ v, out.state.tree.level v = some target → out.state.queues.monitor v = s.queues.monitor v) := by
  let changed := edit r s.tree x y target true false
  let n := place s.numbering y
  have fields : VirtualTree.fields r changed.1 = AuxFields.put (oldFields old) y (some x) (some target) :=
    head_edit E r old s.tree h rel x y target w begins read
  have apart := no_child_of_head_at_target E r old h s.tree rel x y target begins changed.1 fields
  let run := scanRow n changed.1.level changed.1.parent x y target s.queues (succ y)
  have shape : run.map (fun result => (⟨⟨changed.1,n,result.queues⟩,1,result.inspected,changed.2⟩ : Result α)) = some out := by
    simpa only [emitChild,decide_eq_true promoted,quiet,Bool.true_or,ite_true,n,changed,run] using emitted
  cases scan : run with
  | none => simp [scan] at shape
  | some row =>
    rw [scan,Option.map_some,Option.some.injEq] at shape
    subst out
    exact ⟨fields,scan_keeps_here s.queues n changed.1.level changed.1.parent x y target (succ y) row
      (fun v _ => apart v) scan,rfl,rfl,fun v atTarget =>
        scan_keeps_monitor s.queues n changed.1.level changed.1.parent x y v target (succ y) row (apart v atTarget) scan⟩

theorem head_emission (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (h : Valid E r old) (s : OrdinaryBFSParentBody.State α)
    (rel : Linked r old s.tree) (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (promoted : y ∈ bucket s.queues.here x)
    (quiet : s.queues.monitor y = false) (out : Result α)
    (emitted : emitChild succ r x y target s = some out) :
    VirtualTree.fields r out.state.tree = AuxFields.put (oldFields old) y (some x) (some target) ∧
      out.state.queues.here = s.queues.here := by
  have claims := head_emission_trace E succ r old h s rel x y target w begins read promoted quiet out emitted
  exact ⟨claims.1,claims.2.1⟩

theorem head_emission_scan (succ : α → List α) (r x y : α) (target : Nat)
    (s : OrdinaryBFSParentBody.State α) (out : Result α)
    (promoted : y ∈ bucket s.queues.here x) (quiet : s.queues.monitor y = false)
    (emitted : emitChild succ r x y target s = some out) :
    ∃ scan, scanRow (place s.numbering y) out.state.tree.level out.state.tree.parent
      x y target s.queues (succ y) = some scan ∧ out.state.queues = scan.queues := by
  let changed := edit r s.tree x y target true false
  let n := place s.numbering y
  let run := scanRow n changed.1.level changed.1.parent x y target s.queues (succ y)
  have shape : run.map (fun result => (⟨⟨changed.1,n,result.queues⟩,1,result.inspected,changed.2⟩ : Result α)) = some out := by
    simpa only [emitChild,decide_eq_true promoted,quiet,Bool.true_or,ite_true,n,changed,run] using emitted
  cases scanned : run with
  | none => simp [scanned] at shape
  | some scan =>
    rw [scanned,Option.map_some,Option.some.injEq] at shape
    subst out
    exact ⟨scan,scanned,rfl⟩

end DynamicLexBFS.OrdinaryBFSPostTailScan
