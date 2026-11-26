module
public import OrdinaryBFSIndexedIncoming

@[expose] public section

set_option autoImplicit false

/-! BFS:27 and BFS:revised:accounting. Accumulate the certified incoming
row charges on the actual ordered visits of the deletion prescan. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedPrescan
open OrdinaryBFSState OrdinaryBFSIndexedIncoming OrdinaryBFSIndexedCandidateRows
open OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionTraversal OrdinaryBFSDeletionLinkedScan
open OrdinaryBFSDeletionPrescan OrdinaryBFSFirstLayerTree
variable {α : Type} [DecidableEq α]

def visitIndexed (old : State α) (bound : Nat) (top : α) (pred : α → List α)
    (s : Buffer α) (pair : α × α) : Buffer α × Counts :=
  let scanned := incoming old bound top pair.2 s (pred pair.2)
  let ready := scanned.1
  let result := if !ready.monitor pair.1 && !ready.monitor pair.2 then
    {ready with unreachable := mark ready.unreachable pair.2, reverseLog := pair.2 :: ready.reverseLog}
    else ready
  (result,{scanned.2 with units := scanned.2.units+8})

theorem visit_refines (old : State α) (bound : Nat) (top : α) (pred : α → List α)
    (s : Buffer α) (pair : α × α) (rows : α → List α)
    (input : Represents s.table rows) (sameBound : bound = old.order.length) :
    let result := visitIndexed old bound top pred s pair
    let spec := visit old top pred (project s rows) pair
    Represents result.1.table spec.candidates ∧ project result.1 spec.candidates = spec ∧
      result.2.examined = (pred pair.2).length ∧
      result.2.units ≤ 8+18*result.2.examined+3*result.2.ancestorReads := by
  let scanned := incoming old bound top pair.2 s (pred pair.2)
  let ready := visitIncoming old top pair.2 (project s rows) (pred pair.2)
  obtain ⟨table,fields,visits,cost⟩ := incoming_refines old bound top pair.2 s (pred pair.2) rows input sameBound
  change project scanned.1 ready.candidates = ready at fields
  change Represents scanned.1.table ready.candidates at table
  change scanned.2.examined = (pred pair.2).length at visits
  change scanned.2.units ≤ 18*scanned.2.examined+3*scanned.2.ancestorReads at cost
  have refines : let result := visitIndexed old bound top pred s pair
      let spec := visit old top pred (project s rows) pair
      Represents result.1.table spec.candidates ∧ project result.1 spec.candidates = spec := by
    have logical : visit old top pred (project s rows) pair =
      if !ready.monitor pair.1 && !ready.monitor pair.2 then
        {ready with unreachable := mark ready.unreachable pair.2, reverseLog := pair.2 :: ready.reverseLog}
      else ready := rfl
    rw [logical,←fields]
    by_cases log : (!scanned.1.monitor pair.1 && !scanned.1.monitor pair.2) = true
    · dsimp only [scanned] at log
      simpa [visitIndexed,scanned,project,log] using table
    · dsimp only [scanned] at log
      simpa [visitIndexed,scanned,project,log] using table
  have examined : (visitIndexed old bound top pred s pair).2.examined = scanned.2.examined := rfl
  refine ⟨refines.1,refines.2,examined.trans visits,?_⟩
  change scanned.2.units+8 ≤ 8+18*scanned.2.examined+3*scanned.2.ancestorReads
  omega

def runIndexed (old : State α) (bound : Nat) (top : α) (pred : α → List α) :
    Buffer α → List (α × α) → Buffer α × Counts
  | s, [] => (s,⟨0,0,0⟩)
  | s, head::tail =>
    let first := visitIndexed old bound top pred s head
    let rest := runIndexed old bound top pred first.1 tail
    (rest.1,plus first.2 rest.2)

theorem run_refines (old : State α) (bound : Nat) (top : α) (pred : α → List α)
    (s : Buffer α) (pairs : List (α × α)) (rows : α → List α)
    (input : Represents s.table rows) (sameBound : bound = old.order.length) :
    let result := runIndexed old bound top pred s pairs
    let spec := run old top pred (project s rows) pairs
    Represents result.1.table spec.candidates ∧ project result.1 spec.candidates = spec ∧
      result.2.examined = (pairs.map (fun p => (pred p.2).length)).sum ∧
      result.2.units ≤ 8*pairs.length+18*result.2.examined+3*result.2.ancestorReads := by
  induction pairs generalizing s rows with
  | nil => simpa [runIndexed,run,project] using input
  | cons p rest ih =>
    let first := visitIndexed old bound top pred s p
    let spec := visit old top pred (project s rows) p
    let tail := runIndexed old bound top pred first.1 rest
    obtain ⟨table,fields,visits,spent⟩ := visit_refines old bound top pred s p rows input sameBound
    change Represents first.1.table spec.candidates at table
    change project first.1 spec.candidates = spec at fields
    change first.2.examined = (pred p.2).length at visits
    change first.2.units ≤ 8+18*first.2.examined+3*first.2.ancestorReads at spent
    obtain ⟨exactRows,exactFields,total,work⟩ := ih first.1 spec.candidates table
    change tail.2.examined = (rest.map (fun p => (pred p.2).length)).sum at total
    change tail.2.units ≤ 8*rest.length+18*tail.2.examined+3*tail.2.ancestorReads at work
    simp only [runIndexed,run,List.map_cons,List.sum_cons,List.length_cons]
    change Represents tail.1.table (run old top pred spec rest).candidates ∧
      project tail.1 (run old top pred spec rest).candidates = run old top pred spec rest ∧
      first.2.examined+tail.2.examined = (pred p.2).length+(rest.map (fun p => (pred p.2).length)).sum ∧
      first.2.units+tail.2.units ≤
        8*(rest.length+1)+18*(first.2.examined+tail.2.examined)+3*(first.2.ancestorReads+tail.2.ancestorReads)
    rw [←fields]
    exact ⟨exactRows,exactFields,by omega,by omega⟩

theorem plus_assoc (a b c : Counts) : plus (plus a b) c = plus a (plus b c) := by
  cases a
  cases b
  cases c
  simp [plus,Nat.add_assoc]

theorem run_append (old : State α) (bound : Nat) (top : α) (pred : α → List α)
    (s : Buffer α) (left right : List (α × α)) :
    runIndexed old bound top pred s (left ++ right) =
      let a := runIndexed old bound top pred s left
      let b := runIndexed old bound top pred a.1 right
      (b.1,plus a.2 b.2) := by
  induction left generalizing s with
  | nil =>
    simp [runIndexed,plus]
  | cons first left ih =>
    simp only [List.cons_append,runIndexed,ih]
    rw [plus_assoc]

def runLayersIndexed (children : α → List α) (old : State α) (bound : Nat) (top : α) (pred : α → List α) :
    Nat → Buffer α → List (α × α) → Option (Buffer α × Counts)
  | _, s, [] => some (s,⟨0,0,0⟩)
  | 0, _, _::_ => none
  | fuel+1, s, p::ps =>
    let first := runIndexed old bound top pred s (p::ps)
    (runLayersIndexed children old bound top pred fuel first.1 (next children (p::ps))).map fun rest =>
      (rest.1,plus first.2 rest.2)

theorem run_layers_trace (children : α → List α) (old : State α) (bound : Nat) (top : α) (pred : α → List α)
    (fuel : Nat) (s : Buffer α) (layer : List (α × α)) :
    runLayersIndexed children old bound top pred fuel s layer =
      (walk children fuel layer).map (runIndexed old bound top pred s) := by
  induction fuel generalizing s layer with
  | zero => cases layer <;> rfl
  | succ fuel ih =>
    cases layer with
    | nil => rfl
    | cons p ps =>
      simp only [runLayersIndexed,walk,ih]
      cases rest : walk children fuel (next children (p::ps)) with
      | none => rfl
      | some visited => simp only [Option.map_some,run_append]

def linkedIndexed (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (bound : Nat) (x y : α) (pred : α → List α) : Option (Buffer α × Counts) :=
  let empty : Buffer α := ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩
  runLayersIndexed (fun p => (readRow r tree sizes p).getD []) old bound y pred bound empty [(x,y)]

theorem linked_scan_refines (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (x y : α) (pred : α → List α) (pairs : List (α × α))
    (walked : linkedWalk r tree sizes x y old.order.length = some pairs) :
    ∃ out original,
      linkedIndexed old r tree sizes old.order.length x y pred = some out ∧
      linkedScan old r tree sizes x y pred = some original ∧
      Represents out.1.table original.candidates ∧ project out.1 original.candidates = original ∧
      out.2.examined = (pairs.map (fun p => (pred p.2).length)).sum ∧
      out.2.units ≤ 8*pairs.length+18*out.2.examined+3*out.2.ancestorReads := by
  let seed : Buffer α := ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩
  let out := runIndexed old old.order.length y pred seed pairs
  let original := run old y pred OrdinaryBFSDeletionScan.empty pairs
  have computed : linkedIndexed old r tree sizes old.order.length x y pred = some out := by
    rw [linkedIndexed,run_layers_trace]
    change (linkedWalk r tree sizes x y old.order.length).map _ = _
    rw [walked]
    rfl
  have expected : linkedScan old r tree sizes x y pred = some original := by
    rw [linked_scan_trace,walked]
    rfl
  have rep := run_refines old old.order.length y pred seed pairs (fun _ => [])
    (OrdinaryBFSIndexedCandidateRows.empty_represents) rfl
  exact ⟨out,original,computed,expected,rep⟩

theorem tree_prescan_touches (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree) (sizes : α → Nat)
    (sized : ∀ p, sizes p = (old.children p).length) (deleted : old.parent y = some x)
    (pred : α → List α) :
    ∃ pairs out original,
      linkedWalk r tree sizes x y old.order.length = some pairs ∧
      (∀ v, (∃ p, (p,v) ∈ pairs) ↔ Below old.parent y v) ∧
      linkedIndexed old r tree sizes old.order.length x y pred = some out ∧
      linkedScan old r tree sizes x y pred = some original ∧
      Represents out.1.table original.candidates ∧ project out.1 original.candidates = original ∧
      out.2.examined = (pairs.map (fun p => (pred p.2).length)).sum ∧
      out.2.units ≤ 8*pairs.length+18*out.2.examined+3*out.2.ancestorReads := by
  obtain ⟨pairs,walked,exact⟩ := linked_subtree_walk E r old valid tree linked sizes sized x y deleted
  obtain ⟨out,original,refines⟩ := linked_scan_refines old r tree sizes x y pred pairs walked
  exact ⟨pairs,out,original,walked,exact,refines⟩

end DynamicLexBFS.OrdinaryBFSIndexedPrescan
