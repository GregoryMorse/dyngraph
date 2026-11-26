module
public import Dynamic
public import Partition

@[expose] public section

/-! A boundary program consumes reconstructed live cells. Its instructions
contain only event shape and empty-side flags, never the output cells or a
correctness assumption. compile specifies this metadata from an old tree;
efficient maintenance of that view is a separate representation task. -/
namespace DynamicLexBFS.CellBoundary
open History
variable {α : Type} [DecidableEq α]

inductive Instruction where
  | keep
  | unsplit
  | event (hasHit hasMiss : Bool)
  deriving DecidableEq, Repr

def eventCells : MemberLists.CellEvent α → List (List α)
  | .unsplit C => Partition.nonempty C
  | .split H M => Partition.nonempty H ++ Partition.nonempty M

def edited (ins : Bool) (y : α) (e : MemberLists.CellEvent α) : List (List α) :=
  if y ∈ MemberLists.contents e then eventCells (Dynamic.edit ins y e) else eventCells e

def readCell (present : Bool) (cells : List (List α)) : List α × List (List α) :=
  if present then (cells.headD [], cells.tail) else ([], cells)

def execute (ins : Bool) (y : α) : Instruction → List (List α) →
    List (List α) × List (List α)
  | .keep, cells => ([cells.headD []], cells.tail)
  | .unsplit, cells => (edited ins y (.unsplit (cells.headD [])), cells.tail)
  | .event hasHit hasMiss, cells =>
      let hit := readCell hasHit cells
      let miss := readCell hasMiss hit.2
      (edited ins y (.split hit.1 miss.1), miss.2)

def run (ins : Bool) (y : α) : List Instruction → List (List α) →
    List (List α) × List (List α)
  | [], cells => ([], cells)
  | i :: is, cells =>
      let first := execute ins y i cells
      let rest := run ins y is first.2
      (first.1 ++ rest.1, rest.2)

def compile (p : α) (t : Nat) : Tree α → List Instruction
  | .cell C => if C = [] then [] else [.unsplit]
  | .done _ _ => []
  | .branch k s _ l r =>
      if k = .hit p ∧ s = t then
        match l, r with
        | .cell H, .cell M => [.event (!H.isEmpty) (!M.isEmpty)]
        | _, _ => List.replicate (fringe l ++ fringe r).length .keep
      else compile p t l ++ compile p t r

omit [DecidableEq α] in
theorem embed_fringe (p : α) (t : Nat) (e : MemberLists.CellEvent α) :
    fringe (embed p t e) = eventCells e := by
  cases e <;> rfl

theorem run_singleton (ins : Bool) (y : α) (i : Instruction) (cells : List (List α)) :
    run ins y [i] cells = execute ins y i cells := by
  simp [run]

theorem run_append (ins : Bool) (y : α) (a b : List Instruction) (cells : List (List α)) :
    run ins y (a ++ b) cells =
      let first := run ins y a cells
      let rest := run ins y b first.2
      (first.1 ++ rest.1, rest.2) := by
  induction a generalizing cells with
  | nil => simp [run]
  | cons i is ih => simp [run, ih, List.append_assoc]

theorem keep_correct (ins : Bool) (y : α) (front rest : List (List α)) :
    run ins y (List.replicate front.length .keep) (front ++ rest) = (front, rest) := by
  induction front with
  | nil => rfl
  | cons C cs ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, run,
      execute, List.headD_cons, List.tail_cons]
    rw [ih]
    rfl

omit [DecidableEq α] in
theorem read_nonempty (C : List α) (rest : List (List α)) :
    readCell (!C.isEmpty) (Partition.nonempty C ++ rest) = (C, rest) := by
  cases C <;> simp [readCell, Partition.nonempty]

theorem event_correct (ins : Bool) (y : α) (H M : List α) (rest : List (List α)) :
    execute ins y (.event (!H.isEmpty) (!M.isEmpty))
      (eventCells (.split H M) ++ rest) = (edited ins y (.split H M), rest) := by
  simp only [execute, eventCells, List.append_assoc, read_nonempty]

/-- The metadata program transforms the supplied cells themselves. It
consumes exactly the old fringe and leaves any following input untouched.
This statement includes empty sides and all four boundary edits. -/
theorem compile_correct (ins : Bool) (p y : α) (t : Nat) (h : Tree α)
    (rest : List (List α)) :
    run ins y (compile p t h) (fringe h ++ rest) =
      (fringe (Dynamic.amend ins p y t h), rest) := by
  induction h generalizing rest with
  | cell C =>
    cases C with
    | nil => simp [compile, fringe, run, Dynamic.amend]
    | cons v vs =>
      simp only [compile, List.cons_ne_nil, ite_false, fringe, List.singleton_append,
        run_singleton, execute, List.headD_cons, List.tail_cons]
      simp only [edited, MemberLists.contents, Dynamic.amend]
      split <;> simp_all [embed_fringe, eventCells, fringe, Partition.nonempty]
  | done v s => simp [compile, fringe, run, Dynamic.amend]
  | branch k s cache l r ihl ihr =>
    by_cases hb : k = .hit p ∧ s = t
    · simp only [compile, ite_eq_left hb, Dynamic.amend]
      cases l <;> cases r
      all_goals try exact keep_correct ins y _ rest
      rename_i H M
      rw [run_singleton]
      change execute ins y (.event (!H.isEmpty) (!M.isEmpty))
          (eventCells (.split H M) ++ rest) = _
      rw [event_correct]
      simp only [edited, MemberLists.contents]
      split <;> simp_all [embed_fringe, eventCells, fringe, Partition.nonempty]
    · simp only [compile, ite_eq_right hb, Dynamic.amend, fringe, run_append]
      rw [List.append_assoc, ihl (fringe r ++ rest)]
      simp only []
      rw [ihr rest]

theorem correction_eq (ins : Bool) (p y : α) (t : Nat) (h : Tree α)
    (cells : List (List α)) (hc : cells = fringe h) :
    (run ins y (compile p t h) cells).1 = fringe (Dynamic.amend ins p y t h) := by
  subst cells
  have hrun := compile_correct ins p y t h []
  simpa only [List.append_nil] using congrArg Prod.fst hrun

end DynamicLexBFS.CellBoundary
