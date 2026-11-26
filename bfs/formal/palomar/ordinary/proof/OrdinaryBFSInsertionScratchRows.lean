module
public import OrdinaryBFSInsertionRowIndex

@[expose] public section

set_option autoImplicit false

/-! BFS:25 and BFS:revised:accounting. Journal the actual dictionary
addresses written by a queue-row operation. Reclaim the slots by
enumerating that journal. Repeated keys are permitted and every
iteration reads one journal cell, erases one entry, and drops the cell. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionScratchRows
open OrdinaryBFSInsertionRowIndex (Layer)
open OrdinaryBFSIndexedCandidateRows (Index)
open OwnedChildLists (Address sentinel member)
variable {α : Type} [DecidableEq α]

inductive Key (α : Type) where
  | present (p : α)
  | size (p : α)
  | pair (p v : α)
  | next (site : Address α)
  | prev (site : Address α)
  deriving DecidableEq

def eraseAt {κ ν : Type} [DecidableEq κ] (default f : κ → ν) (k : κ) : κ → ν :=
  fun i => if i = k then default i else f i

def clean (s : Layer α) : Key α → Prop
  | .present p => s.present p = false
  | .size p => s.table.sizes p = 0
  | .pair p v => s.table.seen (p,v) = false
  | .next k => s.table.links.next k = k
  | .prev k => s.table.links.prev k = k

def Covers (s : Layer α) (log : List (Key α)) : Prop := ∀ key, key ∉ log → clean s key

def erase (s : Layer α) : Key α → Layer α
  | .present p => {s with present := eraseAt (fun _ => false) s.present p}
  | .size p => {s with table := {s.table with sizes := eraseAt (fun _ => 0) s.table.sizes p}}
  | .pair p v => {s with table := {s.table with seen := eraseAt (fun _ => false) s.table.seen (p,v)}}
  | .next k => {s with table := {s.table with links := {s.table.links with next := eraseAt id s.table.links.next k}}}
  | .prev k => {s with table := {s.table with links := {s.table.links with prev := eraseAt id s.table.links.prev k}}}

def clear (s : Layer α) (log : List (Key α)) : Layer α × Nat :=
  match log with
  | [] => (s,0)
  | key::rest =>
    let tail := clear (erase s key) rest
    (tail.1,tail.2+1)

omit [DecidableEq α] in
theorem empty_covers : Covers (OrdinaryBFSInsertionRowIndex.empty : Layer α) [] := by
  intro key _
  cases key <;> rfl

omit [DecidableEq α] in
theorem clean_empty (s : Layer α) (h : Covers s []) : s = OrdinaryBFSInsertionRowIndex.empty := by
  have hp : s.present = fun _ => false := funext (fun p => h (.present p) (by simp))
  have hz : s.table.sizes = fun _ => 0 := funext (fun p => h (.size p) (by simp))
  have hs : s.table.seen = fun _ => false := by
    funext pair
    rcases pair with ⟨p,v⟩
    exact h (.pair p v) (by simp)
  have hn : s.table.links.next = id := funext (fun a => h (.next a) (by simp))
  have hv : s.table.links.prev = id := funext (fun a => h (.prev a) (by simp))
  cases s with
  | mk table present =>
    cases table with
    | mk links seen sizes =>
      cases links
      simp_all [OrdinaryBFSInsertionRowIndex.empty,OrdinaryBFSIndexedCandidateRows.empty,OwnedChildLists.empty]

theorem erase_self (s : Layer α) (k : Key α) : clean (erase s k) k := by
  cases k <;> simp [erase,clean,eraseAt]

theorem erase_away (s : Layer α) (i k : Key α) (away : i ≠ k) (prior : clean s i) :
    clean (erase s k) i := by
  cases i <;> cases k <;> simp_all [erase,clean,eraseAt]

theorem clear_correct (s : Layer α) (log : List (Key α)) (h : Covers s log) :
    clear s log = (OrdinaryBFSInsertionRowIndex.empty,log.length) := by
  induction log generalizing s with
  | nil => exact congrArg (fun layer => (layer,0)) (clean_empty s h)
  | cons key rest ih =>
    have keeps : Covers (erase s key) rest := by
      intro i away
      by_cases same : i = key
      · subst i
        exact erase_self s key
      · exact erase_away s i key same (h i (by simpa [same] using away))
    simp [clear,ih (erase s key) keeps]

theorem clear_count (s : Layer α) (log : List (Key α)) : (clear s log).2 = log.length := by
  induction log generalizing s with
  | nil => rfl
  | cons key rest ih => simp [clear,ih]

def appendKeys (s : Layer α) (p v : α) : List (Key α) :=
  if s.table.seen (p,v) then [.present p] else
    let tip := sentinel p
    let child := member p v
    [.present p,.size p,.pair p v,.next (s.table.links.prev tip),.next child,.prev tip,.prev child]

omit [DecidableEq α] in
theorem append_key_bound (s : Layer α) (p v : α) : (appendKeys s p v).length ≤ 7 := by
  unfold appendKeys
  split <;> simp only [List.length_cons,List.length_nil] <;> decide

theorem ensure_covers (s : Layer α) (log : List (Key α)) (p : α) (h : Covers s log) :
    Covers (OrdinaryBFSInsertionRowIndex.ensure s p) (.present p::log) := by
  intro k absent
  have prior := h k (fun hit => absent (List.mem_cons_of_mem _ hit))
  cases k with
  | present q =>
    have away : q ≠ p := by intro same; subst q; exact absent (by simp)
    simpa [clean,OrdinaryBFSInsertionRowIndex.ensure,OrdinaryBFSInsertionQueues.mark,away] using prior
  | size _ | pair _ _ | next _ | prev _ => exact prior

theorem append_covers (s : Layer α) (log : List (Key α)) (p v : α) (h : Covers s log) :
    Covers (OrdinaryBFSInsertionRowIndex.append s p v).1 (appendKeys s p v ++ log) := by
  intro k absent
  have localMiss : k ∉ appendKeys s p v := fun hit => absent (List.mem_append_left _ hit)
  have prior := h k (fun hit => absent (List.mem_append_right _ hit))
  cases seen : s.table.seen (p,v) with
  | true =>
    have keep : (OrdinaryBFSInsertionRowIndex.append s p v).1 = OrdinaryBFSInsertionRowIndex.ensure s p := by
      simp [OrdinaryBFSInsertionRowIndex.append,OrdinaryBFSIndexedCandidateRows.add,seen,OrdinaryBFSInsertionRowIndex.ensure]
    rw [keep]
    exact ensure_covers s log p h k (by simpa [appendKeys,seen] using absent)
  | false =>
    cases k <;>
      simp_all [appendKeys,clean,OrdinaryBFSInsertionRowIndex.append,OrdinaryBFSIndexedCandidateRows.add,
        OrdinaryBFSInsertionQueues.mark,OwnedChildLists.append,IndexedLinks.insert_run,IndexedLinks.insertBeforeState,
        IndexedLinks.write]

end DynamicLexBFS.OrdinaryBFSInsertionScratchRows
