module
public import OrdinaryBFSDeletionBoundary

@[expose] public section

set_option autoImplicit false

/-! BFS:revised:accounting. Boundary truncation in the word-RAM model
removes entries from the end. The returned array is the specification's
prefix, and the count is exactly the number of removals. -/
namespace DynamicLexBFS.OrdinaryBFSBoundaryEdits
open OrdinaryBFSDeletionControl OrdinaryBFSDeletionBoundary OrdinaryBFSDeletionDispatch
variable {α : Type}

def popSteps : Nat → Array α → Array α × Nat
  | 0, entries => (entries,0)
  | count+1, entries =>
    let rest := popSteps count entries.pop
    (rest.1,rest.2+1)

theorem pop_steps (count : Nat) (entries : Array α) :
    let out := popSteps count entries
    out.1.size = entries.size-count ∧ out.2 = count ∧
      ∀ i, out.1[i]? = if i < entries.size-count then entries[i]? else none := by
  induction count generalizing entries with
  | zero =>
    refine ⟨by simp [popSteps],rfl,?_⟩
    intro i
    by_cases present : i < entries.size
    · simp [popSteps,present]
    · simp [popSteps,present]
  | succ count ih =>
    obtain ⟨size,units,read⟩ := ih entries.pop
    have equalSize : entries.pop.size-count = entries.size-(count+1) := by
      simp only [Array.size_pop]
      omega
    refine ⟨size.trans equalSize,congrArg (· + 1) units,?_⟩
    intro i
    change (popSteps count entries.pop).1[i]? = _
    rw [read,equalSize]
    by_cases present : i < entries.size-(count+1)
    · have within : i < entries.size-1 := by omega
      simp only [ite_eq_left present,Array.getElem?_pop,ite_eq_left within]
    · simp [present]

def trimTail (entries : Array α) (capacity : Nat) : Array α × Nat :=
  popSteps (entries.size-capacity) entries

theorem trim_tail (entries : Array α) (capacity : Nat) :
    (trimTail entries capacity).1 = entries.extract 0 capacity ∧
      (trimTail entries capacity).2 = entries.size-capacity := by
  obtain ⟨_,count,reads⟩ := pop_steps (entries.size-capacity) entries
  refine ⟨Array.ext_getElem? (fun i => ?_),count⟩
  unfold trimTail
  have size : entries.size-(entries.size-capacity) = min capacity entries.size := by
    simp only [Nat.min_def]
    split <;> omega
  rw [reads,size,Array.getElem?_extract]
  simp

def finishIndexed (before : Sweep α) (after : Result α) : Option (Action α × Nat) := do
  let ends ← recordEnd before.ends (before.depth-1) before.window.last
  let next := after.body.numbering.next
  if after.body.numbering.readSize < next ∨ next = before.window.last+1 then
    let trimmed := trimTail ends before.depth
    return (.done ⟨after.body,trimmed.1⟩,trimmed.2+1)
  else
    return (.again ⟨after.body,⟨before.body.numbering.next,next-1,next⟩,before.depth+1,ends⟩,1)

theorem finish_value (s : Sweep α) (out : Result α) :
    (finishIndexed s out).map Prod.fst = finish s out := by
  cases wrote : recordEnd s.ends (s.depth-1) s.window.last with
  | none => simp [finishIndexed,finish,wrote]
  | some ends =>
    by_cases stop : out.body.numbering.readSize < out.body.numbering.next ∨ out.body.numbering.next = s.window.last+1
    · simp [finishIndexed,finish,wrote,stop,(trim_tail ends s.depth).1]
    · simp [finishIndexed,finish,wrote,stop]

theorem finish_edits (s : Sweep α) (out : Result α) (action : Action α) (edits : Nat)
    (ran : finishIndexed s out = some (action,edits)) :
    ∃ ends, recordEnd s.ends (s.depth-1) s.window.last = some ends ∧
      edits = match action with
        | .done _ => ends.size-s.depth+1
        | .again _ => 1 := by
  cases wrote : recordEnd s.ends (s.depth-1) s.window.last with
  | none => simp [finishIndexed,wrote] at ran
  | some ends =>
    refine ⟨ends,rfl,?_⟩
    by_cases stop : out.body.numbering.readSize < out.body.numbering.next ∨ out.body.numbering.next = s.window.last+1
    · have shape := Option.some.inj (show some (.done ⟨out.body,(trimTail ends s.depth).1⟩,(trimTail ends s.depth).2+1) =
          some (action,edits) from by simpa [finishIndexed,wrote,stop] using ran)
      cases shape
      change (trimTail ends s.depth).2+1 = ends.size-s.depth+1
      rw [(trim_tail ends s.depth).2]
    · have shape := Option.some.inj (show some
          (.again ⟨out.body,⟨s.body.numbering.next,out.body.numbering.next-1,out.body.numbering.next⟩,s.depth+1,ends⟩,1) =
          some (action,edits) from by simpa [finishIndexed,wrote,stop] using ran)
      cases shape
      rfl

def sealIndexed (s : Final α) : Array Nat × Nat :=
  let endIndex := s.body.numbering.next-1
  if s.ends[s.ends.size-1]? = some endIndex then (s.ends,0) else (s.ends.push endIndex,1)

theorem seal_value (s : Final α) : (sealIndexed s).1 = sealEnds s := by
  unfold sealIndexed sealEnds
  dsimp only
  split <;> rfl

theorem seal_edits (s : Final α) : (sealIndexed s).2 ≤ 1 := by
  unfold sealIndexed
  dsimp only
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

end DynamicLexBFS.OrdinaryBFSBoundaryEdits
