module
public import OrdinaryBFSState

@[expose] public section

set_option autoImplicit false

/-! BFS:27. Value semantics of the corrected deletion prescan's
keyed candidate-set insertions in predecessor-visit order. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionCandidateTable
open OrdinaryBFSState
variable {α : Type} [DecidableEq α]

def addCandidate (tab : α → List α) (z q : α) : α → List α :=
  fun a => if a = z then
    if q ∈ tab z then tab z else tab z ++ [q]
  else tab a

def scanPred (s : State α) (q : α) (tab : α → List α) (z : α) : α → List α :=
  if z = q ∨ s.parent z = none then tab else addCandidate tab z q

def scanIncoming (s : State α) (q : α) (tab : α → List α) : List α → α → List α
  | [] => tab
  | z::rest => scanIncoming s q (scanPred s q tab z) rest

def collectCandidates (s : State α) (pred : α → List α) (tab : α → List α) : List α → α → List α
  | [] => tab
  | q::qs => collectCandidates s pred (scanIncoming s q tab (pred q)) qs

theorem addCandidate_mem (tab : α → List α) (z q a v : α) :
    v ∈ addCandidate tab z q a ↔ v ∈ tab a ∨ (a = z ∧ v = q) := by
  by_cases atKey : a = z
  · subst a
    by_cases present : q ∈ tab z
    · simp only [addCandidate,ite_true,ite_eq_left present,true_and]
      exact ⟨Or.inl,fun either => either.elim id (fun eq => eq.symm ▸ present)⟩
    · simp [addCandidate,present]
  · simp [addCandidate,atKey]

theorem scanPred_mem (s : State α) (tab : α → List α) (z q a v : α) :
    v ∈ scanPred s q tab z a ↔ v ∈ tab a ∨
      (a = z ∧ v = q ∧ z ≠ q ∧ s.parent z ≠ none) := by
  by_cases rejected : z = q ∨ s.parent z = none
  · rw [scanPred,ite_eq_left rejected]
    exact ⟨Or.inl,fun occurs => occurs.elim id (fun h =>
      False.elim (rejected.elim h.2.2.1 h.2.2.2))⟩
  · rw [scanPred,ite_eq_right rejected,addCandidate_mem]
    have differs : z ≠ q := fun h => rejected (Or.inl h)
    have parent : s.parent z ≠ none := fun h => rejected (Or.inr h)
    exact ⟨fun h => h.imp id (fun eq => ⟨eq.1,eq.2,differs,parent⟩),
      fun h => h.imp id (fun eq => ⟨eq.1,eq.2.1⟩)⟩

theorem scanIncoming_mem (s : State α) (tab : α → List α) (q a v : α) (preds : List α) :
    v ∈ scanIncoming s q tab preds a ↔ v ∈ tab a ∨
      (v = q ∧ a ∈ preds ∧ a ≠ q ∧ s.parent a ≠ none) := by
  induction preds generalizing tab with
  | nil => simp [scanIncoming]
  | cons z tail ih =>
    rw [scanIncoming,ih,scanPred_mem]
    constructor
    · rintro ((old | ⟨key,eq,apart,valid⟩) | ⟨eq,seen,apart,valid⟩)
      · exact Or.inl old
      · subst a
        exact Or.inr ⟨eq,by simp,apart,valid⟩
      · exact Or.inr ⟨eq,List.mem_cons_of_mem _ seen,apart,valid⟩
    · rintro (old | ⟨eq,member,apart,valid⟩)
      · exact Or.inl (Or.inl old)
      · rcases List.mem_cons.mp member with same | seen
        · subst a
          exact Or.inl (Or.inr ⟨rfl,eq,apart,valid⟩)
        · exact Or.inr ⟨eq,seen,apart,valid⟩

theorem collectCandidates_mem (s : State α) (pred : α → List α)
    (tab : α → List α) (visits : List α) (a v : α) :
    v ∈ collectCandidates s pred tab visits a ↔ v ∈ tab a ∨
      (v ∈ visits ∧ a ∈ pred v ∧ a ≠ v ∧ s.parent a ≠ none) := by
  induction visits generalizing tab with
  | nil => simp [collectCandidates]
  | cons q tail ih =>
    rw [collectCandidates,ih,scanIncoming_mem]
    constructor
    · rintro ((old | ⟨eq,edge,apart,valid⟩) | ⟨seen,edge,apart,valid⟩)
      · exact Or.inl old
      · subst v
        exact Or.inr ⟨by simp,edge,apart,valid⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ seen,edge,apart,valid⟩
    · rintro (old | ⟨member,edge,apart,valid⟩)
      · exact Or.inl (Or.inl old)
      · rcases List.mem_cons.mp member with eq | seen
        · subst v
          exact Or.inl (Or.inr ⟨rfl,edge,apart,valid⟩)
        · exact Or.inr ⟨seen,edge,apart,valid⟩

end DynamicLexBFS.OrdinaryBFSDeletionCandidateTable
