module
public import OrdinaryBFSLayerTrace

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Compose first-hit records in the actual order of scanned
children. Each record addresses a different later bucket. A record
containing only old children still creates a present empty bucket. -/
namespace DynamicLexBFS.OrdinaryBFSLayerRecords
open OrdinaryBFSInsertionQueues OrdinaryBFSLayerScan
variable {α : Type} [DecidableEq α]

structure Batch (α : Type) where
  scanner : α
  hits : List α

def visited (batches : List (Batch α)) : List α := batches.map Batch.scanner

def targets (batches : List (Batch α)) : List α := batches.flatMap Batch.hits

omit [DecidableEq α] in
theorem target_batch_unique (batches : List (Batch α)) (unique : (targets batches).Nodup)
    (a b : Batch α) (v : α) (first : a ∈ batches) (second : b ∈ batches)
    (left : v ∈ a.hits) (right : v ∈ b.hits) : a = b := by
  induction batches with
  | nil => simp at first
  | cons c cs ih =>
    have separate := List.nodup_append.mp (show (c.hits ++ targets cs).Nodup from unique)
    rcases List.mem_cons.mp first with sameA | laterA <;> rcases List.mem_cons.mp second with sameB | laterB
    · exact sameA.trans sameB.symm
    · subst a
      exact False.elim (separate.2.2 v left v (List.mem_flatMap.mpr ⟨b,laterB,right⟩) rfl)
    · subst b
      exact False.elim (separate.2.2 v right v (List.mem_flatMap.mpr ⟨a,laterA,left⟩) rfl)
    · exact ih separate.2.1 laterA laterB

def replay (parent : α → Option α) : Queues α → List (Batch α) → Queues α
  | s, [] => s
  | s, b::bs => replay parent (OrdinaryBFSLayerScan.record b.scanner parent s b.hits) bs

theorem record_congr (left right : α → Option α) (s : Queues α) (q : α) (hits : List α)
    (agrees : ∀ v ∈ hits, left v = some q ↔ right v = some q) :
    OrdinaryBFSLayerScan.record q left s hits = OrdinaryBFSLayerScan.record q right s hits := by
  induction hits generalizing s with
  | nil => rfl
  | cons v vs ih =>
    have same : push s q v left = push s q v right := by
      have eq := agrees v (by simp)
      by_cases owns : left v = some q
      · simp only [push,decide_eq_true owns,decide_eq_true (eq.mp owns)]
      · have other := fun hit => owns (eq.mpr hit)
        simp only [push,decide_eq_false owns,decide_eq_false other]
    rw [OrdinaryBFSLayerScan.record,OrdinaryBFSLayerScan.record,same]
    exact ih (push s q v right) (fun w mem => agrees w (List.mem_cons_of_mem v mem))

theorem replay_here (parent : α → Option α) (s : Queues α) (batches : List (Batch α)) :
    (replay parent s batches).here = s.here := by
  induction batches generalizing s with
  | nil => rfl
  | cons b bs ih => exact (ih _).trans (record_here s b.scanner parent b.hits)

theorem replay_exclude (parent : α → Option α) (s : Queues α) (batches : List (Batch α)) (v : α) :
    (replay parent s batches).exclude v = true ↔ s.exclude v = true ∨ v ∈ targets batches := by
  induction batches generalizing s with
  | nil => simp [replay,targets]
  | cons b bs ih =>
    rw [replay,ih,record_exclude]
    simp [targets,or_assoc]

theorem replay_monitor (parent : α → Option α) (s : Queues α) (batches : List (Batch α)) (v : α) :
    (replay parent s batches).monitor v = true ↔
      s.monitor v = true ∨ ∃ b ∈ batches, v ∈ b.hits ∧ parent v = some b.scanner := by
  induction batches generalizing s with
  | nil => simp [replay]
  | cons b bs ih =>
    rw [replay,ih,record_monitor]
    constructor
    · rintro ((prior | hit) | ⟨next,mem,owns⟩)
      · exact Or.inl prior
      · exact Or.inr ⟨b,by simp,hit⟩
      · exact Or.inr ⟨next,List.mem_cons_of_mem _ mem,owns⟩
    · rintro (prior | ⟨step,seen,owns⟩)
      · exact Or.inl (Or.inl prior)
      · rcases List.mem_cons.mp seen with eq | later
        · subst step
          exact Or.inl (Or.inr owns)
        · exact Or.inr ⟨step,later,owns⟩

theorem untouched_row (parent : α → Option α) (s : Queues α) (batches : List (Batch α)) (q : α)
    (outside : q ∉ visited batches) : (replay parent s batches).later q = s.later q := by
  induction batches generalizing s with
  | nil => rfl
  | cons b bs ih =>
    have different : q ≠ b.scanner := fun eq => outside (List.mem_cons.mpr (Or.inl eq))
    have rest : q ∉ visited bs := fun h => outside (List.mem_cons_of_mem _ h)
    rw [replay,ih _ rest]
    exact record_elsewhere s b.scanner q parent b.hits different

theorem recorded_row (parent : α → Option α) (s : Queues α) (batches : List (Batch α)) (b : Batch α)
    (nodup : (visited batches).Nodup) (mem : b ∈ batches) :
    (replay parent s batches).later b.scanner =
      if b.hits = [] then s.later b.scanner else
        some (bucket s.later b.scanner ++ nonchildren parent b.scanner b.hits) := by
  induction batches generalizing s with
  | nil => simp at mem
  | cons q qs ih =>
    have apart := List.nodup_cons.mp (show (q.scanner :: visited qs).Nodup from nodup)
    rcases List.mem_cons.mp mem with eq | earlier
    · subst q
      rw [replay,untouched_row parent _ qs b.scanner apart.1]
      exact record_row s b.scanner parent b.hits
    · have different : b.scanner ≠ q.scanner := by
        intro eq
        apply apart.1
        exact eq ▸ (List.mem_map.mpr ⟨b,earlier,rfl⟩)
      rw [replay,ih _ apart.2 earlier]
      simp only [record_elsewhere s q.scanner b.scanner parent q.hits different,bucket]

theorem rotated_rows (parent : α → Option α) (s : Queues α) (batches : List (Batch α))
    (nodup : (visited batches).Nodup) (empty : ∀ p, s.later p = none) :
    (∀ p, p ∉ visited batches → (rotate (replay parent s batches)).here p = none) ∧
    (∀ b ∈ batches, (rotate (replay parent s batches)).here b.scanner =
      if b.hits = [] then none else some (nonchildren parent b.scanner b.hits)) := by
  refine ⟨fun p outside => (untouched_row parent s batches p outside).trans (empty p),?_⟩
  intro b mem
  have eq := recorded_row parent s batches b nodup mem
  simpa [rotate,bucket,empty] using eq

end DynamicLexBFS.OrdinaryBFSLayerRecords
