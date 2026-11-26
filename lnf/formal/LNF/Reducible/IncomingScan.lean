module

public import LNF.Reducible.StructuralCollection

public section

/-! The source collector's sequential incoming scan. It validates a lifted
raw candidate BEFORE every enqueue guard. The trace retains all examined
adjacency slots and partial enqueue attempts, including on early failure.
Arbitrary incoming-list order is allowed; edge representation and Nodup
are ordinary graph/set representation premises, not desired cost bounds. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def enqueueAt (I : CollectInputs V) (remaining : List V) (key : V) : Bool :=
  decide (key ≠ I.head) && decide (I.eff key ≠ some I.head) && decide (key ∈ remaining)

@[expose] def incomingDegree (I : CollectInputs V) (node : V) : Nat :=
  (I.vertices.filter (fun source => I.edge source node)).length

@[expose] def incomingScan (I : CollectInputs V) (remaining : List V) (node : V) :
    List V → List V × List V × Bool
  | [] => ([], [], true)
  | source :: rest =>
    if rawCandidate I source node then
      if I.allowed (I.lift source) then
        let tail := incomingScan I remaining node rest
        (source :: tail.1,
          (if enqueueAt I remaining (I.lift source) then I.lift source :: tail.2.1 else tail.2.1), tail.2.2)
      else ([source], [], false)
    else
      let tail := incomingScan I remaining node rest
      (source :: tail.1, tail.2.1, tail.2.2)

def incomingEnqueues (I : CollectInputs V) (remaining : List V) (node : V) (sources : List V) : List V :=
  sources.filterMap (fun source => if rawCandidate I source node then
    if enqueueAt I remaining (I.lift source) then some (I.lift source) else none
    else none)

theorem enqueueAt_iff (I : CollectInputs V) (remaining : List V) (key : V) :
    enqueueAt I remaining key = true ↔ key ≠ I.head ∧ I.eff key ≠ some I.head ∧ key ∈ remaining := by
  simp [enqueueAt, and_assoc]

theorem incomingScan_prefix (I : CollectInputs V) (remaining : List V) (node : V) (sources : List V) :
    ∃ suffix, (incomingScan I remaining node sources).1 ++ suffix = sources := by
  induction sources with
  | nil => exact ⟨[], rfl⟩
  | cons source rest ih =>
    by_cases raw : rawCandidate I source node = true
    · by_cases allowed : I.allowed (I.lift source) = true
      · obtain ⟨suffix, same⟩ := ih
        exact ⟨suffix, by simpa only [incomingScan, ite_eq_left raw, ite_eq_left allowed, List.cons_append] using congrArg (List.cons source) same⟩
      · exact ⟨rest, by simp only [incomingScan, ite_eq_left raw, ite_eq_right allowed, List.singleton_append]⟩
    · obtain ⟨suffix, same⟩ := ih
      exact ⟨suffix, by simpa only [incomingScan, ite_eq_right raw, List.cons_append] using congrArg (List.cons source) same⟩

theorem incomingScan_queue_length (I : CollectInputs V) (remaining : List V) (node : V) (sources : List V) :
    (incomingScan I remaining node sources).2.1.length ≤ (incomingScan I remaining node sources).1.length := by
  induction sources with
  | nil => exact Nat.le_refl 0
  | cons source rest ih =>
    by_cases raw : rawCandidate I source node = true
    · by_cases allowed : I.allowed (I.lift source) = true
      · by_cases queued : enqueueAt I remaining (I.lift source) = true
        · simpa only [incomingScan, ite_eq_left raw, ite_eq_left allowed, ite_eq_left queued, List.length_cons] using Nat.succ_le_succ ih
        · simp only [incomingScan, ite_eq_left raw, ite_eq_left allowed, ite_eq_right queued, List.length_cons]
          omega
      · simp only [incomingScan, ite_eq_left raw, ite_eq_right allowed, List.length_nil, List.length_cons]
        omega
    · simp only [incomingScan, ite_eq_right raw, List.length_cons]
      omega

theorem incomingScan_all_iff (I : CollectInputs V) (remaining : List V) (node : V) (sources : List V) :
    (incomingScan I remaining node sources).2.2 = true ↔
      ∀ source, source ∈ sources → rawCandidate I source node = true → I.allowed (I.lift source) = true := by
  induction sources with
  | nil => simp [incomingScan]
  | cons source rest ih =>
    by_cases raw : rawCandidate I source node = true <;>
      by_cases allowed : I.allowed (I.lift source) = true <;>
      simp [incomingScan, raw, allowed, ih]

theorem incomingScan_success_scanned (I : CollectInputs V) (remaining : List V) (node : V) (sources : List V)
    (passed : (incomingScan I remaining node sources).2.2 = true) :
    (incomingScan I remaining node sources).1 = sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    by_cases raw : rawCandidate I source node = true
    · by_cases allowed : I.allowed (I.lift source) = true
      · have tailPassed : (incomingScan I remaining node rest).2.2 = true := by
          simpa only [incomingScan, ite_eq_left raw, ite_eq_left allowed] using passed
        simpa only [incomingScan, ite_eq_left raw, ite_eq_left allowed] using congrArg (List.cons source) (ih tailPassed)
      · simp only [incomingScan, ite_eq_left raw, ite_eq_right allowed, Bool.false_eq_true] at passed
    · have tailPassed : (incomingScan I remaining node rest).2.2 = true := by
        simpa only [incomingScan, ite_eq_right raw] using passed
      simpa only [incomingScan, ite_eq_right raw] using congrArg (List.cons source) (ih tailPassed)

theorem incomingScan_success_queues (I : CollectInputs V) (remaining : List V) (node : V) (sources : List V)
    (passed : (incomingScan I remaining node sources).2.2 = true) :
    (incomingScan I remaining node sources).2.1 = incomingEnqueues I remaining node sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    by_cases raw : rawCandidate I source node = true
    · by_cases allowed : I.allowed (I.lift source) = true
      · have tailPassed : (incomingScan I remaining node rest).2.2 = true := by
          simpa only [incomingScan, ite_eq_left raw, ite_eq_left allowed] using passed
        by_cases queued : enqueueAt I remaining (I.lift source) = true
        · simpa only [incomingScan, incomingEnqueues, List.filterMap_cons, ite_eq_left raw, ite_eq_left allowed, ite_eq_left queued] using
            congrArg (List.cons (I.lift source)) (ih tailPassed)
        · simpa only [incomingScan, incomingEnqueues, List.filterMap_cons, ite_eq_left raw, ite_eq_left allowed, ite_eq_right queued] using ih tailPassed
      · simp only [incomingScan, ite_eq_left raw, ite_eq_right allowed, Bool.false_eq_true] at passed
    · have tailPassed : (incomingScan I remaining node rest).2.2 = true := by
        simpa only [incomingScan, ite_eq_right raw] using passed
      simpa only [incomingScan, incomingEnqueues, List.filterMap_cons, ite_eq_right raw] using ih tailPassed

theorem incomingEnqueues_mem (I : CollectInputs V) (remaining : List V) (node : V) (sources : List V) (key : V) :
    key ∈ incomingEnqueues I remaining node sources ↔
      ∃ source, source ∈ sources ∧ rawCandidate I source node = true ∧ I.lift source = key ∧ enqueueAt I remaining key = true := by
  constructor
  · intro included
    obtain ⟨source, present, kept⟩ := List.mem_filterMap.mp included
    by_cases raw : rawCandidate I source node = true
    · by_cases queued : enqueueAt I remaining (I.lift source) = true
      · have same := Option.some.inj (by simpa only [ite_eq_left raw, ite_eq_left queued] using kept)
        exact ⟨source, present, raw, same, by rwa [← same]⟩
      · simp only [ite_eq_left raw, ite_eq_right queued] at kept
        contradiction
    · simp only [ite_eq_right raw] at kept
      contradiction
  · rintro ⟨source, present, raw, same, queued⟩
    apply List.mem_filterMap.mpr
    refine ⟨source, present, ?_⟩
    have sourceQueued : enqueueAt I remaining (I.lift source) = true := by rwa [same]
    simpa only [ite_eq_left raw, ite_eq_left sourceQueued] using congrArg Option.some same

theorem incomingScan_checkAt (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (remaining : List V) (node : V) (sources : List V)
    (incoming : ∀ source, source ∈ sources ↔ I.edge source node = true) :
    (incomingScan I remaining node sources).2.2 = checkAt I node := by
  apply Bool.eq_iff_iff.mpr
  rw [incomingScan_all_iff]
  change _ ↔ allImplies I.vertices (fun source => rawCandidate I source node)
    (fun source => I.allowed (I.lift source)) = true
  rw [allImplies_true _ registered]
  constructor
  · intro checks source raw
    exact checks source ((incoming source).mpr ((rawCandidate_iff I source node).mp raw).1) raw
  · intro checks source _ raw
    exact checks source raw

theorem incomingScan_pending (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (remaining : List V) (node : V) (sources : List V)
    (incoming : ∀ source, source ∈ sources ↔ I.edge source node = true)
    (passed : (incomingScan I remaining node sources).2.2 = true)
    (pending : V → Bool) (key : V) (unseen : key ∈ remaining) :
    (pending key || decide (key ∈ (incomingScan I remaining node sources).2.1)) =
      addPredecessors (expand I) pending node key := by
  have keys : key ∈ (incomingScan I remaining node sources).2.1 ↔ expand I key node = true := by
    rw [incomingScan_success_queues I remaining node sources passed, incomingEnqueues_mem, expand_iff]
    constructor
    · rintro ⟨source, _, raw, same, queued⟩
      have guards := (enqueueAt_iff I remaining key).mp queued
      exact ⟨(liftedRead_iff I key node).mpr ⟨source, registered source, raw, same⟩, guards.1, guards.2.1⟩
    · rintro ⟨read, different, unheaded⟩
      obtain ⟨source, _, raw, same⟩ := (liftedRead_iff I key node).mp read
      exact ⟨source, (incoming source).mpr ((rawCandidate_iff I source node).mp raw).1, raw, same,
        (enqueueAt_iff I remaining key).mpr ⟨different, unheaded, unseen⟩⟩
  apply Bool.eq_iff_iff.mpr
  simp only [addPredecessors, Bool.or_eq_true, decide_eq_true_eq, keys]

theorem incomingScan_scans_le_degree (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (remaining : List V) (node : V) (sources : List V) (unique : sources.Nodup)
    (sound : ∀ source, source ∈ sources → I.edge source node = true) :
    (incomingScan I remaining node sources).1.length ≤ incomingDegree I node := by
  obtain ⟨suffix, same⟩ := incomingScan_prefix I remaining node sources
  have scannedBound : (incomingScan I remaining node sources).1.length ≤ sources.length := by
    have sizes := congrArg List.length same
    simp only [List.length_append] at sizes
    omega
  have bound : sources.length ≤ incomingDegree I node := by
    apply List.Nodup.length_le_of_subset unique
    intro source present
    exact List.mem_filter.mpr ⟨registered source, sound source present⟩
  exact Nat.le_trans scannedBound bound

theorem incomingScan_enqueue_le_degree (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (remaining : List V) (node : V) (sources : List V) (unique : sources.Nodup)
    (sound : ∀ source, source ∈ sources → I.edge source node = true) :
    (incomingScan I remaining node sources).2.1.length ≤ incomingDegree I node :=
  Nat.le_trans (incomingScan_queue_length I remaining node sources)
    (incomingScan_scans_le_degree I registered remaining node sources unique sound)

end LNF.Reducible
