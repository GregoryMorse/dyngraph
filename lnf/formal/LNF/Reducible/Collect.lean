module

public import LNF.Worklist

public section

/-! Frozen-query semantics of Algorithm collapse. Real predecessor scans are
lifted before the enqueue guards; every lifted key is validated, including
keys excluded from expansion. Header-query refinement and their stage
invariants are separate obligations. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u}

structure CollectInputs (V : Type u) where
  vertices : List V
  head : V
  edge : V → V → Bool
  back : V → V → Bool
  lift : V → V
  eff : V → Option V
  allowed : V → Bool
  seeds : V → Bool

@[expose] def allImplies (vertices : List V) (test valid : V → Bool) : Bool :=
  vertices.all (fun w => !test w || valid w)

theorem bool_implies_true (test valid : Bool) :
    (!test || valid) = true ↔ (test = true → valid = true) := by
  cases test <;> cases valid <;> simp

theorem bool_implies_false (test valid : Bool) :
    (!test || valid) = false ↔ test = true ∧ valid = false := by
  cases test <;> cases valid <;> simp

theorem allImplies_true (vertices : List V) (registered : ∀ v, v ∈ vertices)
    (test valid : V → Bool) :
    allImplies vertices test valid = true ↔ ∀ v, test v = true → valid v = true := by
  constructor
  · intro passes v selected
    have atVertex := (List.all_eq_true.mp passes) v (registered v)
    exact (bool_implies_true _ _).mp atVertex selected
  · intro passes
    apply List.all_eq_true.mpr
    intro v _
    exact (bool_implies_true _ _).mpr (passes v)

theorem allImplies_false (vertices : List V) (registered : ∀ v, v ∈ vertices)
    (test valid : V → Bool) :
    allImplies vertices test valid = false ↔ ∃ v, test v = true ∧ valid v = false := by
  constructor
  · intro rejected
    obtain ⟨v, _, invalid⟩ := List.all_eq_false.mp rejected
    exact ⟨v, (bool_implies_false _ _).mp (Bool.eq_false_iff.mpr invalid)⟩
  · rintro ⟨v, selected, invalid⟩
    apply List.all_eq_false.mpr
    exact ⟨v, registered v,
      Bool.eq_false_iff.mp ((bool_implies_false _ _).mpr ⟨selected, invalid⟩)⟩

variable [DecidableEq V]

@[expose] def rawCandidate (I : CollectInputs V) (w v : V) : Bool :=
  I.edge w v && decide (w ≠ v) && !I.back w v

@[expose] def liftedRead (I : CollectInputs V) (k v : V) : Bool :=
  I.vertices.any (fun w => rawCandidate I w v && decide (I.lift w = k))

@[expose] def expand (I : CollectInputs V) (k v : V) : Bool :=
  liftedRead I k v && decide (k ≠ I.head) && decide (I.eff k ≠ some I.head)

@[expose] def checkAt (I : CollectInputs V) (v : V) : Bool :=
  allImplies I.vertices (fun w => rawCandidate I w v) (fun w => I.allowed (I.lift w))

@[expose] def collectValidate (I : CollectInputs V) : Option (List V) :=
  if allImplies I.vertices I.seeds I.allowed then
    checkedWorklist (expand I) (checkAt I) I.vertices I.seeds
  else none

theorem rawCandidate_iff (I : CollectInputs V) (w v : V) :
    rawCandidate I w v = true ↔ I.edge w v = true ∧ w ≠ v ∧ I.back w v = false := by
  simp [rawCandidate, and_assoc]

theorem liftedRead_iff (I : CollectInputs V) (k v : V) :
    liftedRead I k v = true ↔
      ∃ w, w ∈ I.vertices ∧ rawCandidate I w v = true ∧ I.lift w = k := by
  simp [liftedRead]

theorem expand_iff (I : CollectInputs V) (k v : V) :
    expand I k v = true ↔
      liftedRead I k v = true ∧ k ≠ I.head ∧ I.eff k ≠ some I.head := by
  simp [expand, and_assoc]

theorem collect_success (I : CollectInputs V) (registered : ∀ v, v ∈ I.vertices)
    (body : List V) :
    collectValidate I = some body ↔
      (∀ s, I.seeds s = true → I.allowed s = true) ∧
      body = worklist (expand I) I.vertices I.seeds ∧
      ∀ v, v ∈ body → ∀ w, rawCandidate I w v = true → I.allowed (I.lift w) = true := by
  by_cases seedsValid : allImplies I.vertices I.seeds I.allowed = true
  · rw [collectValidate, if_pos seedsValid, checkedWorklist_success]
    have seedCheck := (allImplies_true _ registered _ _).mp seedsValid
    constructor
    · intro result
      refine ⟨seedCheck, result.1, ?_⟩
      intro v present
      exact (allImplies_true _ registered _ _).mp (result.2 v present)
    · intro result
      refine ⟨result.2.1, ?_⟩
      intro v present
      exact (allImplies_true _ registered _ _).mpr (result.2.2 v present)
  · rw [collectValidate, if_neg seedsValid]
    constructor
    · intro impossible
      contradiction
    · intro result
      exact False.elim (seedsValid ((allImplies_true _ registered _ _).mpr result.1))

theorem collect_rejection (I : CollectInputs V) (registered : ∀ v, v ∈ I.vertices) :
    collectValidate I = none ↔
      (∃ s, I.seeds s = true ∧ I.allowed s = false) ∨
      ∃ v, v ∈ worklist (expand I) I.vertices I.seeds ∧
        ∃ w, rawCandidate I w v = true ∧ I.allowed (I.lift w) = false := by
  by_cases seedsValid : allImplies I.vertices I.seeds I.allowed = true
  · rw [collectValidate, if_pos seedsValid, checkedWorklist_rejection]
    constructor
    · rintro ⟨v, present, invalid⟩
      exact Or.inr ⟨v, present, (allImplies_false _ registered _ _).mp invalid⟩
    · intro rejected
      rcases rejected with invalidSeed | invalidPredecessor
      · obtain ⟨s, seed, invalid⟩ := invalidSeed
        have valid := (allImplies_true _ registered _ _).mp seedsValid s seed
        rw [invalid] at valid
        contradiction
      · obtain ⟨v, present, invalid⟩ := invalidPredecessor
        exact ⟨v, present, (allImplies_false _ registered _ _).mpr invalid⟩
  · rw [collectValidate, if_neg seedsValid]
    constructor
    · intro _
      exact Or.inl ((allImplies_false _ registered _ _).mp (Bool.eq_false_iff.mpr seedsValid))
    · intro _
      rfl

theorem collected_body_exact (I : CollectInputs V) (registered : ∀ v, v ∈ I.vertices)
    {body : List V} (success : collectValidate I = some body) (v : V) :
    v ∈ body ↔ PredClosure (fun k u => expand I k u = true) (fun k => I.seeds k = true) v := by
  rw [((collect_success I registered body).mp success).2.1]
  exact worklist_exact_registered _ _ registered _ v

theorem collected_body_single_pop (I : CollectInputs V) (registered : ∀ v, v ∈ I.vertices)
    {body : List V} (success : collectValidate I = some body) :
    body.Nodup ∧ body.length ≤ I.vertices.length := by
  rw [((collect_success I registered body).mp success).2.1]
  have spec := worklist_spec (expand I) I.vertices I.seeds
  exact ⟨spec.once, spec.pops⟩

structure Overlay (V : Type u) where
  heads : V → Option (Option V)
  records : List (Option V × List V)

@[expose] def writeBody (overlay : Overlay V) (head : V) (body : List V) : Overlay V where
  heads := fun v => if v ∈ body then some (some head) else overlay.heads v
  records := overlay.records ++ [(some head, body)]

def collectIntoOverlay (I : CollectInputs V) (overlay : Overlay V) :
    Option (List V) × Overlay V :=
  match collectValidate I with
  | none => (none, overlay)
  | some body => (some body, writeBody overlay I.head body)

theorem collector_result (I : CollectInputs V) (overlay : Overlay V) :
    (collectIntoOverlay I overlay).1 = collectValidate I := by
  unfold collectIntoOverlay
  cases collectValidate I <;> rfl

theorem collector_rejection_frame (I : CollectInputs V) (overlay : Overlay V)
    (rejected : (collectIntoOverlay I overlay).1 = none) :
    collectIntoOverlay I overlay = (none, overlay) := by
  have failed : collectValidate I = none := (collector_result I overlay).symm.trans rejected
  simp [collectIntoOverlay, failed]

theorem collector_success_writes (I : CollectInputs V) (overlay : Overlay V) (body : List V)
    (success : (collectIntoOverlay I overlay).1 = some body) :
    collectIntoOverlay I overlay = (some body, writeBody overlay I.head body) := by
  have collected : collectValidate I = some body := (collector_result I overlay).symm.trans success
  simp [collectIntoOverlay, collected]

theorem body_write_member (overlay : Overlay V) (head : V) (body : List V)
    (v : V) (present : v ∈ body) :
    (writeBody overlay head body).heads v = some (some head) := by
  simp [writeBody, present]

theorem body_write_frame (overlay : Overlay V) (head : V) (body : List V)
    (v : V) (outside : v ∉ body) :
    (writeBody overlay head body).heads v = overlay.heads v := by
  simp [writeBody, outside]

theorem body_write_record (overlay : Overlay V) (head : V) (body : List V) :
    (writeBody overlay head body).records = overlay.records ++ [(some head, body)] := rfl

theorem collected_body_allowed (I : CollectInputs V) (registered : ∀ v, v ∈ I.vertices)
    {body : List V} (success : collectValidate I = some body) {v : V} (included : v ∈ body) :
    I.allowed v = true := by
  have checked := (collect_success I registered body).mp success
  have closure := (collected_body_exact I registered success v).mp included
  induction closure with
  | seed start => exact checked.1 _ start
  | @pred k u edge previous _ =>
    have readNode := (collected_body_exact I registered success u).mpr previous
    have read := ((expand_iff I k u).mp edge).1
    obtain ⟨w, _, candidate, lifted⟩ := (liftedRead_iff I k u).mp read
    have valid := checked.2.2 u readNode w candidate
    rwa [lifted] at valid

end LNF.Reducible