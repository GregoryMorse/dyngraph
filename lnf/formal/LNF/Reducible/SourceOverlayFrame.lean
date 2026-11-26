module

public import LNF.Reducible.SourceRepairRun

public section

/-! Frames between source body-set enumeration and reference enumeration.
Capture order is preserved; only the order inside each captured body varies.
These are derived representation equalities, not assumed output families. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

def SourceRecordEquivalent (left right : Option V × List V) : Prop :=
  left.1 = right.1 ∧ left.2.Perm right.2

inductive SourceRecordsEquivalent : List (Option V × List V) → List (Option V × List V) → Prop where
  | nil : SourceRecordsEquivalent [] []
  | cons {left right : Option V × List V} {rest other : List (Option V × List V)} :
      SourceRecordEquivalent left right → SourceRecordsEquivalent rest other →
      SourceRecordsEquivalent (left :: rest) (right :: other)

@[expose] def SourceOverlayEquivalent (left right : Overlay V) : Prop :=
  left.heads = right.heads ∧ SourceRecordsEquivalent left.records right.records

@[expose] def SourceOutcomeEquivalent (left right : Option (Overlay V)) : Prop :=
  match left, right with
  | none, none => True
  | some l, some r => SourceOverlayEquivalent l r
  | _, _ => False

theorem sourceRecordEquivalent_refl (record : Option V × List V) : SourceRecordEquivalent record record :=
  ⟨rfl, List.Perm.refl _⟩

theorem sourceOverlayEquivalent_refl (overlay : Overlay V) : SourceOverlayEquivalent overlay overlay := by
  refine ⟨rfl, ?_⟩
  induction overlay.records with
  | nil => exact SourceRecordsEquivalent.nil
  | cons record rest ih => exact SourceRecordsEquivalent.cons (sourceRecordEquivalent_refl record) ih

theorem sourceRecordsEquivalent_append {left right rest other : List (Option V × List V)}
    (same : SourceRecordsEquivalent left right) (tail : SourceRecordsEquivalent rest other) :
    SourceRecordsEquivalent (left ++ rest) (right ++ other) := by
  induction same with
  | nil => exact tail
  | cons record _ ih => exact SourceRecordsEquivalent.cons record ih

theorem sourceOutcomeEquivalent_isSome {left right : Option (Overlay V)}
    (same : SourceOutcomeEquivalent left right) : left.isSome = right.isSome := by
  cases left <;> cases right <;> simp_all [SourceOutcomeEquivalent]

variable [DecidableEq V]

theorem sourceOverlayEquivalent_write {left right : Overlay V} (same : SourceOverlayEquivalent left right)
    (head : V) (body other : List V) (members : body.Perm other) :
    SourceOverlayEquivalent (writeBody left head body) (writeBody right head other) := by
  refine ⟨?_, ?_⟩
  · funext key
    by_cases included : key ∈ body
    · have present : key ∈ other := members.mem_iff.mp included
      simp only [writeBody, ite_eq_left included, ite_eq_left present]
    · have outside : key ∉ other := fun present => included (members.mem_iff.mpr present)
      simp only [writeBody, ite_eq_right included, ite_eq_right outside]
      exact congrFun same.1 key
  · exact sourceRecordsEquivalent_append same.2 (SourceRecordsEquivalent.cons ⟨rfl, members⟩ SourceRecordsEquivalent.nil)

theorem repairSeeds_heads_congr (I : CollapseInputs V) (headers : V → Option V)
    (left right : Overlay V) (leftProper : ProperEffective I.jungle headers left)
    (rightProper : ProperEffective I.jungle headers right) (same : left.heads = right.heads) (head : V) :
    repairSeeds I headers left leftProper head = repairSeeds I headers right rightProper head := by
  cases left with
  | mk leftHeads leftRecords =>
    cases right with
    | mk rightHeads rightRecords =>
      cases same
      rfl

theorem repairCollection_heads_congr (I : CollapseInputs V) (headers : V → Option V)
    (left right : Overlay V) (leftProper : ProperEffective I.jungle headers left)
    (rightProper : ProperEffective I.jungle headers right) (same : left.heads = right.heads) (head : V) :
    repairCollection I headers left leftProper head = repairCollection I headers right rightProper head := by
  cases left with
  | mk leftHeads leftRecords =>
    cases right with
    | mk rightHeads rightRecords =>
      cases same
      rfl

theorem sourceCollectRun_success_shape (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {seeds pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I incoming seeds pops rows result) (body : List V) (success : result = some body) :
    pops = body ∧ body.Nodup := by
  cases run with
  | rejectSeed _ => contradiction
  | start _ loop =>
    have checked := sourceCollectLoopRun_checked I registered incoming representation loop
    have shape := checkedWorklistRun_success checked body success
    have once := (checkedWorklistRun_single_pop checked).1
    exact ⟨shape.1, shape.1 ▸ once⟩

theorem sourceCollectRun_success_permutation (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ I.seeds key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I incoming seeds pops rows result) (body : List V) (success : result = some body) :
    body.Perm (structuralCollectBody I) :=
  (List.perm_ext_iff_of_nodup (sourceCollectRun_success_shape I registered incoming representation run body success).2
    (structuralCollectBody_finite I).1).mpr
    (sourceCollectRun_success_structural_members I registered incoming representation seeds seedRepresentation run body success)

theorem sourceRepairRun_reference_success (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
    {pops : List V} {rows : List (V × List V × List V)}
    (body : List V)
    (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops rows (some body)) :
    ∃ canonical, collectValidate (repairCollection I headers overlay proper head) = some canonical ∧ body.Perm canonical := by
  have acceptance := sourceCollectRun_acceptance _ registered incoming representation seeds seedRepresentation run
  cases expected : collectValidate (repairCollection I headers overlay proper head) with
  | none => simp only [expected] at acceptance; contradiction
  | some canonical =>
    refine ⟨canonical, rfl, ?_⟩
    rw [repairStructuralBody_success I registered headers overlay proper head expected]
    exact sourceCollectRun_success_permutation _ registered incoming representation seeds seedRepresentation run body rfl

theorem sourceRepairRun_reference_rejection (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
    {pops : List V} {rows : List (V × List V × List V)}
    (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops rows none) :
    collectValidate (repairCollection I headers overlay proper head) = none := by
  have acceptance := sourceCollectRun_acceptance _ registered incoming representation seeds seedRepresentation run
  cases expected : collectValidate (repairCollection I headers overlay proper head) with
  | none => rfl
  | some canonical => simp only [expected] at acceptance; contradiction

end LNF.Reducible
