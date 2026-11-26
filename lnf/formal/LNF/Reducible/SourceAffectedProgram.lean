module

public import LNF.Reducible.SourceHeaderProgram
public import LNF.Reducible.RehangPreparationWork

public section

/-! Literal affected discovery: own-header tests, committed OLD reads,
CURRENT interval tests and duplicate set insertion attempts. The physical
set representation is constructed, not supplied as a desired affected set.
API/scalar/helper counts remain separate from Python hash runtime. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourcePreparationEvent (V : Type u) where
  | header : SourceHeaderEvent V → SourcePreparationEvent V
  | createAffected : SourcePreparationEvent V
  | unpackOverlay : SourcePreparationEvent V
  | declareLift : SourcePreparationEvent V
  | movedSlot : V → SourcePreparationEvent V
  | movedStop : SourcePreparationEvent V
  | typeRead : V → SourcePreparationEvent V
  | comparison : SourcePreparationEvent V
  | affectedAdd : V → SourcePreparationEvent V
  | affectedContains : V → SourcePreparationEvent V
  | getHeader : V → SourcePreparationEvent V
  | readHeader : V → SourcePreparationEvent V
  | assignHeader : SourcePreparationEvent V
  | zeroTest : SourcePreparationEvent V
  | negate : SourcePreparationEvent V
  | liftCall : V → SourcePreparationEvent V
  | liftReturn : SourcePreparationEvent V
  | writeLift : V → SourcePreparationEvent V
  | createSingleton : SourcePreparationEvent V
  | singletonInsert : V → SourcePreparationEvent V
  | makeNoneRecord : SourcePreparationEvent V
  | recordAppend : SourcePreparationEvent V
  | affectedLen : SourcePreparationEvent V
  | dictionarySlot : Option V → SourcePreparationEvent V
  | dictionaryStop : SourcePreparationEvent V
  | movedContains : V → SourcePreparationEvent V
  | overlayContains : V → SourcePreparationEvent V
  | continueSlot : SourcePreparationEvent V

omit [DecidableEq V] in
theorem sourcePreparationAncestor_value (J : Jungle V) (header node : V) :
    (sourceAncestorProgram J (some header) node).1 = decide (intervalAncestor J header node) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [rootAwareAncestor, decide_eq_true_eq] using sourceAncestorProgram_value J (some header) node

/-- Each current header is inserted BEFORE testing the while guard. A
skipped header reads its OLD parent and the recursive entry retains the
next nonzero test and insertion, including a final zero guard. -/
@[expose] def sourceAffectedChainProgram (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (origin : V) (current : Option V) :
    List V × List (SourcePreparationEvent V) :=
  match current with
  | none => ([], [.zeroTest, .zeroTest])
  | some header =>
    let ancestor := sourceAncestorProgram new (some header) origin
    let before := [.zeroTest, .affectedAdd header, .zeroTest] ++ ancestor.2.map .header ++ [.negate]
    if ancestor.1 then ([header], before)
    else
      match next : headers header with
      | none => ([header], before ++ [.readHeader header, .assignHeader, .zeroTest, .zeroTest])
      | some parent =>
        let tail := sourceAffectedChainProgram old new headers strict origin (some parent)
        (header :: tail.1, before ++ [.readHeader header, .assignHeader] ++ tail.2)
termination_by match current with | none => 0 | some header => old.pre (some header)
decreasing_by exact strict header parent next

omit [DecidableEq V] in
theorem sourceAffectedChainProgram_value (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (origin : V) (current : Option V) :
    (sourceAffectedChainProgram old new headers strict origin current).1 =
      affectedChain old new headers strict origin current := by
  cases current with
  | none => rw [sourceAffectedChainProgram, affectedChain]
  | some header =>
    rw [sourceAffectedChainProgram, affectedChain]
    simp only [sourcePreparationAncestor_value, decide_eq_true_eq]
    by_cases valid : intervalAncestor new header origin
    · simp only [ite_eq_left valid]
    · simp only [ite_eq_right valid]
      cases next : headers header with
      | none => simp [sourceAffectedChainProgram, next]
      | some parent =>
        simp only [next]
        exact congrArg (List.cons header) (sourceAffectedChainProgram_value old new headers strict origin (some parent))
termination_by match current with | none => 0 | some header => old.pre (some header)
decreasing_by exact strict header parent next

omit [DecidableEq V] in
theorem sourceAffectedChainProgram_run (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (origin : V) (current : Option V) :
    AffectedRun new headers origin current (sourceAffectedChainProgram old new headers strict origin current).1 := by
  rw [sourceAffectedChainProgram_value]
  exact affectedChain_run old new headers strict origin current

omit [DecidableEq V] in
theorem sourceAffectedChainProgram_work (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (origin : V) (current : Option V) :
    (sourceAffectedChainProgram old new headers strict origin current).2.length ≤
      2 + 18 * (affectedChain old new headers strict origin current).length := by
  cases current with
  | none => simp [sourceAffectedChainProgram, affectedChain]
  | some header =>
    have ancestor := sourceAncestorProgram_operations new (some header) origin
    rw [sourceAffectedChainProgram, affectedChain]
    simp only [sourcePreparationAncestor_value, decide_eq_true_eq]
    by_cases valid : intervalAncestor new header origin
    · simp only [ite_eq_left valid, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    · simp only [ite_eq_right valid]
      cases next : headers header with
      | none =>
        simp only [next, sourceAffectedChainProgram, List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega
      | some parent =>
        have tail := sourceAffectedChainProgram_work old new headers strict origin (some parent)
        simp only [next, List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega
termination_by match current with | none => 0 | some header => old.pre (some header)
decreasing_by exact strict header parent next

@[expose] def sourceAffectedForProgram (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (origin : V) :
    List V × List (SourcePreparationEvent V) :=
  let chain := sourceAffectedChainProgram old new headers strict origin (headers origin)
  let own := if types origin = .reducible then [origin] else []
  let add := if types origin = .reducible then [.affectedAdd origin] else []
  (own ++ chain.1, [.movedSlot origin, .typeRead origin, .comparison] ++ add ++
    [.getHeader origin, .assignHeader] ++ chain.2)

omit [DecidableEq V] in
theorem sourceAffectedForProgram_value (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (origin : V) :
    (sourceAffectedForProgram old new headers strict types origin).1 = affectedFor old new headers strict types origin := by
  simp only [sourceAffectedForProgram, affectedFor, sourceAffectedChainProgram_value]

omit [DecidableEq V] in
theorem sourceAffectedForProgram_work (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (origin : V) :
    (sourceAffectedForProgram old new headers strict types origin).2.length ≤
      18 * ((affectedChain old new headers strict origin (headers origin)).length + 1) := by
  have chain := sourceAffectedChainProgram_work old new headers strict origin (headers origin)
  by_cases headed : types origin = .reducible
  · simp only [sourceAffectedForProgram, ite_eq_left headed, List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [sourceAffectedForProgram, ite_eq_right headed, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Mathematical set insertion; emitted events count ALL source insertion
attempts even when this representation retains a previously present key. -/
@[expose] def sourcePreparationSetAdds : List V → List V → List V
  | [], keys => keys
  | key :: rest, keys => sourcePreparationSetAdds rest (sourceSeedSetInsert key keys)

theorem sourcePreparationSetAdds_mem (keys adds : List V) (value : V) :
    value ∈ sourcePreparationSetAdds adds keys ↔ value ∈ keys ∨ value ∈ adds := by
  induction adds generalizing keys with
  | nil => simp [sourcePreparationSetAdds]
  | cons key rest ih =>
    rw [sourcePreparationSetAdds, ih, sourceSeedSetInsert_mem]
    simp only [List.mem_cons]
    constructor
    · rintro ((same | present) | later)
      · exact Or.inr (Or.inl same)
      · exact Or.inl present
      · exact Or.inr (Or.inr later)
    · rintro (present | (same | later))
      · exact Or.inl (Or.inr present)
      · exact Or.inl (Or.inl same)
      · exact Or.inr later

theorem sourcePreparationSetAdds_nodup (keys adds : List V) (unique : keys.Nodup) :
    (sourcePreparationSetAdds adds keys).Nodup := by
  induction adds generalizing keys with
  | nil => exact unique
  | cons key rest ih => exact ih _ (sourceSeedSetInsert_nodup key keys unique)

@[expose] def sourceAffectedPass (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) :
    List V → List V → List V × List (SourcePreparationEvent V)
  | [], keys => (keys, [.movedStop])
  | origin :: rest, keys =>
    let slot := sourceAffectedForProgram old new headers strict types origin
    let next := sourcePreparationSetAdds slot.1 keys
    let tail := sourceAffectedPass old new headers strict types rest next
    (tail.1, slot.2 ++ tail.2)

theorem sourceAffectedPass_mem (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (moved keys : List V) (key : V) :
    key ∈ (sourceAffectedPass old new headers strict types moved keys).1 ↔
      key ∈ keys ∨ key ∈ moved.flatMap (affectedFor old new headers strict types) := by
  induction moved generalizing keys with
  | nil => simp [sourceAffectedPass]
  | cons origin rest ih =>
    simp only [sourceAffectedPass, ih, sourcePreparationSetAdds_mem, sourceAffectedForProgram_value,
      List.flatMap_cons, List.mem_append]
    exact or_assoc

theorem sourceAffectedPass_nodup (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (moved keys : List V) (unique : keys.Nodup) :
    (sourceAffectedPass old new headers strict types moved keys).1.Nodup := by
  induction moved generalizing keys with
  | nil => exact unique
  | cons origin rest ih => exact ih _ (sourcePreparationSetAdds_nodup _ _ unique)

theorem sourceAffectedPass_work (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (moved keys : List V) :
    (sourceAffectedPass old new headers strict types moved keys).2.length ≤
      1 + 18 * affectedWalkInspectionWork (affectedWalkTrace old new headers strict moved) := by
  induction moved generalizing keys with
  | nil => simp [sourceAffectedPass, affectedWalkInspectionWork, affectedWalkTrace, vertexWeightSum]
  | cons origin rest ih =>
    have slot := sourceAffectedForProgram_work old new headers strict types origin
    have tail := ih (sourcePreparationSetAdds (sourceAffectedForProgram old new headers strict types origin).1 keys)
    simp only [sourceAffectedPass, List.length_append, affectedWalkInspectionWork,
      affectedWalkTrace, List.map_cons, vertexWeightSum_cons, Nat.mul_add] at *
    omega

@[expose] def sourceAffectedProgram (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (moved : List V) :
    List V × List (SourcePreparationEvent V) :=
  let pass := sourceAffectedPass old new headers strict types moved []
  (pass.1, [.createAffected] ++ pass.2)

theorem sourceAffectedProgram_represents (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (vertices moved : List V)
    (registered : ∀ key, key ∈ vertices) (key : V) :
    key ∈ (sourceAffectedProgram old new headers strict types moved).1 ↔
      key ∈ affectedSet old new headers strict types vertices moved := by
  simp only [sourceAffectedProgram, sourceAffectedPass_mem, List.not_mem_nil, false_or,
    affectedSet, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun present => ⟨registered key, present⟩, fun pair => pair.2⟩

theorem sourceAffectedProgram_permutation (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (vertices moved : List V)
    (registered : ∀ key, key ∈ vertices) (unique : vertices.Nodup) :
    (sourceAffectedProgram old new headers strict types moved).1.Perm
      (affectedSet old new headers strict types vertices moved) := by
  apply (List.perm_ext_iff_of_nodup (sourceAffectedPass_nodup old new headers strict types moved [] List.nodup_nil)
    (affectedSet_nodup old new headers strict types vertices moved unique)).mpr
  exact sourceAffectedProgram_represents old new headers strict types vertices moved registered

theorem sourceAffectedProgram_work (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (types : V → LoopType) (vertices moved : List V) (registered : ∀ key, key ∈ vertices) :
    (sourceAffectedProgram old new headers strict types moved).2.length ≤
      2 + 18 * moved.length * jungleDepth old vertices := by
  have pass := sourceAffectedPass_work old new headers strict types moved []
  have walks := affectedWalkTrace_cost_le_moved_old_depth old new headers strict links vertices moved registered
  have scaled := Nat.mul_le_mul_left 18 walks
  simp only [sourceAffectedProgram, List.length_append, List.length_cons, List.length_nil]
  simp only [Nat.mul_assoc]
  omega

end LNF.Reducible
