module

public import LNF.Reducible.SourcePreparationProgram

public section

/-! The literal starting-parent comprehension and its two set differences.
The outer option is dictionary presence; the next option is Python None;
the innermost option is the DFS virtual root (zero) or a real vertex.
Set APIs are counted separately from their physical hashing/runtime. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceParentEvent (V : Type u) where
  | createParents : SourceParentEvent V
  | movedSlot : V → SourceParentEvent V
  | dictionaryContains : V → SourceParentEvent V
  | dictionaryRead : V → SourceParentEvent V
  | insertParent : Option (Option V) → SourceParentEvent V
  | movedStop : SourceParentEvent V
  | copyMoved : SourceParentEvent V
  | copyMovedItem : V → SourceParentEvent V
  | subtractMoved : SourceParentEvent V
  | createNoneSet : SourceParentEvent V
  | insertNone : SourceParentEvent V
  | subtractNone : SourceParentEvent V

/-- Ordinary complete DFS predecessor dictionary representation. A real
node has a parent entry, including a zero-valued virtual parent. -/
@[expose] def SourceParentDictionary (J : Jungle V) (lookup : V → Option (Option (Option V))) : Prop :=
  ∀ node, lookup node = some (some (J.parent node))

@[expose] def sourceParentFirstPass (lookup : V → Option (Option (Option V))) :
    List V → List (Option (Option V)) → List (Option (Option V)) × List (SourceParentEvent V)
  | [], keys => (keys, [.movedStop])
  | node :: rest, keys =>
    match lookup node with
    | none =>
      let tail := sourceParentFirstPass lookup rest keys
      (tail.1, [.movedSlot node, .dictionaryContains node] ++ tail.2)
    | some parent =>
      let tail := sourceParentFirstPass lookup rest (sourceSeedSetInsert parent keys)
      (tail.1, [.movedSlot node, .dictionaryContains node, .dictionaryRead node, .insertParent parent] ++ tail.2)

theorem sourceParentFirstPass_mem (lookup : V → Option (Option (Option V)))
    (moved : List V) (keys : List (Option (Option V))) (parent : Option (Option V)) :
    parent ∈ (sourceParentFirstPass lookup moved keys).1 ↔
      parent ∈ keys ∨ ∃ node, node ∈ moved ∧ lookup node = some parent := by
  induction moved generalizing keys with
  | nil => simp [sourceParentFirstPass]
  | cons node rest ih =>
    cases entry : lookup node with
    | none => simp [sourceParentFirstPass, entry, ih]
    | some value =>
      simp only [sourceParentFirstPass, entry, ih, sourceSeedSetInsert_mem, List.mem_cons]
      constructor
      · rintro ((same | old) | ⟨other, included, found⟩)
        · exact Or.inr ⟨node, Or.inl rfl, by rw [entry, same]⟩
        · exact Or.inl old
        · exact Or.inr ⟨other, Or.inr included, found⟩
      · rintro (old | ⟨other, included, found⟩)
        · exact Or.inl (Or.inr old)
        · rcases included with same | later
          · subst other
            have equal := Option.some.inj (entry.symm.trans found)
            exact Or.inl (Or.inl equal.symm)
          · exact Or.inr ⟨other, later, found⟩

theorem sourceParentFirstPass_nodup (lookup : V → Option (Option (Option V)))
    (moved : List V) (keys : List (Option (Option V))) (unique : keys.Nodup) :
    (sourceParentFirstPass lookup moved keys).1.Nodup := by
  induction moved generalizing keys with
  | nil => exact unique
  | cons node rest ih =>
    cases entry : lookup node with
    | none => simpa only [sourceParentFirstPass, entry] using ih keys unique
    | some parent =>
      simpa only [sourceParentFirstPass, entry] using ih _ (sourceSeedSetInsert_nodup parent keys unique)

theorem sourceParentFirstPass_work (lookup : V → Option (Option (Option V)))
    (moved : List V) (keys : List (Option (Option V))) :
    (sourceParentFirstPass lookup moved keys).2.length ≤ 1 + 4 * moved.length := by
  induction moved generalizing keys with
  | nil => simp [sourceParentFirstPass]
  | cons node rest ih =>
    cases entry : lookup node with
    | none =>
      have tail := ih keys
      simp only [sourceParentFirstPass, entry, List.length_append, List.length_cons, List.length_nil]
      omega
    | some parent =>
      have tail := ih (sourceSeedSetInsert parent keys)
      simp only [sourceParentFirstPass, entry, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Mathematical representation of subtracting moved real keys, then
Python None. Zero remains a starting value and is skipped by the while guard. -/
@[expose] def sourceParentDifference (moved : List V) : Option (Option V) → Option (Option V)
  | none => none
  | some none => some none
  | some (some node) => if node ∈ moved then none else some (some node)

@[expose] def sourceParentsProgram (lookup : V → Option (Option (Option V))) (moved : List V) :
    List (Option V) × List (SourceParentEvent V) :=
  let raw := sourceParentFirstPass lookup moved []
  (raw.1.filterMap (sourceParentDifference moved),
    [.createParents] ++ raw.2 ++ [.copyMoved] ++ moved.map .copyMovedItem ++
      [.subtractMoved, .createNoneSet, .insertNone, .subtractNone])

theorem sourceParentsProgram_mem (J : Jungle V) (lookup : V → Option (Option (Option V)))
    (representation : SourceParentDictionary J lookup) (moved : List V) (parent : Option V) :
    parent ∈ (sourceParentsProgram lookup moved).1 ↔
      (∃ node, node ∈ moved ∧ J.parent node = parent) ∧
        (∀ real, parent = some real → real ∉ moved) := by
  simp only [sourceParentsProgram, List.mem_filterMap]
  constructor
  · rintro ⟨value, present, retained⟩
    have raw := (sourceParentFirstPass_mem lookup moved [] value).mp present
    rcases raw with absent | ⟨node, included, entry⟩
    · exact False.elim (List.not_mem_nil absent)
    · rw [representation node] at entry
      have equal := Option.some.inj entry
      subst value
      cases actual : J.parent node with
      | none =>
        simp only [actual, sourceParentDifference] at retained
        have same := Option.some.inj retained
        subst parent
        exact ⟨⟨node, included, actual⟩, by intro real impossible; cases impossible⟩
      | some real =>
        by_cases inside : real ∈ moved
        · simp [actual, sourceParentDifference, inside] at retained
        · simp only [actual, sourceParentDifference, ite_eq_right inside] at retained
          have same := Option.some.inj retained
          subst parent
          refine ⟨⟨node, included, actual⟩, ?_⟩
          intro other same
          exact (Option.some.inj same) ▸ inside
  · rintro ⟨⟨node, included, entry⟩, outside⟩
    refine ⟨some parent, (sourceParentFirstPass_mem lookup moved [] (some parent)).mpr
      (Or.inr ⟨node, included, by rw [representation node, entry]⟩), ?_⟩
    cases parent with
    | none => rfl
    | some real => simp [sourceParentDifference, outside real rfl]

theorem sourceParentDifference_kept (moved : List V) (value : Option (Option V)) (parent : Option V)
    (kept : sourceParentDifference moved value = some parent) : value = some parent := by
  cases value with
  | none => cases kept
  | some value =>
    cases value with
    | none => exact kept
    | some node =>
      by_cases included : node ∈ moved
      · simp [sourceParentDifference, included] at kept
      · simpa only [sourceParentDifference, ite_eq_right included] using kept

theorem sourceParentsProgram_nodup (lookup : V → Option (Option (Option V))) (moved : List V) :
    (sourceParentsProgram lookup moved).1.Nodup := by
  have unique := sourceParentFirstPass_nodup lookup moved [] List.nodup_nil
  apply unique.filterMap
  intro left right different a ha b hb equal
  apply different
  rw [sourceParentDifference_kept moved left a ha, sourceParentDifference_kept moved right b hb, equal]

theorem sourceParentsProgram_represents (J : Jungle V) (lookup : V → Option (Option (Option V)))
    (representation : SourceParentDictionary J lookup) (vertices moved : List V)
    (registered : ∀ node, node ∈ vertices) (unique : vertices.Nodup) :
    ((sourceParentsProgram lookup moved).1.filterMap id).Perm (reattachmentParents J vertices moved) := by
  have realUnique : ((sourceParentsProgram lookup moved).1.filterMap id).Nodup := by
    apply (sourceParentsProgram_nodup lookup moved).filterMap
    intro a b different c ha d hb same
    apply different
    change a = some c at ha
    change b = some d at hb
    rw [ha, hb, same]
  apply (List.perm_ext_iff_of_nodup realUnique (unique.filter _)).mpr
  intro parent
  change parent ∈ (sourceParentsProgram lookup moved).1.filterMap id ↔ parent ∈ reattachmentParents J vertices moved
  rw [reattachmentParents_mem J vertices moved registered]
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨value, present, retained⟩
    cases value with
    | none => cases retained
    | some real =>
      have same := Option.some.inj retained
      subst real
      obtain ⟨origin, outside⟩ := (sourceParentsProgram_mem J lookup representation moved (some parent)).mp present
      exact ⟨outside parent rfl, origin⟩
  · rintro ⟨outside, node, included, parentEq⟩
    refine ⟨some parent, (sourceParentsProgram_mem J lookup representation moved (some parent)).mpr
      ⟨⟨node, included, parentEq⟩, ?_⟩, rfl⟩
    intro other same
    exact (Option.some.inj same) ▸ outside

theorem sourceParentFirstPass_length (lookup : V → Option (Option (Option V)))
    (moved : List V) (keys : List (Option (Option V))) :
    (sourceParentFirstPass lookup moved keys).1.length ≤ moved.length + keys.length := by
  induction moved generalizing keys with
  | nil => simp [sourceParentFirstPass]
  | cons node rest ih =>
    cases entry : lookup node with
    | none =>
      have tail := ih keys
      simp only [sourceParentFirstPass, entry, List.length_cons]
      omega
    | some parent =>
      have tail := ih (sourceSeedSetInsert parent keys)
      have inserted := sourceSeedSetInsert_length parent keys
      simp only [sourceParentFirstPass, entry, List.length_cons]
      omega

theorem sourceParentsProgram_length (lookup : V → Option (Option (Option V))) (moved : List V) :
    (sourceParentsProgram lookup moved).1.length ≤ moved.length := by
  have raw := sourceParentFirstPass_length lookup moved []
  have filtered := List.length_filterMap_le (sourceParentDifference moved) (sourceParentFirstPass lookup moved []).1
  simp only [List.length_nil, Nat.add_zero] at raw
  exact Nat.le_trans filtered raw

theorem sourceParentsProgram_work (lookup : V → Option (Option (Option V))) (moved : List V) :
    (sourceParentsProgram lookup moved).2.length ≤ 7 + 5 * moved.length := by
  have first := sourceParentFirstPass_work lookup moved []
  simp only [sourceParentsProgram, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

end LNF.Reducible
