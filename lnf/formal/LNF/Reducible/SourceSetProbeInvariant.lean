module

public import LNF.Reducible.SourceSetProbeMutation
public import LNF.PythonSetProbePlacement

public section

/-! Derive logical lookup agreement from physical key/cache/object-value and
no-hole placement invariants. Empty birth establishes the invariants; the
SAME actual ordinary add/discard indexed writes preserve them and uniqueness.
These are finite array/control results. Hash-word casts, concrete integer
hash/equality, heap/callback/refcount and resize/clean-rehash realization are
not replaced by supplied accepted lookup answers or desired costs. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def SourceSetProbeKeysValid (entries : List (PythonSetProbeEntry V)) (hash : V → Int) (objectValue : Nat → V) : Prop :=
  ∀ position key identity cached, sourceSetProbeArray entries position = .active key identity cached →
    cached = hash key ∧ objectValue identity = key

@[expose] def SourceSetProbePlacement (entries : List (PythonSetProbeEntry V)) (tableBits : Nat) (hashWord : Int → Nat) : Prop :=
  ∀ position key identity cached, sourceSetProbeArray entries position = .active key identity cached →
    PythonSetProbeRoute (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits (hashWord cached)) position

@[expose] def SourceSetProbeInvariant (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) : Prop :=
  SourceSetProbeKeysValid entries hash objectValue ∧ SourceSetProbePlacement entries tableBits hashWord ∧
    (sourceSetProbeKeys entries).Nodup

omit [DecidableEq V] in
theorem sourceSetProbeArray_active_inside (entries : List (PythonSetProbeEntry V)) (position : Nat)
    (key : V) (identity : Nat) (hash : Int) (active : sourceSetProbeArray entries position = .active key identity hash) :
    position < entries.length := by
  by_cases inside : position < entries.length
  · exact inside
  · have missing := List.getElem?_eq_none (Nat.le_of_not_lt inside)
    simp only [sourceSetProbeArray, missing, Option.getD_none] at active
    cases active

omit [DecidableEq V] in
theorem sourceSetProbeKeys_mem (entries : List (PythonSetProbeEntry V)) (query : V) :
    query ∈ sourceSetProbeKeys entries ↔
      ∃ position identity cached, sourceSetProbeArray entries position = .active query identity cached := by
  constructor
  · intro present
    obtain ⟨slot, member, key⟩ := List.mem_filterMap.mp present
    obtain ⟨entry, member, decoded⟩ := List.mem_map.mp member
    rw [← decoded] at key
    cases entry with
    | empty | dummy => cases key
    | active value identity cached =>
      have same : value = query := Option.some.inj key
      subst value
      obtain ⟨position, inside, actual⟩ := List.mem_iff_getElem.mp member
      exact ⟨position, identity, cached, by simp only [sourceSetProbeArray, List.getElem?_eq_getElem inside, actual, Option.getD_some]⟩
  · rintro ⟨position, identity, cached, active⟩
    have inside := sourceSetProbeArray_active_inside entries position query identity cached active
    have actual : entries[position] = .active query identity cached := by
      simpa only [sourceSetProbeArray, List.getElem?_eq_getElem inside, Option.getD_some] using active
    apply List.mem_filterMap.mpr
    refine ⟨.active query, List.mem_map.mpr ⟨.active query identity cached, ?_, rfl⟩, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨position, inside, actual⟩

theorem sourceSetProbeRun_agrees (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (valid : SourceSetProbeKeysValid entries hash objectValue) (placed : SourceSetProbePlacement entries tableBits hashWord)
    (query : V) (identity : Nat) (object : objectValue identity = query)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity (hash query)
      (pythonSetProbeInitial tableBits (hashWord (hash query))) answer positions rounds comparisons) :
    answer.2 = true ↔ query ∈ sourceSetProbeKeys entries := by
  constructor
  · intro found
    obtain ⟨key, pointer, active, identical | equal⟩ := sourceSetProbeRun_active entries tableBits query identity (hash query) (hashWord (hash query)) run found
    · have matchValue := (valid answer.1 key pointer (hash query) active).2
      have same : key = query := by rw [identical, object] at matchValue; exact matchValue.symm
      exact (sourceSetProbeKeys_mem entries query).mpr ⟨answer.1, pointer, hash query, by rwa [same] at active⟩
    · exact (sourceSetProbeKeys_mem entries query).mpr ⟨answer.1, pointer, hash query, by rwa [equal] at active⟩
  · intro present
    obtain ⟨position, pointer, cached, active⟩ := (sourceSetProbeKeys_mem entries query).mp present
    have same := (valid position query pointer cached active).1
    have route := placed position query pointer cached active
    rw [same] at route active
    have test : (pythonSetProbeTest query identity (hash query) (sourceSetProbeArray entries position)).1 = some true :=
      (pythonSetProbeTest_found query identity (hash query) _).mpr ⟨query, pointer, hash query, active, rfl, Or.inr rfl⟩
    exact pythonSetProbeRun_route_hit _ _ _ _ _ _ position test run route

omit [DecidableEq V] in
theorem sourceSetProbeKeysValid_write_add (entries : List (PythonSetProbeEntry V))
    (hash : V → Int) (objectValue : Nat → V) (valid : SourceSetProbeKeysValid entries hash objectValue)
    (index : Nat) (inside : index < entries.length) (query : V) (identity : Nat) (object : objectValue identity = query) :
    SourceSetProbeKeysValid (sourceSetProbeWrite entries index (.active query identity (hash query))) hash objectValue := by
  intro position key pointer cached active
  by_cases same : index = position
  · subst position
    rw [sourceSetProbeWrite_self entries index _ inside] at active
    cases active
    exact ⟨rfl, object⟩
  · rw [sourceSetProbeWrite_other entries index position _ same] at active
    exact valid position key pointer cached active

theorem sourceSetProbePlacement_write_add (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (hashWord : Int → Nat) (placed : SourceSetProbePlacement entries tableBits hashWord)
    (index : Nat) (inside : index < entries.length) (query : V) (identity : Nat) (hash : Int)
    (route : PythonSetProbeRoute (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits (hashWord hash)) index) :
    SourceSetProbePlacement (sourceSetProbeWrite entries index (.active query identity hash)) tableBits hashWord := by
  have preserved := sourceSetProbeWrite_nonempty entries index inside (.active query identity hash) (by intro empty; cases empty)
  intro position key pointer cached active
  apply pythonSetProbeRoute_mono (sourceSetProbeArray entries) _ 64 tableBits _ position preserved
  by_cases same : index = position
  · subst position
    rw [sourceSetProbeWrite_self entries index _ inside] at active
    cases active
    exact route
  · rw [sourceSetProbeWrite_other entries index position _ same] at active
    exact placed position key pointer cached active

omit [DecidableEq V] in
theorem sourceSetProbeKeysValid_write_discard (entries : List (PythonSetProbeEntry V))
    (hash : V → Int) (objectValue : Nat → V) (valid : SourceSetProbeKeysValid entries hash objectValue)
    (index : Nat) (inside : index < entries.length) :
    SourceSetProbeKeysValid (sourceSetProbeWrite entries index .dummy) hash objectValue := by
  intro position key pointer cached active
  by_cases same : index = position
  · subst position
    rw [sourceSetProbeWrite_self entries index _ inside] at active
    cases active
  · rw [sourceSetProbeWrite_other entries index position _ same] at active
    exact valid position key pointer cached active

theorem sourceSetProbePlacement_write_discard (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (hashWord : Int → Nat) (placed : SourceSetProbePlacement entries tableBits hashWord)
    (index : Nat) (inside : index < entries.length) :
    SourceSetProbePlacement (sourceSetProbeWrite entries index .dummy) tableBits hashWord := by
  have preserved := sourceSetProbeWrite_nonempty entries index inside .dummy (by intro empty; cases empty)
  intro position key pointer cached active
  by_cases same : index = position
  · subst position
    rw [sourceSetProbeWrite_self entries index _ inside] at active
    cases active
  · rw [sourceSetProbeWrite_other entries index position _ same] at active
    exact pythonSetProbeRoute_mono (sourceSetProbeArray entries) _ 64 tableBits _ position preserved
      (placed position key pointer cached active)

theorem sourceSetProbeAddSlots_invariant (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (invariant : SourceSetProbeInvariant entries tableBits hash hashWord objectValue)
    (query : V) (identity : Nat) (object : objectValue identity = query)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity (hash query)
      (pythonSetProbeInitial tableBits (hashWord (hash query))) answer positions rounds comparisons) :
    SourceSetProbeInvariant (sourceSetProbeAddSlots entries query identity (hash query) answer) tableBits hash hashWord objectValue := by
  rcases invariant with ⟨valid, placed, unique⟩
  cases found : answer.2 with
  | true => simpa only [sourceSetProbeAddSlots, found, ite_true, SourceSetProbeInvariant] using And.intro valid (And.intro placed unique)
  | false =>
    simp only [sourceSetProbeAddSlots, found, Bool.false_eq_true, ite_false, SourceSetProbeInvariant]
    have inside := sourceSetProbeRun_answer_inside entries tableBits capacity query identity (hash query) (hashWord (hash query)) run
    have unused := sourceSetProbeRun_unused entries tableBits query identity (hash query) (hashWord (hash query)) run found
    have route := pythonSetProbeRun_unused_route _ _ _ _ _ _ run found
    have fresh : query ∉ sourceSetProbeKeys entries := by
      intro present
      have active := (sourceSetProbeRun_agrees entries tableBits hash hashWord objectValue valid placed query identity object run).mpr present
      rw [found] at active
      cases active
    have permutation := sourceSetProbeWrite_add_keys entries answer.1 inside unused query identity (hash query)
    exact ⟨sourceSetProbeKeysValid_write_add entries hash objectValue valid answer.1 inside query identity object,
      sourceSetProbePlacement_write_add entries tableBits hashWord placed answer.1 inside query identity (hash query) route,
      permutation.symm.nodup (List.nodup_cons.mpr ⟨fresh, unique⟩)⟩

theorem sourceSetProbeDiscardSlots_invariant (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (invariant : SourceSetProbeInvariant entries tableBits hash hashWord objectValue)
    (query : V) (identity : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity (hash query)
      (pythonSetProbeInitial tableBits (hashWord (hash query))) answer positions rounds comparisons) :
    SourceSetProbeInvariant (sourceSetProbeDiscardSlots entries answer) tableBits hash hashWord objectValue := by
  rcases invariant with ⟨valid, placed, unique⟩
  cases found : answer.2 with
  | false => simpa only [sourceSetProbeDiscardSlots, found, Bool.false_eq_true, ite_false, SourceSetProbeInvariant] using And.intro valid (And.intro placed unique)
  | true =>
    simp only [sourceSetProbeDiscardSlots, found, ite_true, SourceSetProbeInvariant]
    have inside := sourceSetProbeRun_answer_inside entries tableBits capacity query identity (hash query) (hashWord (hash query)) run
    obtain ⟨key, pointer, active, _⟩ := sourceSetProbeRun_active entries tableBits query identity (hash query) (hashWord (hash query)) run found
    have permutation := sourceSetProbeWrite_discard_keys entries answer.1 inside key pointer (hash query) active
    exact ⟨sourceSetProbeKeysValid_write_discard entries hash objectValue valid answer.1 inside,
      sourceSetProbePlacement_write_discard entries tableBits hashWord placed answer.1 inside,
      (List.nodup_cons.mp (permutation.nodup unique)).2⟩

theorem sourceSetProbeAddSlots_membership (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (invariant : SourceSetProbeInvariant entries tableBits hash hashWord objectValue)
    (query : V) (identity : Nat) (object : objectValue identity = query)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity (hash query)
      (pythonSetProbeInitial tableBits (hashWord (hash query))) answer positions rounds comparisons) (key : V) :
    key ∈ sourceSetProbeKeys (sourceSetProbeAddSlots entries query identity (hash query) answer) ↔
      key = query ∨ key ∈ sourceSetProbeKeys entries := by
  cases found : answer.2 with
  | false =>
    simp only [sourceSetProbeAddSlots, found, Bool.false_eq_true, ite_false]
    have inside := sourceSetProbeRun_answer_inside entries tableBits capacity query identity (hash query) (hashWord (hash query)) run
    have unused := sourceSetProbeRun_unused entries tableBits query identity (hash query) (hashWord (hash query)) run found
    exact (sourceSetProbeWrite_add_keys entries answer.1 inside unused query identity (hash query)).mem_iff.trans List.mem_cons
  | true =>
    simp only [sourceSetProbeAddSlots, found, ite_true]
    have present := (sourceSetProbeRun_agrees entries tableBits hash hashWord objectValue invariant.1 invariant.2.1 query identity object run).mp found
    constructor
    · exact Or.inr
    · rintro (rfl | presentKey)
      · exact present
      · exact presentKey

theorem sourceSetProbeDiscardSlots_membership (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (invariant : SourceSetProbeInvariant entries tableBits hash hashWord objectValue)
    (query : V) (identity : Nat) (object : objectValue identity = query)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity (hash query)
      (pythonSetProbeInitial tableBits (hashWord (hash query))) answer positions rounds comparisons) (key : V) :
    key ∈ sourceSetProbeKeys (sourceSetProbeDiscardSlots entries answer) ↔
      key ∈ sourceSetProbeKeys entries ∧ key ≠ query := by
  cases found : answer.2 with
  | false =>
    simp only [sourceSetProbeDiscardSlots, found, Bool.false_eq_true, ite_false]
    have absent : query ∉ sourceSetProbeKeys entries := by
      intro present
      have active := (sourceSetProbeRun_agrees entries tableBits hash hashWord objectValue invariant.1 invariant.2.1 query identity object run).mpr present
      rw [found] at active
      cases active
    constructor
    · intro present
      exact ⟨present, by intro same; subst key; exact absent present⟩
    · exact And.left
  | true =>
    simp only [sourceSetProbeDiscardSlots, found, ite_true]
    have inside := sourceSetProbeRun_answer_inside entries tableBits capacity query identity (hash query) (hashWord (hash query)) run
    obtain ⟨value, pointer, active, identical | equal⟩ := sourceSetProbeRun_active entries tableBits query identity (hash query) (hashWord (hash query)) run found
    all_goals
      have same : value = query := by
        first | exact equal | have matched := (invariant.1 answer.1 value pointer (hash query) active).2; rw [identical, object] at matched; exact matched.symm
      rw [same] at active
      have permutation := sourceSetProbeWrite_discard_keys entries answer.1 inside query pointer (hash query) active
      have unique := List.nodup_cons.mp (permutation.nodup invariant.2.2)
      constructor
      · intro present
        exact ⟨permutation.mem_iff.mpr (List.mem_cons_of_mem _ present), by intro same; subst key; exact unique.1 present⟩
      · rintro ⟨present, different⟩
        rcases List.mem_cons.mp (permutation.mem_iff.mp present) with same | remaining
        · exact False.elim (different same)
        · exact remaining

omit [DecidableEq V] in
theorem sourceSetProbeArray_blank (capacity position : Nat) :
    sourceSetProbeArray (List.replicate capacity (.empty : PythonSetProbeEntry V)) position = .empty := by
  induction capacity generalizing position with
  | zero => rfl
  | succ capacity ih => cases position with
    | zero => rfl
    | succ position => exact ih position

omit [DecidableEq V] in
theorem sourceSetProbeKeys_blank (capacity : Nat) :
    sourceSetProbeKeys (List.replicate capacity (.empty : PythonSetProbeEntry V)) = [] := by
  induction capacity with
  | zero => rfl
  | succ capacity ih => exact ih

omit [DecidableEq V] in
theorem sourceSetProbeInvariant_blank (capacity tableBits : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) :
    SourceSetProbeInvariant (List.replicate capacity .empty) tableBits hash hashWord objectValue := by
  refine ⟨?_, ?_, ?_⟩
  · intro position key identity cached active
    rw [sourceSetProbeArray_blank] at active
    cases active
  · intro position key identity cached active
    rw [sourceSetProbeArray_blank] at active
    cases active
  · rw [sourceSetProbeKeys_blank]
    exact List.nodup_nil

theorem sourceSetProbeLookup_exists_agrees (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (signed : tableBits ≤ 63) (capacity : entries.length = 2 ^ tableBits)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata entries))
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (invariant : SourceSetProbeInvariant entries tableBits hash hashWord objectValue)
    (query : V) (identity : Nat) (object : objectValue identity = query) (word : hashWord (hash query) < 2 ^ 64) :
    ∃ answer positions rounds comparisons,
      PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity (hash query)
        (pythonSetProbeInitial tableBits (hashWord (hash query))) answer positions rounds comparisons ∧
      (answer.2 = true ↔ query ∈ sourceSetProbeKeys entries) ∧
      rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < entries.length ∧ position + 9 < 2 ^ 64 := by
  obtain ⟨answer, positions, rounds, comparisons, run, bounds⟩ := sourceSetProbeArray_lookup_exists entries tableBits signed capacity
    metadata.2.1 query identity (hash query) (hashWord (hash query)) word
  exact ⟨answer, positions, rounds, comparisons, run,
    sourceSetProbeRun_agrees entries tableBits hash hashWord objectValue invariant.1 invariant.2.1 query identity object run, bounds⟩

end LNF.Reducible
