module

public import LNF.Reducible.SourceUfInsertionValues

public section

/-! Literal old row items()/saved subscript/slice restore. Repeated target
    aliases are allowed; consistency is derived from original BEFORE arrays.
    Capture-derived key coverage and saved-copy separation are caller bindings. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure UfSavedRow where
  key : Int
  row : Nat
  source : Nat
  values : List Value

@[expose] def UfOriginalRowsReads (heap : Heap) (rows : List UfSavedRow) : Prop :=
  ∀ row, row ∈ rows → heap row.row = some (.array row.values)

@[expose] def UfSavedRowsContents (heap : Heap) (rows : List UfSavedRow) : Prop :=
  ∀ row, row ∈ rows → heap row.source = some (.array row.values)

@[expose] def UfSavedRowsConsistent (rows : List UfSavedRow) : Prop :=
  ∀ a, a ∈ rows → ∀ b, b ∈ rows → a.row = b.row → a.values = b.values

@[expose] def UfSavedRowsSeparate (rows : List UfSavedRow) : Prop :=
  ∀ a, a ∈ rows → ∀ b, b ∈ rows → a.row ≠ b.source

theorem ufOriginalRows_consistent {heap : Heap} {rows : List UfSavedRow}
    (reads : UfOriginalRowsReads heap rows) : UfSavedRowsConsistent rows := by
  intro a ma b mb same
  have first := reads a ma
  have second := reads b mb
  rw [same] at first
  exact Object.array.inj (Option.some.inj (first.symm.trans second))

theorem ufArraySlice_result {before after : Heap} {target source : Nat} {values : List Value}
    (typed : before source = some (.array values))
    (run : arraySliceAssign before (.reference target) (.reference source) = some after) :
    after target = some (.array values) := by
  cases targetTyped : before target <;> simp [arraySliceAssign,targetTyped,typed] at run
  rename_i object
  cases object <;> simp at run
  cases run
  exact replaceObject_at _ _ _

theorem ufArraySlice_other {before after : Heap} {target source address : Nat}
    (different : address ≠ target)
    (run : arraySliceAssign before (.reference target) (.reference source) = some after) :
    after address = before address := by
  cases targetTyped : before target <;> simp [arraySliceAssign,targetTyped] at run
  rename_i object
  cases object <;> try simp at run
  cases sourceTyped : before source <;> simp [sourceTyped] at run
  rename_i sourceObject
  cases sourceObject <;> simp at run
  cases run
  exact replaceObject_other _ _ _ _ different

inductive SourceUfSavedRowRestoreRun (oldRows savedRows : Nat) (row : UfSavedRow)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {heap : Heap}
      (targetRead : readSubscript before.heap (.reference oldRows) (.integer row.key) = some (.reference row.row))
      (sourceRead : readSubscript before.heap (.reference savedRows) (.integer row.key) = some (.reference row.source))
      (slice : arraySliceAssign before.heap (.reference row.row) (.reference row.source) = some heap) :
      SourceUfSavedRowRestoreRun oldRows savedRows row before ⟨heap,before.owners⟩

theorem sourceUfSavedRowRestore_values {before after : OwnedHeap} {oldRows savedRows : Nat} {row : UfSavedRow}
    (contents : before.heap row.source = some (.array row.values))
    (run : SourceUfSavedRowRestoreRun oldRows savedRows row before after) :
    after.heap row.row = some (.array row.values) := by
  cases run with
  | restore targetRead sourceRead slice => exact ufArraySlice_result contents slice

theorem sourceUfSavedRowRestore_other {before after : OwnedHeap} {oldRows savedRows address : Nat} {row : UfSavedRow}
    (different : address ≠ row.row)
    (run : SourceUfSavedRowRestoreRun oldRows savedRows row before after) :
    after.heap address = before.heap address := by
  cases run with
  | restore targetRead sourceRead slice => exact ufArraySlice_other different slice

inductive SourceUfSavedRowsRestoreLoop (oldRows savedRows : Nat) : List UfSavedRow → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceUfSavedRowsRestoreLoop oldRows savedRows [] state state
  | next {row : UfSavedRow} {rows : List UfSavedRow} {before middle after : OwnedHeap}
      (head : SourceUfSavedRowRestoreRun oldRows savedRows row before middle)
      (tail : SourceUfSavedRowsRestoreLoop oldRows savedRows rows middle after) :
      SourceUfSavedRowsRestoreLoop oldRows savedRows (row::rows) before after

theorem sourceUfSavedRowsRestoreLoop_other {before after : OwnedHeap} {oldRows savedRows address : Nat} {rows : List UfSavedRow}
    (different : ∀ row, row ∈ rows → address ≠ row.row)
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) :
    after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | next head tail ih =>
    exact (ih (fun row member => different row (List.mem_cons_of_mem _ member))).trans
      (sourceUfSavedRowRestore_other (different _ (by simp)) head)

theorem sourceUfSavedRowsRestore_values {before after : OwnedHeap} {oldRows savedRows : Nat} {rows : List UfSavedRow}
    (consistent : UfSavedRowsConsistent rows)
    (separate : UfSavedRowsSeparate rows)
    (contents : UfSavedRowsContents before.heap rows)
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) :
    UfOriginalRowsReads after.heap rows := by
  classical
  induction run with
  | done => intro row member; cases member
  | @next first rest before middle after head tail ih =>
    have remaining : UfSavedRowsContents middle.heap rest := by
      intro row member
      have old := contents row (List.mem_cons_of_mem _ member)
      exact (sourceUfSavedRowRestore_other
        (separate first (by simp) row (List.mem_cons_of_mem _ member)).symm head).trans old
    have restConsistent : UfSavedRowsConsistent rest := by
      intro a ma b mb same
      exact consistent a (List.mem_cons_of_mem _ ma) b (List.mem_cons_of_mem _ mb) same
    have restSeparate : UfSavedRowsSeparate rest := by
      intro a ma b mb
      exact separate a (List.mem_cons_of_mem _ ma) b (List.mem_cons_of_mem _ mb)
    have result := ih restConsistent restSeparate remaining
    intro row member
    rcases List.mem_cons.mp member with same | member
    · subst row
      by_cases duplicate : ∃ other, other ∈ rest ∧ other.row = first.row
      · obtain ⟨other,member,same⟩ := duplicate
        have values := consistent other (List.mem_cons_of_mem _ member) first (by simp) same
        simpa [same,values] using result other member
      · have different : ∀ other, other ∈ rest → first.row ≠ other.row := by
          intro other member same
          exact duplicate ⟨other,member,same.symm⟩
        have frame := sourceUfSavedRowsRestoreLoop_other different tail
        exact frame.trans (sourceUfSavedRowRestore_values (contents first (by simp)) head)
    · exact result row member

theorem sourceUfSavedRowsRestore_originalValues {origin : Heap} {before after : OwnedHeap}
    {oldRows savedRows : Nat} {rows : List UfSavedRow}
    (original : UfOriginalRowsReads origin rows)
    (separate : UfSavedRowsSeparate rows)
    (contents : UfSavedRowsContents before.heap rows)
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) :
    ∀ row, row ∈ rows → after.heap row.row = origin row.row := by
  have result := sourceUfSavedRowsRestore_values (ufOriginalRows_consistent original) separate contents run
  intro row member
  exact (result row member).trans (original row member).symm

theorem sourceUfSavedRowsRestoreLoop_dictionaryFrame {before after : OwnedHeap} {oldRows savedRows address : Nat}
    {rows : List UfSavedRow} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) :
    after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | next head tail ih =>
    cases head with
    | restore targetRead sourceRead slice =>
      have first := arrayMutation_dictionary _ _ (arraySliceAssign_mutation slice) _ _ _ typed
      exact (ih (first.trans typed)).trans first

theorem sourceUfSavedRowsRestoreLoop_refs {before after : OwnedHeap} {oldRows savedRows : Nat}
    {rows : List UfSavedRow} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap oldRows = some (.dictionary entries order))
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) :
    ∀ row, row ∈ rows → entries row.key = some (.reference row.row) := by
  induction run with
  | done => intro row member; cases member
  | next head tail ih =>
    cases head with
    | restore targetRead sourceRead slice =>
      have first := arrayMutation_dictionary _ _ (arraySliceAssign_mutation slice) _ _ _ typed
      have rest := ih (first.trans typed)
      intro row member
      rcases List.mem_cons.mp member with same | member
      · subst row; simpa only [readSubscript,typed] using targetRead
      · exact rest row member

inductive SourceUfSavedRowsRestoreRun (oldRows savedRows : Nat) (rows : List UfSavedRow)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {entries : Int → Option Value} {order : List Int} {after : OwnedHeap}
      (iteration : before.heap oldRows = some (.dictionary entries order))
      (keys : rows.map UfSavedRow.key = order)
      (loop : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) :
      SourceUfSavedRowsRestoreRun oldRows savedRows rows before after

theorem sourceUfSavedRowsRestore_allEntries {origin : Heap} {before after : OwnedHeap}
    {oldRows savedRows : Nat} {rows : List UfSavedRow}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap oldRows = some (.dictionary entries order))
    (complete : ∀ key, entries key ≠ none → key ∈ order)
    (original : UfOriginalRowsReads origin rows)
    (separate : UfSavedRowsSeparate rows)
    (contents : UfSavedRowsContents before.heap rows)
    (run : SourceUfSavedRowsRestoreRun oldRows savedRows rows before after) :
    ∀ key address, entries key = some (.reference address) → after.heap address = origin address := by
  cases run with
  | restore iteration keys loop =>
    have same := Object.dictionary.inj (Option.some.inj (iteration.symm.trans typed))
    have keyOrder : rows.map UfSavedRow.key = order := keys.trans same.2
    have refs := sourceUfSavedRowsRestoreLoop_refs typed loop
    have result := sourceUfSavedRowsRestore_originalValues original separate contents loop
    intro key address entry
    have member : key ∈ order := complete key (by rw [entry]; intro h; cases h)
    rw [← keyOrder] at member
    obtain ⟨row,inList,equal⟩ := List.mem_map.mp member
    have lookup := refs row inList
    have rowEqual : row.row = address := by
      have equality : some (Value.reference row.row) = some (Value.reference address) :=
        lookup.symm.trans (by simpa [equal] using entry)
      exact Value.reference.inj (Option.some.inj equality)
    simpa only [rowEqual] using result row inList

end LNF.Reducible.DfsD3
