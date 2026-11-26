module

public import LNF.Reducible.SourceInsertionExistingRollback

public section

/-! Exact source fresh-key/list inverses. Intervening object frames below are
    algebraic composition parameters; enclosing caller theorems must DERIVE
    them from their actual source runs. No alias or whole-heap recovery is
    inferred from these object-local results. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem list_append_erase_fresh {A : Type} [BEq A] [LawfulBEq A] {value : A} {values : List A}
    (absent : value ∉ values) : (values ++ [value]).erase value = values := by
  induction values with
  | nil => simp
  | cons first rest ih =>
    have different : first ≠ value := by
      intro same
      exact absent (by simp [same])
    have tail : value ∉ rest := fun member => absent (List.mem_cons_of_mem _ member)
    simp [different, ih tail]

theorem dictionaryDelete_addressFrame {heap after : Heap} {target address : Nat} {key : Int}
    (run : dictionaryDelete heap (.reference target) key = some after) (different : address ≠ target) :
    after address = heap address := by
  obtain ⟨entries,order,typed⟩ := dictionaryDelete_beforeType run
  rw [dictionaryDelete_result typed run]
  exact replaceObject_other _ _ _ _ different

theorem dictionaryWrite_delete_fresh_object {before written prepared after : Heap} {address : Nat} {key : Int} {value : Value}
    {entries : Int → Option Value} {order : List Int}
    (typed : before address = some (.dictionary entries order)) (absent : entries key = none) (orderAbsent : key ∉ order)
    (write : dictionaryWrite before (.reference address) key value = some written)
    (intervening : prepared address = written address)
    (erase : dictionaryDelete prepared (.reference address) key = some after) : after address = before address := by
  have writtenTyped := dictionaryWrite_dictionary before written address entries order key value typed write
  simp only [absent,ite_eq_left] at writtenTyped
  have preparedTyped := intervening.trans writtenTyped
  have content : (fun current => if current = key then none else if current = key then some value else entries current) = entries := by
    funext current
    by_cases same : current = key
    · subst current
      simp [absent]
    · simp [same]
  rw [dictionaryDelete_result preparedTyped erase]
  simpa only [replaceObject_at,content,list_append_erase_fresh orderAbsent] using typed.symm

theorem dictionaryWrite_delete_fresh_pair {before first written prepared firstDeleted after : Heap} {one two : Nat} {key : Int} {valueOne valueTwo : Value}
    {entriesOne entriesTwo : Int → Option Value} {orderOne orderTwo : List Int}
    (different : one ≠ two)
    (typedOne : before one = some (.dictionary entriesOne orderOne)) (typedTwo : before two = some (.dictionary entriesTwo orderTwo))
    (absentOne : entriesOne key = none) (absentTwo : entriesTwo key = none)
    (orderAbsentOne : key ∉ orderOne) (orderAbsentTwo : key ∉ orderTwo)
    (writeOne : dictionaryWrite before (.reference one) key valueOne = some first)
    (writeTwo : dictionaryWrite first (.reference two) key valueTwo = some written)
    (frameOne : prepared one = written one) (frameTwo : prepared two = written two)
    (deleteOne : dictionaryDelete prepared (.reference one) key = some firstDeleted)
    (deleteTwo : dictionaryDelete firstDeleted (.reference two) key = some after) :
    after one = before one ∧ after two = before two := by
  have firstFrame := dictionaryWrite_addressFrame writeOne (Ne.symm different)
  have secondFrame := dictionaryWrite_addressFrame writeTwo different
  have firstRecovered := dictionaryWrite_delete_fresh_object typedOne absentOne orderAbsentOne writeOne
    (frameOne.trans secondFrame) deleteOne
  have removeFrame := dictionaryDelete_addressFrame deleteOne (Ne.symm different)
  have secondRecovered := dictionaryWrite_delete_fresh_object (firstFrame.trans typedTwo) absentTwo orderAbsentTwo writeTwo
    (removeFrame.trans frameTwo) deleteTwo
  exact ⟨(dictionaryDelete_addressFrame deleteTwo different).trans firstRecovered,secondRecovered.trans firstFrame⟩

theorem arrayAppend_remove_fresh_object {before written prepared after : Heap} {address : Nat} {value : Value} {values : List Value}
    (typed : before address = some (.array values)) (absent : value ∉ values)
    (append : arrayAppend before (.reference address) value = some written)
    (intervening : prepared address = written address)
    (erase : arrayRemove prepared (.reference address) value = some after) : after address = before address := by
  have writtenTyped : written address = some (.array (values ++ [value])) := by
    simp only [arrayAppend,typed,Option.some.injEq] at append
    subst written
    exact replaceObject_at _ _ _
  have preparedTyped := intervening.trans writtenTyped
  have present : value ∈ values ++ [value] := by simp
  simp only [arrayRemove,preparedTyped,ite_eq_left present,Option.some.injEq] at erase
  rw [← erase]
  simpa only [replaceObject_at,list_append_erase_fresh absent] using typed.symm

end LNF.Reducible.DfsD3
