module

public import LNF.Reducible.SourceCallerTwoFreshTreeRecovery

public section

/-! Ordered two fresh writes, then first-key/second-key deletes. Intermediate
    object frames are algebra inputs; whole callers derive them from source. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem dictionaryTwoFreshKeys_recover {h0 h1 h2 h3 h4 h5 h6 h7 : Heap} {address : Nat}
    {one two : Int} {firstValue secondValue : Value} {data : Int → Option Value} {order : List Int}
    (typed : h0 address = some (.dictionary data order)) (different : one ≠ two)
    (absentOne : data one = none) (absentTwo : data two = none)
    (orderOne : one ∉ order) (orderTwo : two ∉ order)
    (writeOne : dictionaryWrite h0 (.reference address) one firstValue = some h1)
    (betweenOne : h2 address = h1 address)
    (writeTwo : dictionaryWrite h2 (.reference address) two secondValue = some h3)
    (betweenTwo : h4 address = h3 address)
    (deleteOne : dictionaryDelete h4 (.reference address) one = some h5)
    (betweenDelete : h6 address = h5 address)
    (deleteTwo : dictionaryDelete h6 (.reference address) two = some h7) : h7 address = h0 address := by
  have first := dictionaryWrite_dictionary h0 h1 address data order one firstValue typed writeOne
  simp only [absentOne,ite_true] at first
  have absentCurrent : (fun key => if key = one then some firstValue else data key) two = none := by
    simp [Ne.symm different,absentTwo]
  have second := dictionaryWrite_dictionary h2 h3 address (fun key => if key = one then some firstValue else data key)
    (order ++ [one]) two secondValue (betweenOne.trans first) writeTwo
  simp only [absentCurrent,ite_true] at second
  have deletedOne : h5 address = some (.dictionary
      (fun key => if key = one then none else if key = two then some secondValue else if key = one then some firstValue else data key)
      (((order ++ [one]) ++ [two]).erase one)) := by
    rw [dictionaryDelete_result (betweenTwo.trans second) deleteOne]
    exact replaceObject_at _ _ _
  have deletedTwo : h7 address = some (.dictionary
      (fun key => if key = two then none else if key = one then none else if key = two then some secondValue else if key = one then some firstValue else data key)
      ((((order ++ [one]) ++ [two]).erase one).erase two)) := by
    rw [dictionaryDelete_result (betweenDelete.trans deletedOne) deleteTwo]
    exact replaceObject_at _ _ _
  have content : (fun key => if key = two then none else if key = one then none else if key = two then some secondValue else if key = one then some firstValue else data key) = data := by
    funext key
    by_cases atTwo : key = two
    · subst key; simp [absentTwo]
    · by_cases atOne : key = one
      · subst key; simp [atTwo,absentOne]
      · simp [atTwo,atOne]
  have result : h7 address = some (.dictionary data order) := by
    simpa only [content,nodeClock_firstOrder_erase orderOne,list_append_erase_fresh orderTwo] using deletedTwo
  exact result.trans typed.symm

end LNF.Reducible.DfsD3
