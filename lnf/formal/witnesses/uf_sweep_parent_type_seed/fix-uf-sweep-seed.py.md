from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfSweepParentTypeSeed.lean');s=p.read_text()
pos=s.index('inductive SourceUfSweepParentTypeSeedRun')
s=s[:pos]+'''private theorem rows_owners {before after : OwnedHeap} {target : Nat} {value : Value}
    {keys : List Int} (run : UfConstantRowsRun target value keys before after) :
    after.owners = before.owners := by
  induction run with
  | done => rfl
  | step write tail ih => exact ih

private theorem constant_owned {before after : OwnedHeap} {source target token : Nat}
    {value : Value} (run : SourceUfConstantDictionaryRun source target token value before after) :
    after.owners target = some (.privateStorage token) := by
  cases run with
  | build read allocate rows =>
    rw [rows_owners rows]
    exact (allocateOwned_new_role allocate).1

'''+s[pos:]
start=s.index('    have parentOwned : _ :=');end=s.index('    have parentFrame',start)
s=s[:start]+'''    have actualParentOwned := constant_owned parent
'''+s[end:]
start=s.index('    have typeOwned : _ :=');end=s.index('    have currentParentOwned',start)
s=s[:start]+'''    have typeOwned := constant_owned type
'''+s[end:]
start=s.index('    · convert finalParent using 2')
s=s[:start]+'''    · have equal : (fun key => if key = 0 then some (.integer 0) else
          if key ∈ keys then some (.integer 0) else none) =
          (fun key => if key = 0 ∨ key ∈ keys then some (.integer 0) else none) := by
        funext key
        by_cases zero : key = 0 <;> by_cases member : key ∈ keys <;> simp [zero,member]
      simpa only [equal] using finalParent
    · have equal : (fun key => if key = 0 then some (.integer 0) else
          if key ∈ keys then some (.integer 0) else none) =
          (fun key => if key = 0 ∨ key ∈ keys then some (.integer 0) else none) := by
        funext key
        by_cases zero : key = 0 <;> by_cases member : key ∈ keys <;> simp [zero,member]
      simpa only [equal] using second

end LNF.Reducible.DfsD3
'''
p.write_text(s)
