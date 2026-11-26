module
public import SparseLiftFrames

@[expose] public section


set_option autoImplicit false

/-! Head insertion uses the represented head's zero previous link.
The sentinel reverse link is again ghost data derived without a scan. -/
namespace DynamicLexBFS.SparseInsertFrame
open SparseLiftFrames

theorem equation (first tail fresh : Nat) (next previous : Nat → Nat) (hf : fresh≠0)
    (hp : (frame first tail next previous).prev first=0) :
    frame fresh (if first=0 then fresh else tail) (SparseIntervalPool.set next fresh first)
      (SparseIntervalPool.set
        (if first=0 then previous else SparseIntervalPool.set previous first fresh) fresh 0)=
      IndexedLinks.insertBeforeState (frame first tail next previous) first fresh := by
  let result := frame fresh (if first=0 then fresh else tail) (SparseIntervalPool.set next fresh first)
    (SparseIntervalPool.set
      (if first=0 then previous else SparseIntervalPool.set previous first fresh) fresh 0)
  have hzf : 0≠fresh := Ne.symm hf
  have hn : result.next=(IndexedLinks.insertBeforeState (frame first tail next previous) first fresh).next := by
    funext query
    by_cases hq : query=0 <;> by_cases hh : first=0 <;>
      simp_all [result,frame,SparseIntervalPool.set,IndexedLinks.insertBeforeState,IndexedLinks.write,eq_comm]
  have hr : result.prev=(IndexedLinks.insertBeforeState (frame first tail next previous) first fresh).prev := by
    funext query
    by_cases hq : query=0 <;> by_cases hh : first=0 <;>
      simp_all [result,frame,SparseIntervalPool.set,IndexedLinks.insertBeforeState,IndexedLinks.write,eq_comm]
  exact heap_ext _ _ hn hr

end DynamicLexBFS.SparseInsertFrame
