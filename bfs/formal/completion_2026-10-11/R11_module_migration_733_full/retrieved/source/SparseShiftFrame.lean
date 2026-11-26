module
public import SparseIndexedShift

@[expose] public section


set_option autoImplicit false

/-! The raw source/destination writes lift to the checked address shift.
Head and ghost-tail changes are fixed-size local computations. -/
namespace DynamicLexBFS.SparseShiftFrame
open SparseLiftFrames

theorem equation (first tail old fresh before after : Nat) (next previous : Nat → Nat)
    (ho : old≠0) (hf : fresh≠0) (hn : next old=after) (hp : previous old=before) :
    frame (if before=0 then fresh else first) (if after=0 then fresh else tail)
      (SparseIntervalPool.set (SparseIntervalPool.set
        (if before=0 then next else SparseIntervalPool.set next before fresh) old 0) fresh after)
      (SparseIntervalPool.set (SparseIntervalPool.set
        (if after=0 then previous else SparseIntervalPool.set previous after fresh) old 0) fresh before)=
      SparseIndexedShift.shifted (frame first tail next previous) old fresh := by
  let result := frame (if before=0 then fresh else first) (if after=0 then fresh else tail)
    (SparseIntervalPool.set (SparseIntervalPool.set
      (if before=0 then next else SparseIntervalPool.set next before fresh) old 0) fresh after)
    (SparseIntervalPool.set (SparseIntervalPool.set
      (if after=0 then previous else SparseIntervalPool.set previous after fresh) old 0) fresh before)
  have hzo : 0≠old := Ne.symm ho
  have hzf : 0≠fresh := Ne.symm hf
  have hnext : result.next=(SparseIndexedShift.shifted (frame first tail next previous) old fresh).next := by
    funext query
    by_cases hq : query=0 <;> by_cases hb : before=0 <;>
      simp_all [result,frame,SparseIntervalPool.set,SparseIndexedShift.shifted,IndexedLinks.write,eq_comm]
  have hprevious : result.prev=(SparseIndexedShift.shifted (frame first tail next previous) old fresh).prev := by
    funext query
    by_cases hq : query=0 <;> by_cases ha : after=0 <;>
      simp_all [result,frame,SparseIntervalPool.set,SparseIndexedShift.shifted,IndexedLinks.write,eq_comm]
  exact heap_ext _ _ hnext hprevious

end DynamicLexBFS.SparseShiftFrame
