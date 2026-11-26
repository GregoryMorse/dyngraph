module
public import SparseIntervalModel
public import SparseLinkViews
public import SparseIndexedFrames

@[expose] public section


set_option autoImplicit false

/-! An explicit sentinel frame connects raw stored fields to circular
links. Its reverse sentinel field is proof data, never a runtime scan. -/
namespace DynamicLexBFS.SparseLiftFrames

def frame (first tail : Nat) (next previous : Nat → Nat) : IndexedLinks.Heap Nat :=
  ⟨fun key => if key=0 then first else next key,
   fun key => if key=0 then tail else previous key⟩

theorem lift_frame (state : SparseIntervalPool.State) (tail : Nat) :
    SparseIntervalModel.lift state tail=
      frame state.first tail (SparseLinkViews.next state) (SparseLinkViews.previous state) := rfl

theorem heap_ext (left right : IndexedLinks.Heap Nat)
    (hn : left.next=right.next) (hp : left.prev=right.prev) : left=right := by
  cases left with
  | mk next previous =>
    cases right with
    | mk otherNext otherPrevious =>
      change next=otherNext at hn
      change previous=otherPrevious at hp
      rw [hn,hp]

theorem unlink_frame (first tail key before after : Nat) (next previous : Nat → Nat)
    (hk : key≠0) (hn : next key=after) (hp : previous key=before) :
    frame (if before=0 then after else first) (if after=0 then before else tail)
      (SparseIntervalPool.set
        (if before=0 then next else SparseIntervalPool.set next before after) key 0)
      (SparseIntervalPool.set
        (if after=0 then previous else SparseIntervalPool.set previous after before) key 0)=
      SparseIndexedFrames.clear (IndexedLinks.unlinkState (frame first tail next previous) key) key := by
  have hzk : 0≠key := Ne.symm hk
  have hnext :
      (frame (if before=0 then after else first) (if after=0 then before else tail)
        (SparseIntervalPool.set
          (if before=0 then next else SparseIntervalPool.set next before after) key 0)
        (SparseIntervalPool.set
          (if after=0 then previous else SparseIntervalPool.set previous after before) key 0)).next=
      (SparseIndexedFrames.clear (IndexedLinks.unlinkState (frame first tail next previous) key) key).next := by
    funext query
    by_cases hq : query=0 <;> by_cases hb : before=0 <;>
      simp_all [frame,SparseIntervalPool.set,SparseIndexedFrames.clear,eq_comm,
        IndexedLinks.unlinkState,IndexedLinks.write]
  have hprevious :
      (frame (if before=0 then after else first) (if after=0 then before else tail)
        (SparseIntervalPool.set
          (if before=0 then next else SparseIntervalPool.set next before after) key 0)
        (SparseIntervalPool.set
          (if after=0 then previous else SparseIntervalPool.set previous after before) key 0)).prev=
      (SparseIndexedFrames.clear (IndexedLinks.unlinkState (frame first tail next previous) key) key).prev := by
    funext query
    by_cases hq : query=0 <;> by_cases ha : after=0 <;>
      simp_all [frame,SparseIntervalPool.set,SparseIndexedFrames.clear,eq_comm,
        IndexedLinks.unlinkState,IndexedLinks.write]
  exact heap_ext _ _ hnext hprevious

end DynamicLexBFS.SparseLiftFrames
