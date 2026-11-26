module
public import OrdinaryBFSInsertionLabels
public import OrdinaryBFSQuietOrder

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The real second sweep groups its output by the
numbered owners before the head, the head, and the remaining owners. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionSecondOrder
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerTree OrdinaryBFSInitialParent
open OrdinaryBFSInsertionWindow OrdinaryBFSAfterHeadRows OrdinaryBFSSecondComplete OrdinaryBFSSecondFrontier
open OrdinaryBFSAfterTailCut OrdinaryBFSQuietOrder OrdinaryBFSInsertionLabels OrdinaryBFSSecondWindow
open OrdinaryBFSPostTailRows
variable {α : Type} [DecidableEq α]

theorem ordered_segment (r : α) (owners : List α) (t : VirtualTree.State α) (row : α → List α)
    (first n : Nat)
    (rank : ∀ i, first ≤ i → i < first+n → ∀ v ∈ row (Relabel.position owners r i), ∀ p,
      VirtualTree.parent r t v = some p → owners.idxOf p = i) :
    (segment r row owners first n).Pairwise (ParentOrder r t owners) := by
  apply segment_pairwise
  · intro i low high
    apply List.pairwise_iff_getElem.mpr
    intro j k hj hk _ p q jp kq
    rw [rank i low high _ (List.getElem_mem hj) p jp,rank i low high _ (List.getElem_mem hk) q kq]
    exact Nat.le_refl _
  · intro i j low before high a am b bm p q ap bq
    rw [rank i low (by omega) a am p ap,rank j (by omega) high b bm q bq]
    exact Nat.le_of_lt before

theorem second_parent_order (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t)
    (unique : (secondLayer r old x y w done f).Nodup) :
    (secondLayer r old x y w done f).Pairwise (ParentOrder r t.tree done) := by
  let iHead := done.idxOf y
  let front := segment r (afterRows old x y) done w.last (iHead-w.last)
  let middle := headChildren old x y f
  let back := segment r (keptRows old x y f) done (iHead+1) (done.length-(iHead+1))
  let owner := Relabel.position done r
  obtain ⟨low,high,_⟩ := head_bounds E r old valid x y target w done f t seed
  have frontEnd : w.last+(iHead-w.last) = iHead := by change w.last ≤ iHead at low; omega
  have backEnd : iHead+1+(done.length-(iHead+1)) = done.length := by change iHead < done.length at high; omega
  have shape : secondLayer r old x y w done f = (front ++ middle) ++ back := by
    simp only [secondLayer,seen_as_segment,front,middle,back,iHead]
  have disjoint : ((front ++ middle) ++ back).Nodup := shape ▸ unique
  have oldRank (i : Nat) (lo : w.last ≤ i) (hi : i < done.length) (v : α)
      (rowMem : v ∈ afterRows old x y (owner i)) (outside : v ∉ middle) (p : α)
      (parent : VirtualTree.parent r t.tree v = some p) : done.idxOf p = i := by
    have metric := at_rank E r old valid x y target w done f t seed i lo hi
    have notTail := owner_not_tail E r old valid x y (owner i) target seed.begins metric
    obtain ⟨child,away⟩ := (later_mem E r old valid x y (owner i) v notTail).mp rowMem
    have before := (child_depth E r old valid (owner i) v child).2.1
    have fields := congrArg (fun a : AuxFields.State α => a.parent v) seed.cut.fields
    have same : VirtualTree.parent r f.tree v = some (owner i) := by
      simpa [VirtualTree.fields,AuxFields.put,oldFields,away,before] using fields
    have after : VirtualTree.parent r t.tree v = some (owner i) := (seed.effects.parent v outside).trans same
    rw [Option.some.inj (parent.symm.trans after)]
    exact ActualDistances.position_index done r seed.cut.ready.written.unique i hi
  have frontRank (i : Nat) (lo : w.last ≤ i) (hi : i < w.last+(iHead-w.last))
      (v : α) (member : v ∈ afterRows old x y (owner i)) (p : α)
      (parent : VirtualTree.parent r t.tree v = some p) : done.idxOf p = i := by
    have inFront := (in_segment r (afterRows old x y) done w.last (iHead-w.last) v).mpr ⟨i,lo,hi,member⟩
    have outside : v ∉ middle := fun hit => (List.nodup_append.mp (List.nodup_append.mp disjoint).1).2.2
      v inFront v hit rfl
    exact oldRank i lo (by omega) v member outside p parent
  have backRank (i : Nat) (lo : iHead+1 ≤ i) (hi : i < iHead+1+(done.length-(iHead+1)))
      (v : α) (member : v ∈ keptRows old x y f (owner i)) (p : α)
      (parent : VirtualTree.parent r t.tree v = some p) : done.idxOf p = i := by
    have inBack := (in_segment r (keptRows old x y f) done (iHead+1) (done.length-(iHead+1)) v).mpr ⟨i,lo,hi,member⟩
    have outside : v ∉ middle := fun hit => (List.nodup_append.mp disjoint).2.2
      v (List.mem_append_right front hit) v inBack rfl
    exact oldRank i (by omega) (by omega) v (List.mem_filter.mp member).1 outside p parent
  have middleRank (v : α) (member : v ∈ middle) (p : α)
      (parent : VirtualTree.parent r t.tree v = some p) : done.idxOf p = iHead := by
    rw [Option.some.inj (parent.symm.trans (seed.effects.written v member).1)]
  rw [shape]
  refine List.pairwise_append.mpr
    ⟨List.pairwise_append.mpr ⟨ordered_segment r done t.tree _ _ _ frontRank,?_,?_⟩,
      ordered_segment r done t.tree _ _ _ backRank,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _ p q ip jq
    rw [middleRank _ (List.getElem_mem hi) p ip,middleRank _ (List.getElem_mem hj) q jq]
    exact Nat.le_refl _
  · intro a am b bm p q ap bq
    obtain ⟨i,lo,hi,mem⟩ := (in_segment r (afterRows old x y) done w.last (iHead-w.last) a).mp am
    rw [frontRank i lo hi a mem p ap,middleRank b bm q bq]
    omega
  · intro a am b bm p q ap bq
    obtain ⟨j,lo,hi,mem⟩ := (in_segment r (keptRows old x y f) done (iHead+1) (done.length-(iHead+1)) b).mp bm
    rw [backRank j lo hi b mem q bq]
    rcases List.mem_append.mp am with early | atHead
    · obtain ⟨i,lo',hi',member⟩ := (in_segment r (afterRows old x y) done w.last (iHead-w.last) a).mp early
      rw [frontRank i lo' hi' a member p ap]
      omega
    · rw [middleRank a atHead p ap]
      omega

end DynamicLexBFS.OrdinaryBFSInsertionSecondOrder
