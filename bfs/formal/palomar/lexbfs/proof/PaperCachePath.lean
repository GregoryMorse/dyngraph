module
public import PaperCacheAscent

@[expose] public section

/-! S02.correct/S03.maintenance / LEX:extra:cache. Common-prefix replay
and the actual update frame derive placement of the saved old handle in
the new rightmost path. No new path or subtree-height contract is assumed. -/
namespace DynamicLexBFS.PaperCachePath
open History CertificateHeap PaperHeapFrame PaperCacheWalk PaperCacheEvents PaperCacheAscent
variable {α : Type}

inductive OnRight : Shape α → Shape α → Prop where
  | here (shape : Shape α) : OnRight shape shape
  | right (i : Nat) (k : Kind α) (t : Nat) (left right part : Shape α)
      (path : OnRight right part) : OnRight (.branch i k t left right) part

theorem path_last (whole part : Shape α) (hp : OnRight whole part) : last whole = last part := by
  induction hp with
  | here _ => rfl
  | right _ _ _ _ _ _ _ ih => exact ih

theorem path_height (cells : Nat → List α) (whole part : Shape α) (hp : OnRight whole part) :
    height (interpret cells part) ≤ height (interpret cells whole) := by
  induction hp with
  | here _ => exact Nat.le_refl _
  | right _ _ _ _ _ _ _ ih => simp only [interpret,height]; omega

theorem path_rep (heap : Heap α) (whole part : Shape α) (parent born : Nat)
    (hr : Rep heap parent born whole) (hp : OnRight whole part) :
    ∃ p b, Rep heap p b part := by
  induction hp generalizing parent born with
  | here _ => exact ⟨parent,born,hr⟩
  | right i _ t _ _ _ _ ih => exact ih i t hr.2.2

theorem root_preserved (T : Nat) (old new : CertificateRecord.State α) (i : Nat) (k : Kind α)
    (t : Nat) (left right newShape : Shape α)
    (ho : CertificateRecord.Valid old (.branch i k t left right))
    (hn : CertificateRecord.Valid new newShape) (hf : CertificateFootprint.Exact new newShape)
    (hb : Before T old.heap new.heap) (ht : t < T) : root newShape = i := by
  have hread := (hb i 0 0 k t (root left) (root right) ho.stored.1 ht).trans ho.stored.1
  have hi : i ∈ handles newShape := (hf i).mp (by simp only [hread,Option.isSome_some])
  exact (CertificateIdentity.parent_zero new.heap 0 0 newShape hn.stored hn.ordered hn.positive i _ hi hread rfl).1.symm

theorem tip_last (shape : Shape α) (tip : Nat) (ht : PaperStoredRegistration.Tip shape tip) : last shape = tip := by
  cases ht with
  | cell tail positive =>
    clear positive
    induction tail with
    | cell _ _ => rfl
    | right _ _ _ _ _ _ ih => exact ih
  | done _ _ _ => rfl

theorem cut_cell_low (T born : Nat) (h : Tree α) (C : List α)
    (hc : Fringe.Chronological born h) (he : Equiv (cut (T-1) h) (.cell C)) : Low T h := by
  cases h with
  | cell _ => trivial
  | done _ _ => trivial
  | branch k t cached left right =>
    by_cases ht : T-1 < t
    · exact ⟨by omega,
        low_mono T t left (by omega) (chronological_low left t hc.2.1),
        low_mono T t right (by omega) (chronological_low right t hc.2.2)⟩
    · have hh : Equiv (.branch k t cached (cut (T-1) left) (cut (T-1) right)) (.cell C) := by
        simpa only [cut,ite_eq_right ht] using he
      cases hh

theorem align (T : Nat) (hT : 0 < T) (oldHeap newHeap : Heap α) (oldCells newCells : Nat → List α)
    (oldShape newShape : Shape α) (parent born : Nat)
    (ho : Rep oldHeap parent born oldShape) (hn : Rep newHeap parent born newShape)
    (hc : Fringe.Chronological born (interpret newCells newShape))
    (hb : Before T oldHeap newHeap) (hr : root newShape = root oldShape)
    (he : Equiv (cut (T-1) (interpret oldCells oldShape)) (cut (T-1) (interpret newCells newShape)))
    (hend : ∃ C, PaperRegistrationHistory.endCell (interpret oldCells oldShape) = some C) :
    ∃ part, OnRight newShape part ∧ root part = anchor T oldShape ∧
      Low T (interpret newCells part) ∧ later T (interpret newCells newShape) = later T (interpret newCells part) := by
  induction oldShape generalizing newShape parent born with
  | cell i slot =>
    exact ⟨newShape,.here _,hr,cut_cell_low T born _ (oldCells slot) hc he.symm,rfl⟩
  | done i v t => obtain ⟨_,hh⟩ := hend; cases hh
  | branch i k t left right _ ihr =>
    by_cases ht : t < T
    · have hread := (hb i parent born k t (root left) (root right) ho.1 ht).trans ho.1
      cases newShape with
      | cell j slot =>
        have hj : j = i := hr
        subst j
        have hd := congrArg Node.data (Option.some.inj (hn.symm.trans hread))
        cases hd
      | done j v s =>
        have hj : j = i := hr
        subst j
        have hd := congrArg Node.data (Option.some.inj (hn.symm.trans hread))
        cases hd
      | branch j k' t' left' right' =>
        have hj : j = i := hr
        subst j
        have hd := Data.branch.inj (congrArg Node.data (Option.some.inj (hn.1.symm.trans hread)))
        rcases hd with ⟨hk,htime,_,hroot⟩
        subst k'
        subst t'
        have hcut : ¬T-1 < t := by omega
        have hright : Equiv (cut (T-1) (interpret oldCells right)) (cut (T-1) (interpret newCells right')) := by
          have hh : Equiv
              (.branch k t [] (cut (T-1) (interpret oldCells left)) (cut (T-1) (interpret oldCells right)))
              (.branch k t [] (cut (T-1) (interpret newCells left')) (cut (T-1) (interpret newCells right'))) := by
            simpa only [interpret,cut,ite_eq_right hcut] using he
          cases hh with
          | branch _ hright => exact hright
        obtain ⟨part,hpath,ha,hlow,hlen⟩ := ihr right' i t ho.2.2 hn.2.2 hc.2.2 hroot hright hend
        refine ⟨part,.right i k t left' right' part hpath,?_,hlow,?_⟩
        · simpa only [anchor,ite_eq_left ht] using ha
        · simpa only [interpret,later,ite_eq_right (show ¬T ≤ t by omega),Nat.zero_add] using hlen
    · have hcCell : Equiv (cut (T-1) (interpret newCells newShape))
          (.cell (vertices (interpret oldCells left) ++ vertices (interpret oldCells right))) := by
        simpa only [interpret,cut,ite_eq_left (show T-1 < t by omega)] using he.symm
      refine ⟨newShape,.here _,?_,cut_cell_low T born _ _ hc hcCell,rfl⟩
      simpa only [anchor,ite_eq_right ht,root] using hr

end DynamicLexBFS.PaperCachePath
