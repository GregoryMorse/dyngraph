module
public import PaperCacheEvents

@[expose] public section

/-! S02.correct/S03.maintenance / LEX:extra:cache. Actual stored-parent
ascent, with suffix-event reads derived from chronology and replay. -/
namespace DynamicLexBFS.PaperCacheAscent
open History CertificateHeap PaperHeapFrame PaperCacheWalk PaperCacheEvents
variable {α : Type}

def anchor (T : Nat) : Shape α → Nat
  | .cell i _ | .done i _ _ => i
  | .branch i _ t _ right => if t < T then anchor T right else i

def ascend (heap : Heap α) (T : Nat) : Nat → Nat → Walk
  | 0,i => ⟨i,0,1⟩
  | fuel+1,i => match heap i with
    | some node =>
      if T ≤ node.born then
        let tail := ascend heap T fuel node.parent
        ⟨tail.node,tail.reads+1,tail.charge+12⟩
      else ⟨i,1,8⟩
    | none => ⟨i,1,8⟩

theorem ascend_all (heap : Heap α) (T : Nat) (cells : Nat → List α) (shape : Shape α)
    (parent born extra : Nat) (hr : Rep heap parent born shape)
    (hl : Low T (interpret cells shape)) (hb : T ≤ born) :
    let out := ascend heap T (height (interpret cells shape)+extra) (last shape)
    let tail := ascend heap T extra parent
    out.node = tail.node ∧ out.reads = tail.reads+height (interpret cells shape) ∧
      out.charge = tail.charge+12*height (interpret cells shape) := by
  induction shape generalizing parent born extra with
  | cell i slot =>
    have hread : heap i = some ⟨parent,born,.cell slot⟩ := hr
    refine ⟨?_,?_,?_⟩ <;> simp only [interpret,height,last,Nat.add_comm 1 extra,ascend,hread,ite_eq_left hb]
  | done i v t =>
    have hread : heap i = some ⟨parent,born,.done v t⟩ := hr
    refine ⟨?_,?_,?_⟩ <;> simp only [interpret,height,last,Nat.add_comm 1 extra,ascend,hread,ite_eq_left hb]
  | branch i k t left right _ ihr =>
    have hh := ihr i t (extra+1) hr.2.2 hl.2.2 hl.1
    have hstep : ascend heap T (extra+1) i =
        ⟨(ascend heap T extra parent).node,(ascend heap T extra parent).reads+1,
          (ascend heap T extra parent).charge+12⟩ := by
      simp only [ascend,hr.1,ite_eq_left hb]
    rw [hstep] at hh
    dsimp only at hh
    have heq : height (interpret cells (.branch i k t left right))+extra =
        height (interpret cells right)+(extra+1) := by simp only [interpret,height]; omega
    dsimp only
    rw [heq]
    change (ascend heap T (height (interpret cells right)+(extra+1)) (last right)).node = (ascend heap T extra parent).node ∧
      (ascend heap T (height (interpret cells right)+(extra+1)) (last right)).reads = (ascend heap T extra parent).reads+(1+height (interpret cells right)) ∧
      (ascend heap T (height (interpret cells right)+(extra+1)) (last right)).charge = (ascend heap T extra parent).charge+12*(1+height (interpret cells right))
    exact ⟨hh.1,by omega,by omega⟩

theorem ascend_correct (heap : Heap α) (T : Nat) (cells : Nat → List α) (shape : Shape α)
    (parent born fuel : Nat) (hr : Rep heap parent born shape)
    (hc : Fringe.Chronological born (interpret cells shape)) (hb : born < T)
    (hf : later T (interpret cells shape)+1 ≤ fuel) :
    (ascend heap T fuel (last shape)).node = anchor T shape ∧
      (ascend heap T fuel (last shape)).reads = later T (interpret cells shape)+1 ∧
      (ascend heap T fuel (last shape)).charge ≤ 12*(later T (interpret cells shape)+1) := by
  induction shape generalizing parent born fuel with
  | cell i slot =>
    cases fuel with
    | zero => simp only [interpret,later] at hf; omega
    | succ fuel =>
      have hn : ¬T ≤ born := by omega
      have hread : heap i = some ⟨parent,born,.cell slot⟩ := hr
      simp only [last,ascend,hread,ite_eq_right hn,anchor,interpret,later]
      decide
  | done i v t =>
    cases fuel with
    | zero => simp only [interpret,later] at hf; omega
    | succ fuel =>
      have hn : ¬T ≤ born := by omega
      have hread : heap i = some ⟨parent,born,.done v t⟩ := hr
      simp only [last,ascend,hread,ite_eq_right hn,anchor,interpret,later]
      decide
  | branch i k t left right _ ihr =>
    by_cases ht : t < T
    · have hn : ¬T ≤ t := by omega
      have hroom : later T (interpret cells right)+1 ≤ fuel := by
        simpa only [interpret,later,ite_eq_right hn,Nat.zero_add] using hf
      simpa only [last,anchor,ite_eq_left ht,interpret,later,ite_eq_right hn,Nat.zero_add] using
        ihr i t fuel hr.2.2 hc.2.2 ht hroom
    · have hl : Low T (interpret cells right) :=
        low_mono T t _ (by omega) (chronological_low _ t hc.2.2)
      have hheight := low_height T (interpret cells right) hl
      have hlen : height (interpret cells right) = later T (interpret cells (.branch i k t left right)) := by
        simp only [interpret,later,ite_eq_left (Nat.le_of_not_gt ht)]
        omega
      let extra := fuel-height (interpret cells right)
      have hpositive : 0 < extra := by omega
      have heq : fuel = height (interpret cells right)+extra := by omega
      have hwalk := ascend_all heap T cells right i t extra hr.2.2 hl (Nat.le_of_not_gt ht)
      have hstop : ascend heap T extra i = ⟨i,1,8⟩ := by
        cases he : extra with
        | zero => omega
        | succ n => simp only [ascend,hr.1,ite_eq_right (show ¬T ≤ born by omega)]
      rw [hstop] at hwalk
      dsimp only at hwalk
      rw [heq]
      simp only [last,anchor,ite_eq_right ht]
      exact ⟨hwalk.1,by omega,by omega⟩

end DynamicLexBFS.PaperCacheAscent
