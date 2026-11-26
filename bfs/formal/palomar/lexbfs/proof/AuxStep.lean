module
public import AuxFields

@[expose] public section

/-! Compute and write one vertex's parent and level. The predecessor's
stored level is justified by its membership in the already settled prefix. -/
namespace DynamicLexBFS.AuxStep
open Completion Relabel ActualDistances AuxFields
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem position_pivot (pre tail : List α) (r v : α) : position (pre ++ v :: tail) r pre.length = v := by
  simp [position,List.getD_eq_getElem?_getD]

theorem parent_in_prefix (E : α → α → Bool) (r v : α) (V pre tail : List α)
    (ho : RootedOrder E r V (pre ++ v :: tail)) (hv : v ≠ r) :
    ∃ p, p ∈ pre ∧ ParentState.first E r (pre ++ v :: tail) v = some p := by
  have hi : 0 < pre.length := by
    by_cases he : pre.length = 0
    · have hp := position_pivot pre tail r v
      rw [he,Metric.root_position E r V _ ho] at hp
      exact False.elim (hv hp.symm)
    · omega
  have hlen : pre.length < (pre ++ v :: tail).length := by simp
  obtain ⟨p,hp,hf,_⟩ := ParentState.first_parent_before E r V (pre ++ v :: tail) ho pre.length hi hlen
  rw [position_pivot] at hf
  exact ⟨p,by simpa using hp,hf⟩

def depth (state : State α) : Option α → Nat
  | none => 0
  | some p => (state.level p).getD 0+1

def advance (state : State α) (position : PositionStore.Store α) (rank : RankStore.Store α)
    (pred : α → List α) (r v : α) : State α × Nat :=
  let found := IndexedParent.compute position rank (pred v) r v
  (put state v found.1 (some (depth state found.1)),found.2+5)

theorem advance_correct_cost (E : α → α → Bool) (r v : α) (V pre tail : List α)
    (state : State α) (position : PositionStore.Store α) (rank : RankStore.Store α)
    (pred : α → List α) (d : α → Nat)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V (pre ++ v :: tail))
    (hd : ShortestOn E r (pre ++ v :: tail) d)
    (hm : Model state pre (ParentState.first E r (pre ++ v :: tail)) d)
    (hp : PrefixVisited.Positions position (pre ++ v :: tail))
    (hrank : RankStore.Model rank (pre ++ v :: tail))
    (he : ∀ p, p ∈ pred v ↔ E p v = true) :
    Model (advance state position rank pred r v).1 (pre ++ [v])
      (ParentState.first E r (pre ++ v :: tail)) d ∧
      (advance state position rank pred r v).2 ≤ 4*(pred v).length+8 := by
  have hc := IndexedParent.correct_cost E r v (pre ++ v :: tail) (pred v) position rank hp hrank ho.2.1 he
  have hvMem : v ∈ pre ++ v :: tail := by simp
  have hdepth : depth state (IndexedParent.compute position rank (pred v) r v).1 = d v := by
    rw [hc.1]
    by_cases hv : v = r
    · have hzero := PrefixLevels.root_zero E r (pre ++ v :: tail) d (by simp [hv]) hd
      simp [ParentState.first,hv,depth,hzero]
    · obtain ⟨p,hpPre,hfirst⟩ := parent_in_prefix E r v V pre tail ho hv
      obtain ⟨q,hq,hlevel⟩ := parent_distance E r V (pre ++ v :: tail) d hr hn ho hd v hvMem hv
      have hqp : q = p := Option.some.inj (hq.symm.trans hfirst)
      subst q
      rw [hfirst,depth,hm.2 p,ite_eq_left hpPre,Option.getD_some]
      omega
  refine ⟨?_,?_⟩
  · simp only [advance]
    rw [hdepth,hc.1]
    exact write_model state pre (ParentState.first E r (pre ++ v :: tail)) d hm v
  · change (IndexedParent.compute position rank (pred v) r v).2+5 ≤ 4*(pred v).length+8
    omega

end DynamicLexBFS.AuxStep
