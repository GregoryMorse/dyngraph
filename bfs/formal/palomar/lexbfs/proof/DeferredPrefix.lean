module
public import DeferredRank

@[expose] public section

/-! Writing new suffix positions preserves the retained-cut predicate,
including while dead old positions are still present for cleanup. -/
namespace DynamicLexBFS.DeferredPrefix
variable {α : Type} [DecidableEq α]

theorem write_flag (position : PositionStore.Store α) (pre oldSuffix newSuffix : List α)
    (hp : PrefixVisited.Positions position (pre ++ oldSuffix))
    (hold : (pre ++ oldSuffix).Nodup) (hnew : (pre ++ newSuffix).Nodup) :
    PrefixVisited.prefixFlag (PositionStore.writeFrom position (pre.length+1) newSuffix).1 pre.length =
      PrefixVisited.prefixFlag position pre.length := by
  have hseen : IndexedReach.Seen (PrefixVisited.prefixFlag position pre.length) pre := by
    simpa only [List.take_left] using PrefixVisited.prefix_seen position (pre ++ oldSuffix) pre.length hp hold
  funext v
  have hw := PositionStore.write_value position (pre.length+1) newSuffix
    (List.nodup_append.mp hnew).2.1 v
  by_cases hv : v ∈ newSuffix
  · rw [ite_eq_left hv] at hw
    have hnpre : v ∉ pre := by
      intro hm
      exact (List.nodup_append.mp hnew).2.2 v hm v hv rfl
    have hf : PrefixVisited.prefixFlag position pre.length v = false := by
      cases hh : PrefixVisited.prefixFlag position pre.length v with
      | false => rfl
      | true => exact False.elim (hnpre ((hseen v).mp hh))
    have hbound : ¬(pre.length+1+newSuffix.idxOf v ≤ pre.length) := by omega
    have hnflag : PrefixVisited.prefixFlag (PositionStore.writeFrom position (pre.length+1) newSuffix).1 pre.length v = false := by
      simp only [PrefixVisited.prefixFlag,hw,decide_eq_false hbound]
    exact hnflag.trans hf.symm
  · rw [ite_eq_right hv] at hw
    simp only [PrefixVisited.prefixFlag,hw]

theorem reference_flag (position : PositionStore.Store α) (pre oldSuffix newSuffix : List α)
    (hp : PrefixVisited.Positions position (pre ++ oldSuffix))
    (hold : (pre ++ oldSuffix).Nodup) (hnew : (pre ++ newSuffix).Nodup) :
    PrefixVisited.prefixFlag (PositionStore.writeFrom position (pre.length+1) newSuffix).1 pre.length =
      PrefixVisited.prefixFlag (PositionStore.replace position pre.length oldSuffix newSuffix).1 pre.length :=
  (write_flag position pre oldSuffix newSuffix hp hold hnew).trans
    (PositionStore.replace_prefix_flag position pre.length pre oldSuffix newSuffix rfl hp hold hnew).symm

end DynamicLexBFS.DeferredPrefix
