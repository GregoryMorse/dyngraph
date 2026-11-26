module
public import FirstHitCleanup

@[expose] public section

/-! A maintained index after resumption recognizes the same retained cut
as the old index. Thus the selective program reads the new index directly;
there is no saved copy of all old positions. -/
namespace DynamicLexBFS.FirstHitCut
variable {α : Type} [DecidableEq α]

theorem head_view (oldPosition newPosition : PositionStore.Store α) (pre oldTail newTail : List α)
    (fields : AuxFields.State α)
    (hold : PrefixVisited.Positions oldPosition (pre ++ oldTail))
    (hnew : PrefixVisited.Positions newPosition (pre ++ newTail))
    (hon : (pre ++ oldTail).Nodup) (hnn : (pre ++ newTail).Nodup) :
    HeadFields.view newPosition pre.length fields = HeadFields.view oldPosition pre.length fields := by
  funext v
  simp only [HeadFields.view,
    SelectiveParentView.indexed_retain newPosition (pre ++ newTail) pre.length hnew hnn,
    SelectiveParentView.indexed_retain oldPosition (pre ++ oldTail) pre.length hold hon,List.take_left]

theorem initial_view (oldPosition newPosition : PositionStore.Store α) (pre oldTail newTail : List α)
    (fields : AuxFields.State α)
    (hold : PrefixVisited.Positions oldPosition (pre ++ oldTail))
    (hnew : PrefixVisited.Positions newPosition (pre ++ newTail))
    (hon : (pre ++ oldTail).Nodup) (hnn : (pre ++ newTail).Nodup) :
    FirstHitStore.view newPosition pre.length (FirstHitStore.initial fields) =
      HeadFields.view oldPosition pre.length fields := by
  rw [FirstHitStore.initial_view]
  exact head_view oldPosition newPosition pre oldTail newTail fields hold hnew hon hnn

theorem initial_seen (position : PositionStore.Store α) (pre tail : List α)
    (hp : PrefixVisited.Positions position (pre ++ tail)) (hn : (pre ++ tail).Nodup) :
    IndexedReach.Seen (PrefixVisited.prefixFlag position pre.length) pre := by
  simpa only [List.take_left] using PrefixVisited.prefix_seen position (pre ++ tail) pre.length hp hn

end DynamicLexBFS.FirstHitCut
