module
public import PaperFirstHitFinish
public import CircularPositionFrame

@[expose] public section

/-! The active update's first-hit replay sees the same prefix in the deferred
and cleared position stores. This relates the actual tree repair to the
reference update used in the history theorem. -/
namespace DynamicLexBFS.PaperWholeSpaceTreeAgreement

variable {α : Type} [DecidableEq α]

theorem replay_tree_agrees (r : α) (position : PositionStore.Store α)
    (pre before after : List α) (graph : CircularIndex.State α α) (head : CircularTree.State α)
    (indexed : PrefixVisited.Positions position (pre ++ before))
    (oldOrder : (pre ++ before).Nodup) (newOrder : (pre ++ after).Nodup) :
    let deferred := (PositionStore.writeFrom position (pre.length + 1) after).1
    let installed := (PositionStore.replace position pre.length before after).1
    (PaperFirstHitFinish.run r installed pre.length graph after head).value.fields.tree =
      (PaperFirstHitFinish.run r deferred pre.length graph after head).value.fields.tree := by
  let deferred := (PositionStore.writeFrom position (pre.length + 1) after).1
  let installed := (PositionStore.replace position pre.length before after).1
  let T := pre.length
  let succ := PaperFirstHitPass.neighbors graph
  let start (pos : PositionStore.Store α) : CircularFirstHitResume.State α :=
    ⟨⟨head, fun _ => false⟩, PrefixVisited.prefixFlag pos T⟩
  have sameFlag : PrefixVisited.prefixFlag installed T = PrefixVisited.prefixFlag deferred T :=
    (DeferredPrefix.reference_flag position pre before after indexed oldOrder newOrder).symm
  have sameStart : start installed = start deferred := by
    simp only [start, sameFlag]
  have sameRun := CircularPositionFrame.resume_eq r installed deferred T succ after (start deferred) sameFlag
  change (PaperFirstHitFinish.run r installed T graph after head).value.fields.tree =
    (PaperFirstHitFinish.run r deferred T graph after head).value.fields.tree
  rw [PaperFirstHitFinish.same_tree r installed T graph after head,
    PaperFirstHitFinish.same_tree r deferred T graph after head]
  change (PaperFirstHit.run r installed T succ after (start installed)).value.fields.tree =
    (PaperFirstHit.run r deferred T succ after (start deferred)).value.fields.tree
  rw [(PaperFirstHit.run_refines r installed T succ after (start installed)).1,
    (PaperFirstHit.run_refines r deferred T succ after (start deferred)).1, sameStart, sameRun]

end DynamicLexBFS.PaperWholeSpaceTreeAgreement
