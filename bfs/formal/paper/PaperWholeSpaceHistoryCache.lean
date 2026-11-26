module
public import PaperWholeSpaceHistoryInputs
public import PaperCacheJoinSource

@[expose] public section

set_option maxRecDepth 2048

/-! LEX:thm:correct. Identify all arguments of the cached reference path with
the old state, edited rows, cutoff and suffix input observed by the actual
active update. This transfers the final cache tip and certificate agreement. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryAlignment
open PaperGrowingStored

theorem reference_cache (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (actual reference : State Nat) (same : Aligned actual reference)
    (l : Model E r V (pre ++ x :: post) actual) (rr : Model E r V (pre ++ x :: post) reference)
    (root : r ∈ V) (unique : V.Nodup) (target : y ∈ V) (keep : y ∉ pre ++ [x])
    (supported : StoredExecutable.Supported reference.bfs.base.base.base.core.machine.base) :
    let a := actual.bfs.base.base
    let b := reference.bfs.base.base
    let old := b.base.core.machine
    let T := pre.length + 1
    let fuel := V.length + 3
    let edited := (PaperGraphIndex.edit ins actual.graph x y).value
    let stages := PaperCacheJoinSource.context b reference.bfs.base.bounds supported ins r x y
      reference.bfs.tip reference.graph
    let ascent := PaperActiveCache.ascend old.base.certificate.heap T fuel actual.bfs.tip
    let repaired := StoredExecutable.update old.base old.done T supported (PaperActiveJoinSource.input a x)
      ins x y r a.base.core.globalOrder.position (PaperFirstHitPass.neighbors edited.outgoing)
      (PaperFirstHitPass.neighbors edited.incoming) V.length
    let descent := PaperActiveCache.descend repaired.state.base.certificate.heap fuel ascent.value
    stages.normalized = PaperCacheNormalize.normalize repaired.state descent.value := by
  let b := reference.bfs.base.base
  let old := b.base.core.machine
  let bounds := reference.bfs.base.bounds
  let raw := PaperCacheJoinState.raw b bounds supported ins r x y reference.graph
  have right : CircularCore.Model E r V (pre ++ x :: post) b := rr.2.1.core
  have pivot := GlobalOrder.pivot_position b.base.core.globalOrder pre post x right.core.core.core.globalOrder
  have registered : b.base.core.registered = V.length := right.core.core.core.registered
  have search := reference_search ins E r x y V pre post actual reference same l rr root unique target keep supported
  change PaperCacheNormalize.normalize raw.state.base.base.core.machine
    (PaperActiveCache.descend raw.state.base.base.core.machine.base.certificate.heap (b.base.core.registered + 3)
      (PaperActiveCache.ascend old.base.certificate.heap ((b.base.core.globalOrder.position x).getD 0)
        (b.base.core.registered + 3) reference.bfs.tip).value).value = _
  rw [PaperCacheJoinState.raw_machine b bounds supported ins r x y reference.graph, pivot, Option.getD_some,
    registered, ← same.tip, search]

end DynamicLexBFS.PaperWholeSpaceHistoryAlignment
