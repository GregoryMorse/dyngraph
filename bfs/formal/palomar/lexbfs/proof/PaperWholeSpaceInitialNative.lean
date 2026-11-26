module
public import PaperWholeSpaceCacheCall
public import PaperWholeSpaceInitialBound

@[expose] public section

set_option maxRecDepth 2048

/-! LEX:extra:setup and LEX:complexity:certificate_space. Include the
initializer's cache descent, release, and final installed node state
with the checked initial search heap and workspace. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialNative
open History Completion PaperCertificatePeakProgram
open PaperTimeClausesModel (graphSize)

def cachePoints (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) : List Snapshot :=
  let built := (PaperLexCore.create succ pred r V).state
  let machine := built.base.base.core.machine
  let first := PaperCacheWalk.rootHandle machine r
  let tip := (PaperCacheWalk.descend machine.base.certificate.heap (built.base.base.core.registered+3) first).node
  observe (PaperActiveCache.normalize machine tip).value.1.base.certificate ::
    PaperWholeSpaceCache.normalizePoints machine tip

def heapPoints (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) : List Snapshot :=
  PaperCertificatePeakProgram.initial succ pred r V ++ cachePoints succ pred r V

def scratchWords (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) : Nat :=
  let built := (PaperLexCore.create succ pred r V).state
  let machine := built.base.base.core.machine
  let first := PaperCacheWalk.rootHandle machine r
  let fuel := built.base.base.core.registered+3
  let tip := (PaperCacheWalk.descend machine.base.certificate.heap fuel first).node
  PaperWholeSpaceInitial.scratch succ pred r V +
    128*PaperWholeSpaceCache.descendFrames machine.base.certificate.heap fuel first +
    PaperWholeSpaceCache.normalizeAlloc machine tip + 64

private theorem scratch_sum (vertices size search frames collapse : Nat)
    (vertexBound : vertices≤size) (searchBound : search≤16384*(size+1))
    (framesBound : frames≤vertices+4) (collapseBound : collapse≤384) :
    search+128*frames+collapse+64≤17408*(size+1) := by omega

theorem bounds (E : Nat → Nat → Bool) (r : Nat) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    scratchWords succ pred r V≤17408*(graphSize E V+1) ∧
    ∀ point∈heapPoints succ pred r V, bounded point ∧ nodes point≤2*graphSize E V+3 := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  let result := PaperLexCore.create succ pred r V
  let core := result.state.base.base.core
  let machine := core.machine
  let first := PaperCacheWalk.rootHandle machine r
  let fuel := core.registered+3
  let tip := (PaperCacheWalk.descend machine.base.certificate.heap fuel first).node
  have old := PaperWholeSpaceInitialBound.initial_bound E r V graph hg support root unique
  have rows := PaperGraphRead.row_inputs graph E hg
  have closed := PaperGraphSupport.support_closed E V support
  have correct := (PaperLexCore.initialize_correct_charge E succ pred r V rows.1 rows.2.1 rows.2.2 closed root unique).1
  have logical : OrderCore.Model E r V result.suffix core := correct.core.core.core.core
  have installed := PaperWholeSpaceCacheCall.store_bound E r V result.suffix core logical
  have oldNodes := PaperCertificatePeakBound.model_bound E r V result.suffix core logical root unique closed
  have frame := (PaperWholeSpaceCacheBound.descent machine.base.certificate.heap fuel first).2
  have temporary := PaperWholeSpaceCacheBound.normalize_allocation machine tip
  have VSize : V.length≤graphSize E V := by unfold graphSize; omega
  have registerCount : core.registered=V.length := logical.registered
  refine ⟨?_,?_⟩
  · change PaperWholeSpaceInitial.scratch succ pred r V+
        128*PaperWholeSpaceCache.descendFrames machine.base.certificate.heap fuel first+
        PaperWholeSpaceCache.normalizeAlloc machine tip+64≤17408*(graphSize E V+1)
    have init : PaperWholeSpaceInitial.scratch succ pred r V≤16384*(graphSize E V+1) := old.1
    have sizeFuel : fuel=V.length+3 := congrArg (· + 3) registerCount
    have frameBound : PaperWholeSpaceCache.descendFrames machine.base.certificate.heap fuel first≤V.length+4 := by
      simpa only [sizeFuel,Nat.add_assoc] using frame
    exact scratch_sum V.length (graphSize E V) _ _ _ VSize init frameBound temporary
  · intro point member
    rcases List.mem_append.mp member with before | cache
    · exact old.2 point before
    · have normalized := PaperWholeSpaceCacheBound.normalize_footprint machine tip installed
      have peak := PaperCertificatePeakSource.below_count _ _ normalized point cache
      exact ⟨peak.1,Nat.le_trans peak.2 oldNodes⟩

end DynamicLexBFS.PaperWholeSpaceInitialNative
