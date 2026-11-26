module
public import PaperCachePath
public import PaperActiveCache

@[expose] public section

/-! D4.2 / LEX:extra:cache. Identify the terminal shape's rightmost
ending using the actual resumed suffix and the corrected replay prefix.
The companion cache walk must still return that exact ending. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open Completion CertificateHeap History

theorem replay_ending (E : Nat → Nat → Bool) (r : Nat) (V kept suffix : List Nat) (amended : Tree Nat)
    (state : LeafMachine.State Nat) (hr : r∈V) (hn : V.Nodup) (closed : Closed E V)
    (nonempty : kept≠[]) (validPrefix : Execution.Valid E r [] 1 kept (Size.initial r V))
    (prefixReplay : Equiv amended (History.run E 1 kept (Size.initial r V)))
    (validSuffix : Execution.Valid E r kept (1+kept.length) suffix amended)
    (covers : ∀ v, Reachable E r v ↔ v∈kept++suffix)
    (logical : LeafMachine.Model state (kept++suffix) (History.run E (1+kept.length) suffix amended)) :
    let replay := History.run E (1+kept.length) suffix amended
    RootedOrder E r V (kept++suffix) ∧ Equiv replay (History.run E 1 (kept++suffix) (Size.initial r V)) ∧
      ∃ cells live shape, CertificateMachine.Model state.base cells live shape ∧
        Equiv (interpret cells shape) replay ∧ CertificateLeafMap.Rep state.done shape ∧
        PaperCacheWalk.Ending shape (PaperCacheWalk.last shape) := by
  let replay := History.run E (1+kept.length) suffix amended
  have ready := ready_equiv E r V kept amended _ (ready_prefix E r V kept hr hn nonempty validPrefix) prefixReplay
  have final := ready_run E r V kept suffix (1+kept.length) amended ready validSuffix
  have preserved := (Execution.valid_equiv E r kept (1+kept.length) suffix prefixReplay).mp validSuffix
  have valid : Execution.Valid E r [] 1 (kept++suffix) (Size.initial r V) :=
    (valid_append E r [] kept suffix 1 (Size.initial r V)).mpr ⟨validPrefix,by simpa using preserved⟩
  have head : (kept++suffix).head?=some r := by
    have root := prefix_root E r V kept nonempty validPrefix
    cases kept with
    | nil => exact False.elim (nonempty rfl)
    | cons _ _ => exact root
  have rooted : RootedOrder E r V (kept++suffix) := ⟨head,final.unique,covers,valid⟩
  have equivalent : Equiv replay (History.run E 1 (kept++suffix) (Size.initial r V)) := by
    rw [History.run_append]
    exact History.run_equiv E (1+kept.length) suffix prefixReplay
  obtain ⟨cells,live,shape,modeled,history,leaves⟩ := logical.2
  have data := (PaperCacheWalk.rooted_data E r V (kept++suffix) hr hn closed rooted).2
  have ending := PaperCacheWalk.ending_of_data cells shape _ r (history.trans equivalent) data
  exact ⟨rooted,equivalent,cells,live,shape,modeled,history,leaves,ending⟩

theorem descend_ending (heap : Heap Nat) (cells : Nat → List Nat) (whole part : Shape Nat)
    (start fuel : Nat) (well : Rep heap 0 0 whole) (right : PaperCachePath.OnRight whole part)
    (same : start=root part) (bound : PaperCacheWalk.height (interpret cells part)≤fuel)
    (ending : PaperCacheWalk.Ending whole (PaperCacheWalk.last whole)) :
    let out := PaperActiveCache.descend heap fuel start
    out.value=PaperCacheWalk.last whole ∧ PaperCacheWalk.Ending whole out.value ∧
      out.requests=PaperCacheWalk.height (interpret cells part) ∧
      PaperVerifierMeter.units out≤1536*PaperCacheWalk.height (interpret cells part)+64 := by
  subst start
  obtain ⟨parent,born,represented⟩ := PaperCachePath.path_rep heap whole part 0 0 well right
  have walk := PaperCacheWalk.descend_correct heap cells part parent born fuel represented bound
  have word := PaperActiveCache.descend_refines heap fuel (root part)
  have same := word.1.trans (walk.1.trans (PaperCachePath.path_last whole part right).symm)
  refine ⟨same,?_,word.2.2.trans walk.2.1,?_⟩
  · rw [same]
    exact ending
  · have spent := word.2.1
    have budget := walk.2.2
    omega

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
