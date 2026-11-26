module
public import PaperInitialIndex
public import PaperInitialDiscoveryMean
public import PaperCachedInitialize
public import PaperActiveCache

@[expose] public section

/-! Source projections for the frozen complete initializer composition.
The computed search determines every mathematical output field. No new
algorithm or representation is introduced by these projection equalities. -/
namespace DynamicLexBFS.PaperInitializerSource

theorem order (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) :
    (PaperCachedInitialize.create succ pred r V).suffix=(InitialSearch.search succ pred r V).suffix := rfl

theorem machine (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) :
    let searched := InitialSearch.search succ pred r V
    let walked := PaperActiveCache.descend searched.state.base.certificate.heap (V.length+3)
      (PaperCacheWalk.rootHandle searched.state r)
    (PaperCachedInitialize.create succ pred r V).state.base.base.base.core.machine=
      (PaperCacheNormalize.normalize searched.state walked.value).state := by
  dsimp only
  rw [(PaperActiveCache.descend_refines _ _ _).1]
  rfl

theorem tree (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) :
    (PaperCachedInitialize.create succ pred r V).state.base.base.tree=
      (PaperInitialTree.create r succ (InitialSearch.search succ pred r V).suffix).value :=
  (PaperInitialTree.create_refines r succ (InitialSearch.search succ pred r V).suffix).1.symm

theorem indices (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) :
    (PaperCachedInitialize.create succ pred r V).state.base.base.base.core.globalOrder=
      (GlobalOrder.create (InitialSearch.search succ pred r V).suffix).1 := rfl

theorem rank (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) :
    (PaperCachedInitialize.create succ pred r V).state.base.base.base.rank=
      (RankStore.create (InitialSearch.search succ pred r V).suffix).1 := rfl

theorem registered (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) :
    (PaperCachedInitialize.create succ pred r V).state.base.base.base.core.registered=V.length := rfl

theorem boundaries (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) :
    (PaperCachedInitialize.create succ pred r V).state.base.bounds=
      (BoundaryResume.create r
        (fun v => ((PaperInitialTree.create r succ (InitialSearch.search succ pred r V).suffix).value.level v).getD 0)
        (InitialSearch.search succ pred r V).suffix).1 := by
  rw [(PaperInitialTree.create_refines r succ (InitialSearch.search succ pred r V).suffix).1]
  rfl

theorem tip (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) :
    let searched := InitialSearch.search succ pred r V
    let walked := PaperActiveCache.descend searched.state.base.certificate.heap (V.length+3)
      (PaperCacheWalk.rootHandle searched.state r)
    (PaperCachedInitialize.create succ pred r V).state.tip=
      (PaperCacheNormalize.normalize searched.state walked.value).tip := by
  dsimp only
  rw [(PaperActiveCache.descend_refines _ _ _).1]
  rfl

end DynamicLexBFS.PaperInitializerSource
