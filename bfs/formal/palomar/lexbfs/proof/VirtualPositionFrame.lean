module
public import VirtualBeforeCleanup
public import DeferredPrefix

@[expose] public section

/-! The concrete tree resumption observes positions only through the
retained-cut predicate. Equal predicates give equal states and charges,
so deferred clearing does not require a copied final position map. -/
namespace DynamicLexBFS.VirtualPositionFrame
variable {α : Type} [DecidableEq α]

theorem settled_eq (r : α) (left right : PositionStore.Store α) (T : Nat)
    (state : VirtualTree.State α) (v : α)
    (he : PrefixVisited.prefixFlag left T = PrefixVisited.prefixFlag right T) :
    VirtualFirstHit.settled r left T state v = VirtualFirstHit.settled r right T state v := by
  simp only [VirtualFirstHit.settled,he]

theorem step_eq (r : α) (left right : PositionStore.Store α) (T : Nat)
    (visited : α → Bool) (p v : α) (state : VirtualFirstHit.State α)
    (he : PrefixVisited.prefixFlag left T = PrefixVisited.prefixFlag right T) :
    VirtualFirstHit.step r left T visited p v state = VirtualFirstHit.step r right T visited p v state := by
  simp only [VirtualFirstHit.step,settled_eq r left right T state.tree v he]

theorem row_eq (r : α) (left right : PositionStore.Store α) (T : Nat)
    (visited : α → Bool) (p : α) (neighbors : List α) (state : VirtualFirstHit.State α)
    (he : PrefixVisited.prefixFlag left T = PrefixVisited.prefixFlag right T) :
    VirtualFirstHitRow.run r left T visited p neighbors state =
      VirtualFirstHitRow.run r right T visited p neighbors state := by
  induction neighbors generalizing state with
  | nil => rfl
  | cons v vs ih =>
    simp only [VirtualFirstHitRow.run,step_eq r left right T visited p v state he,ih]

theorem resume_eq (r : α) (left right : PositionStore.Store α) (T : Nat)
    (succ : α → List α) (suffix : List α) (state : VirtualFirstHitResume.State α)
    (he : PrefixVisited.prefixFlag left T = PrefixVisited.prefixFlag right T) :
    VirtualFirstHitResume.run r left T succ suffix state =
      VirtualFirstHitResume.run r right T succ suffix state := by
  induction suffix generalizing state with
  | nil => rfl
  | cons p ps ih =>
    simp only [VirtualFirstHitResume.run,
      row_eq r left right T (IndexedReach.mark state.visited p) p (succ p) state.fields he,ih]

theorem complete_eq (r : α) (left right : PositionStore.Store α) (T : Nat)
    (head : VirtualTree.State α × Nat) (succ : α → List α) (suffix : List α)
    (he : PrefixVisited.prefixFlag left T = PrefixVisited.prefixFlag right T) :
    VirtualBeforeCleanup.complete r T head succ left suffix =
      VirtualBeforeCleanup.complete r T head succ right suffix := by
  simp only [VirtualBeforeCleanup.complete,
    resume_eq r left right T succ suffix _ he,VirtualBeforeCleanup.initial,he]

end DynamicLexBFS.VirtualPositionFrame
