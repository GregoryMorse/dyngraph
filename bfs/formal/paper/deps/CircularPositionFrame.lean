module
public import CircularBeforeCleanup
public import DeferredPrefix

@[expose] public section

/-! Circular suffix resumption observes positions only through the retained
cut predicate. Deferred clearing therefore needs no copied position map. -/
namespace DynamicLexBFS.CircularPositionFrame
variable {α : Type} [DecidableEq α]

theorem settled_eq (r : α) (left right : PositionStore.Store α) (T : Nat)
    (state : CircularTree.State α) (v : α)
    (he : PrefixVisited.prefixFlag left T = PrefixVisited.prefixFlag right T) :
    CircularFirstHit.settled r left T state v = CircularFirstHit.settled r right T state v := by
  simp only [CircularFirstHit.settled,he]

theorem step_eq (r : α) (left right : PositionStore.Store α) (T : Nat)
    (visited : α → Bool) (p v : α) (state : CircularFirstHit.State α)
    (he : PrefixVisited.prefixFlag left T = PrefixVisited.prefixFlag right T) :
    CircularFirstHit.step r left T visited p v state = CircularFirstHit.step r right T visited p v state := by
  simp only [CircularFirstHit.step,settled_eq r left right T state.tree v he]

theorem row_eq (r : α) (left right : PositionStore.Store α) (T : Nat)
    (visited : α → Bool) (p : α) (neighbors : List α) (state : CircularFirstHit.State α)
    (he : PrefixVisited.prefixFlag left T = PrefixVisited.prefixFlag right T) :
    CircularFirstHitRow.run r left T visited p neighbors state =
      CircularFirstHitRow.run r right T visited p neighbors state := by
  induction neighbors generalizing state with
  | nil => rfl
  | cons v vs ih =>
    simp only [CircularFirstHitRow.run,step_eq r left right T visited p v state he,ih]

theorem resume_eq (r : α) (left right : PositionStore.Store α) (T : Nat)
    (succ : α → List α) (suffix : List α) (state : CircularFirstHitResume.State α)
    (he : PrefixVisited.prefixFlag left T = PrefixVisited.prefixFlag right T) :
    CircularFirstHitResume.run r left T succ suffix state =
      CircularFirstHitResume.run r right T succ suffix state := by
  induction suffix generalizing state with
  | nil => rfl
  | cons p ps ih =>
    simp only [CircularFirstHitResume.run,
      row_eq r left right T (IndexedReach.mark state.visited p) p (succ p) state.fields he,ih]

theorem complete_eq (r : α) (left right : PositionStore.Store α) (T : Nat)
    (head : CircularTree.State α × Nat) (succ : α → List α) (suffix : List α)
    (he : PrefixVisited.prefixFlag left T = PrefixVisited.prefixFlag right T) :
    CircularBeforeCleanup.complete r T head succ left suffix =
      CircularBeforeCleanup.complete r T head succ right suffix := by
  simp only [CircularBeforeCleanup.complete,
    resume_eq r left right T succ suffix _ he,CircularBeforeCleanup.initial,he]

end DynamicLexBFS.CircularPositionFrame
