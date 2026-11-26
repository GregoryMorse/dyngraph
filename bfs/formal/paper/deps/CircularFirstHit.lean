module
public import CircularTreeReparent
public import VirtualFirstHit

@[expose] public section

/-! Selective first-hit updates read raw parents and the real-root index,
then execute the proved circular assignment. The hit map is maintained
alongside the tree; the reference state is used only in the proof. -/
namespace DynamicLexBFS.CircularFirstHit
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  tree : CircularTree.State α
  hit : α → Bool

structure Related (r : α) (state : State α) (reference : VirtualFirstHit.State α) : Prop where
  tree : CircularTree.Related r state.tree reference.tree
  hit : state.hit = reference.hit

def project (r : α) (state : State α) : FirstHitStore.State α := ⟨CircularTree.fields r state.tree,state.hit⟩

def settled (r : α) (position : PositionStore.Store α) (T : Nat) (state : CircularTree.State α) (v : α) : Bool :=
  match state.parent v with
  | none => false
  | some p => if p = r then CircularTree.rootEdge r state v else PrefixVisited.prefixFlag position T p

theorem project_eq (r : α) (state : State α) (reference : VirtualFirstHit.State α) (hr : Related r state reference) :
    project r state = VirtualFirstHit.project r reference := by
  simp only [project,VirtualFirstHit.project,CircularTree.fields_eq r state.tree reference.tree hr.tree,hr.hit]

theorem settled_eq (r : α) (position : PositionStore.Store α) (T : Nat)
    (state : CircularTree.State α) (reference : VirtualTree.State α) (v : α)
    (hr : CircularTree.Related r state reference) :
    settled r position T state v = VirtualFirstHit.settled r position T reference v := by
  simp only [settled,VirtualFirstHit.settled,hr.parent,CircularTree.root_edge_eq r state reference hr]
  rfl

def step (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (state : State α) : State α × Nat :=
  if visited v || state.hit v then (state,4) else
  if settled r position T state.tree v then (⟨state.tree,IndexedReach.mark state.hit v⟩,8) else
    let assigned := CircularTreeReparent.assign r state.tree p v
    (⟨assigned.1,IndexedReach.mark state.hit v⟩,assigned.2+8)

theorem refines (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (state : State α) (reference : VirtualFirstHit.State α)
    (hr : Related r state reference) (hm : VirtualTree.Model r reference.tree) (hroot : visited r = true) :
    Related r (step r position T visited p v state).1 (VirtualFirstHit.step r position T visited p v reference).1 ∧
      (step r position T visited p v state).2 ≤ 4*(VirtualFirstHit.step r position T visited p v reference).2 := by
  by_cases hs : (visited v || reference.hit v) = true
  · simp only [step,VirtualFirstHit.step,hr.hit,ite_eq_left hs]
    exact ⟨hr,by decide⟩
  · have hvr : v ≠ r := by
      intro he
      subst v
      exact hs (by simp [hroot])
    by_cases ht : VirtualFirstHit.settled r position T reference.tree v = true
    · simp only [step,VirtualFirstHit.step,hr.hit,ite_eq_right hs,
        settled_eq r position T state.tree reference.tree v hr.tree,ite_eq_left ht]
      exact ⟨⟨hr.tree,rfl⟩,by decide⟩
    · have hc := CircularTreeReparent.assign_refines r state.tree reference.tree p v hr.tree hm hvr
      simp only [step,VirtualFirstHit.step,hr.hit,ite_eq_right hs,
        settled_eq r position T state.tree reference.tree v hr.tree,ite_eq_right ht]
      refine ⟨⟨hc.1,rfl⟩,?_⟩
      have hb := hc.2
      omega

end DynamicLexBFS.CircularFirstHit
