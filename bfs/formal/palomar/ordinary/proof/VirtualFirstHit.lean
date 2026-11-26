module
public import VirtualReparent
public import FirstHitFrame

@[expose] public section

/-! Actual raw-parent/root-index tests and concrete tree edits implement
one selective first-hit field step. Root membership in the fixed cut is
explicit here and instantiated from the maintained index by resumption. -/
namespace DynamicLexBFS.VirtualFirstHit
open VirtualTreeFacts
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  tree : VirtualTree.State α
  hit : α → Bool

def project (r : α) (state : State α) : FirstHitStore.State α := ⟨VirtualTree.fields r state.tree,state.hit⟩

def settled (r : α) (position : PositionStore.Store α) (T : Nat) (state : VirtualTree.State α) (v : α) : Bool :=
  match state.parent v with
  | none => false
  | some p => if p = r then state.rootEdge v else PrefixVisited.prefixFlag position T p

theorem settled_none (r : α) (position : PositionStore.Store α) (T : Nat) (state : VirtualTree.State α) (v : α)
    (hr : PrefixVisited.prefixFlag position T r = true) :
    settled r position T state v = false ↔
      SelectiveParentView.indexedRetain position T (VirtualTree.parent r state v) = none := by
  cases hp : state.parent v with
  | none => simp [settled,VirtualTree.parent,hp,SelectiveParentView.indexedRetain]
  | some p =>
    by_cases hpr : p = r
    · subst p
      cases hf : state.rootEdge v with
      | false => simp [settled,VirtualTree.parent,hp,hf,SelectiveParentView.indexedRetain]
      | true => simp [settled,VirtualTree.parent,hp,hf,SelectiveParentView.indexedRetain,hr]
    · cases hf : PrefixVisited.prefixFlag position T p <;>
        simp [settled,VirtualTree.parent,hp,hpr,hf,SelectiveParentView.indexedRetain]

theorem reference_skipped (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (state : FirstHitStore.State α)
    (hs : (visited v || state.hit v) = true) :
    FirstHitStore.step position T visited p v state = (state,4) := by
  simp only [FirstHitStore.step,ite_eq_left hs]

theorem reference_retained (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (state : FirstHitStore.State α)
    (hs : ¬(visited v || state.hit v) = true)
    (hp : SelectiveParentView.indexedRetain position T (state.fields.parent v) ≠ none) :
    FirstHitStore.step position T visited p v state =
      (⟨state.fields,IndexedReach.mark state.hit v⟩,8) := by
  simp only [FirstHitStore.step,ite_eq_right hs,ite_eq_right hp]

theorem reference_assigned (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (state : FirstHitStore.State α)
    (hs : ¬(visited v || state.hit v) = true)
    (hp : SelectiveParentView.indexedRetain position T (state.fields.parent v) = none) :
    FirstHitStore.step position T visited p v state =
      (⟨FirstHitStore.assign state.fields p v,IndexedReach.mark state.hit v⟩,16) := by
  simp only [FirstHitStore.step,ite_eq_right hs,ite_eq_left hp]

def step (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (state : State α) : State α × Nat :=
  if visited v || state.hit v then (state,4) else
  if settled r position T state.tree v then (⟨state.tree,IndexedReach.mark state.hit v⟩,8) else
    let assigned := VirtualReparent.assign r state.tree p v
    (⟨assigned.1,IndexedReach.mark state.hit v⟩,assigned.2+8)

theorem correct_cost (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (state : State α) (hm : VirtualTree.Model r state.tree)
    (hr : visited r = true) (hp : visited p = true) (hpr : p ≠ r)
    (hcut : PrefixVisited.prefixFlag position T r = true) (hactive : state.tree.present p = true) :
    VirtualTree.Model r (step r position T visited p v state).1.tree ∧
      project r (step r position T visited p v state).1 =
        (FirstHitStore.step position T visited p v (project r state)).1 ∧
      (step r position T visited p v state).2 ≤ 46 := by
  by_cases hs : (visited v || state.hit v) = true
  · simp only [step,ite_eq_left hs]
    refine ⟨hm,?_,by decide⟩
    rw [reference_skipped position T visited p v (project r state) hs]
  · have hvr : v ≠ r := by
      intro he
      subst v
      exact hs (by simp [hr])
    have hpv : p ≠ v := by
      intro he
      subst p
      exact hs (by simp [hp])
    by_cases hsettled : settled r position T state.tree v = true
    · have hnot : SelectiveParentView.indexedRetain position T (VirtualTree.parent r state.tree v) ≠ none := by
        intro hn
        have hf := (settled_none r position T state.tree v hcut).mpr hn
        rw [hsettled] at hf
        cases hf
      have href := reference_retained position T visited p v (project r state) hs hnot
      simp only [step,ite_eq_right hs,ite_eq_left hsettled]
      refine ⟨hm,?_,by decide⟩
      rw [href]
      rfl
    · have hfalse : settled r position T state.tree v = false := by
        cases he : settled r position T state.tree v with
        | false => rfl
        | true => exact False.elim (hsettled he)
      have hnone := (settled_none r position T state.tree v hcut).mp hfalse
      have ha := VirtualReparent.assign_correct_cost r state.tree p v hm hvr hpr hpv hactive
      have href := reference_assigned position T visited p v (project r state) hs hnone
      simp only [step,ite_eq_right hs,ite_eq_right hsettled]
      refine ⟨ha.1,?_,?_⟩
      · rw [href]
        simp only [project,ha.2.1]
      · have hc := ha.2.2
        omega

theorem pivot_present (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (state : State α) (hm : VirtualTree.Model r state.tree)
    (hr : visited r = true) (hp : visited p = true) (hpr : p ≠ r)
    (hcut : PrefixVisited.prefixFlag position T r = true) (hactive : state.tree.present p = true) :
    (step r position T visited p v state).1.tree.present p = true := by
  have hc := correct_cost r position T visited p v state hm hr hp hpr hcut hactive
  obtain ⟨n,hn⟩ := (hm.level_present p).mpr hactive
  have hproject := congrArg (fun s : FirstHitStore.State α => s.fields.level p) hc.2.1
  have hframe := FirstHitReady.level_at_visited position T visited p v p (project r state) hp
  have hlevel : (step r position T visited p v state).1.tree.level p = state.tree.level p :=
    hproject.trans hframe
  exact (hc.1.level_present p).mp ⟨n,hlevel.trans hn⟩

end DynamicLexBFS.VirtualFirstHit
