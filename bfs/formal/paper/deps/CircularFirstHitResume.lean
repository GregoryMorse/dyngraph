module
public import CircularFirstHitRow
public import VirtualFirstHitResume

@[expose] public section

/-! Execute circular-tree first hits over the computed suffix. The
reference state is used only in the refinement proposition; the runtime
procedure stores one tree and advances its own visited index. -/
namespace DynamicLexBFS.CircularFirstHitResume
open Completion ActualDistances IndexedCost
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  fields : CircularFirstHit.State α
  visited : α → Bool

structure Related (r : α) (state : State α) (reference : VirtualFirstHitResume.State α) : Prop where
  fields : CircularFirstHit.Related r state.fields reference.fields
  visited : state.visited = reference.visited

def project (r : α) (state : State α) : FirstHitResume.State α :=
  ⟨CircularFirstHit.project r state.fields,state.visited⟩

def run (r : α) (position : PositionStore.Store α) (T : Nat) (succ : α → List α) :
    List α → State α → State α × Nat
  | [], state => (state,0)
  | p :: ps, state =>
    let visited := IndexedReach.mark state.visited p
    let row := CircularFirstHitRow.run r position T visited p (succ p) state.fields
    let rest := run r position T succ ps ⟨row.1,visited⟩
    (rest.1,row.2+rest.2+2)

theorem project_eq (r : α) (state : State α) (reference : VirtualFirstHitResume.State α)
    (hr : Related r state reference) : project r state = VirtualFirstHitResume.project r reference := by
  simp only [project,VirtualFirstHitResume.project,hr.visited,
    CircularFirstHit.project_eq r state.fields reference.fields hr.fields]

theorem refines (E : α → α → Bool) (r : α) (V pre suffix : List α) (d : α → Nat)
    (position : PositionStore.Store α) (T : Nat) (succ : α → List α)
    (state : State α) (reference : VirtualFirstHitResume.State α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V (pre ++ suffix))
    (hd : ShortestOn E r (pre ++ suffix) d) (hroot : r ∈ pre)
    (hseen : IndexedReach.Seen reference.visited pre)
    (hm : FirstHitStore.Marked (VirtualFirstHit.project r reference.fields))
    (hview : FirstHitStore.view position T (VirtualFirstHit.project r reference.fields) = ParentState.first E r pre)
    (hready : SettledLevels.Ready r (FirstHitStore.view position T (VirtualFirstHit.project r reference.fields))
      (VirtualFirstHit.project r reference.fields).fields d)
    (he : ∀ p v, v ∈ succ p ↔ E p v = true)
    (htree : VirtualTree.Model r reference.fields.tree)
    (hcut : PrefixVisited.prefixFlag position T r = true)
    (hrel : Related r state reference) :
    Related r (run r position T succ suffix state).1
      (VirtualFirstHitResume.run r position T succ suffix reference).1 ∧
      (run r position T succ suffix state).2 ≤
        4*(VirtualFirstHitResume.run r position T succ suffix reference).2 := by
  induction suffix generalizing pre state reference with
  | nil => exact ⟨hrel,by simp [run,VirtualFirstHitResume.run]⟩
  | cons p ps ih =>
    let visited := IndexedReach.mark reference.visited p
    let row := CircularFirstHitRow.run r position T visited p (succ p) state.fields
    let oldRow := VirtualFirstHitRow.run r position T visited p (succ p) reference.fields
    let next : State α := ⟨row.1,visited⟩
    let oldNext : VirtualFirstHitResume.State α := ⟨oldRow.1,visited⟩
    have hseen' : IndexedReach.Seen visited (pre ++ [p]) :=
      IndexedReach.mark_seen reference.visited pre p hseen
    have hroot' : r ∈ pre ++ [p] := List.mem_append_left _ hroot
    have hpr : p ≠ r := by
      intro heq
      subst p
      exact (List.nodup_append.mp ho.2.1).2.2 r hroot r (by simp) rfl
    have hpLevel := FirstHitGraph.popped_level E r p V pre ps d position T
      (VirtualFirstHit.project r reference.fields) ho hd hview hready
    have hpActive : reference.fields.tree.present p = true :=
      (htree.level_present p).mp ⟨d p,hpLevel⟩
    have hrow := CircularFirstHitRow.refines r position T visited p (succ p) state.fields reference.fields
      hrel.fields htree ((hseen' r).mpr hroot') ((hseen' p).mpr (by simp)) hpr hcut hpActive
    have ht := VirtualFirstHitRow.correct_cost r position T visited p (succ p) reference.fields
      htree ((hseen' r).mpr hroot') ((hseen' p).mpr (by simp)) hpr hcut hpActive
    have hc := FirstHitRow.correct_cost E r p V pre ps (succ p) d position T visited
      (VirtualFirstHit.project r reference.fields) hr hn ho hd hroot' hseen' hm hview hready (he p)
    have ho' : RootedOrder E r V ((pre ++ [p]) ++ ps) := by
      simpa only [List.append_assoc,List.singleton_append] using ho
    have hd' : ShortestOn E r ((pre ++ [p]) ++ ps) d := by
      simpa only [List.append_assoc,List.singleton_append] using hd
    have hm' : FirstHitStore.Marked (VirtualFirstHit.project r oldNext.fields) := by
      change FirstHitStore.Marked (VirtualFirstHit.project r oldRow.1)
      rw [ht.2.1]
      exact hc.1
    have hv' : FirstHitStore.view position T (VirtualFirstHit.project r oldNext.fields) =
        ParentState.first E r (pre ++ [p]) := by
      change FirstHitStore.view position T (VirtualFirstHit.project r oldRow.1) = _
      rw [ht.2.1]
      exact hc.2.1
    have hl' : SettledLevels.Ready r (FirstHitStore.view position T (VirtualFirstHit.project r oldNext.fields))
        (VirtualFirstHit.project r oldNext.fields).fields d := by
      change SettledLevels.Ready r (FirstHitStore.view position T (VirtualFirstHit.project r oldRow.1))
        (VirtualFirstHit.project r oldRow.1).fields d
      rw [ht.2.1]
      exact hc.2.2.1
    have hnext : Related r next oldNext := ⟨hrow.1,rfl⟩
    have hi := ih (pre ++ [p]) next oldNext ho' hd' hroot' hseen' hm' hv' hl' ht.1 hnext
    have hvis : IndexedReach.mark state.visited p = visited := by rw [hrel.visited]
    refine ⟨?_,?_⟩
    · simpa only [run,VirtualFirstHitResume.run,hvis] using hi.1
    · change (CircularFirstHitRow.run r position T (IndexedReach.mark state.visited p) p (succ p) state.fields).2 +
        (run r position T succ ps ⟨(CircularFirstHitRow.run r position T
          (IndexedReach.mark state.visited p) p (succ p) state.fields).1,IndexedReach.mark state.visited p⟩).2+2 ≤ _
      rw [hvis]
      change row.2+(run r position T succ ps next).2+2 ≤
        4*(oldRow.2+(VirtualFirstHitResume.run r position T succ ps oldNext).2+2)
      have hb : row.2 ≤ 4*oldRow.2 := hrow.2
      have hrest := hi.2
      omega

end DynamicLexBFS.CircularFirstHitResume
