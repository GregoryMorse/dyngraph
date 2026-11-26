module
public import VirtualFirstHitRow
public import FirstHitCut

@[expose] public section

/-! Compose raw-tree row edits over the computed output suffix. A pivot's
presence and non-root status follow from the rooted order and settled
levels. The maintained position index supplies the root cut test. -/
namespace DynamicLexBFS.VirtualFirstHitResume
open Completion ActualDistances IndexedCost
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  fields : VirtualFirstHit.State α
  visited : α → Bool

def project (r : α) (state : State α) : FirstHitResume.State α :=
  ⟨VirtualFirstHit.project r state.fields,state.visited⟩

def run (r : α) (position : PositionStore.Store α) (T : Nat) (succ : α → List α) :
    List α → State α → State α × Nat
  | [], state => (state,0)
  | p :: ps, state =>
    let visited := IndexedReach.mark state.visited p
    let row := VirtualFirstHitRow.run r position T visited p (succ p) state.fields
    let rest := run r position T succ ps ⟨row.1,visited⟩
    (rest.1,row.2+rest.2+2)

theorem correct_cost (E : α → α → Bool) (r : α) (V pre suffix : List α) (d : α → Nat)
    (position : PositionStore.Store α) (T : Nat) (succ : α → List α) (state : State α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V (pre ++ suffix))
    (hd : ShortestOn E r (pre ++ suffix) d) (hroot : r ∈ pre)
    (hseen : IndexedReach.Seen state.visited pre)
    (hm : FirstHitStore.Marked (VirtualFirstHit.project r state.fields))
    (hview : FirstHitStore.view position T (VirtualFirstHit.project r state.fields) = ParentState.first E r pre)
    (hready : SettledLevels.Ready r (FirstHitStore.view position T (VirtualFirstHit.project r state.fields))
      (VirtualFirstHit.project r state.fields).fields d)
    (he : ∀ p v, v ∈ succ p ↔ E p v = true)
    (htree : VirtualTree.Model r state.fields.tree)
    (hcut : PrefixVisited.prefixFlag position T r = true) :
    VirtualTree.Model r (run r position T succ suffix state).1.fields.tree ∧
      project r (run r position T succ suffix state).1 =
        (FirstHitResume.run position T succ suffix (project r state)).1 ∧
      (run r position T succ suffix state).2 ≤
        47*mass (fun p => (succ p).length) suffix+2*suffix.length := by
  induction suffix generalizing pre state with
  | nil => exact ⟨htree,rfl,by simp [run,mass]⟩
  | cons p ps ih =>
    let visited := IndexedReach.mark state.visited p
    let row := VirtualFirstHitRow.run r position T visited p (succ p) state.fields
    let next : State α := ⟨row.1,visited⟩
    have hseen' : IndexedReach.Seen visited (pre ++ [p]) := IndexedReach.mark_seen state.visited pre p hseen
    have hroot' : r ∈ pre ++ [p] := List.mem_append_left _ hroot
    have hpr : p ≠ r := by
      intro heq
      subst p
      exact (List.nodup_append.mp ho.2.1).2.2 r hroot r (by simp) rfl
    have hpLevel := FirstHitGraph.popped_level E r p V pre ps d position T
      (VirtualFirstHit.project r state.fields) ho hd hview hready
    have hpActive : state.fields.tree.present p = true :=
      (htree.level_present p).mp ⟨d p,hpLevel⟩
    have ht := VirtualFirstHitRow.correct_cost r position T visited p (succ p) state.fields
      htree ((hseen' r).mpr hroot') ((hseen' p).mpr (by simp)) hpr hcut hpActive
    have hc := FirstHitRow.correct_cost E r p V pre ps (succ p) d position T visited
      (VirtualFirstHit.project r state.fields) hr hn ho hd hroot' hseen' hm hview hready (he p)
    have ho' : RootedOrder E r V ((pre ++ [p]) ++ ps) := by
      simpa only [List.append_assoc,List.singleton_append] using ho
    have hd' : ShortestOn E r ((pre ++ [p]) ++ ps) d := by
      simpa only [List.append_assoc,List.singleton_append] using hd
    have hm' : FirstHitStore.Marked (VirtualFirstHit.project r next.fields) := by
      change FirstHitStore.Marked (VirtualFirstHit.project r row.1)
      rw [ht.2.1]
      exact hc.1
    have hv' : FirstHitStore.view position T (VirtualFirstHit.project r next.fields) =
        ParentState.first E r (pre ++ [p]) := by
      change FirstHitStore.view position T (VirtualFirstHit.project r row.1) = _
      rw [ht.2.1]
      exact hc.2.1
    have hl' : SettledLevels.Ready r (FirstHitStore.view position T (VirtualFirstHit.project r next.fields))
        (VirtualFirstHit.project r next.fields).fields d := by
      change SettledLevels.Ready r (FirstHitStore.view position T (VirtualFirstHit.project r row.1))
        (VirtualFirstHit.project r row.1).fields d
      rw [ht.2.1]
      exact hc.2.2.1
    have hi := ih (pre ++ [p]) next ho' hd' hroot' hseen' hm' hv' hl' ht.1
    have hnext : project r next =
        ⟨(FirstHitRow.run position T visited p (succ p) (VirtualFirstHit.project r state.fields)).1,visited⟩ := by
      change (⟨VirtualFirstHit.project r row.1,visited⟩ : FirstHitResume.State α) = _
      rw [ht.2.1]
    refine ⟨hi.1,?_,?_⟩
    · change project r (run r position T succ ps next).1 = _
      rw [hi.2.1,hnext]
      rfl
    · change row.2+(run r position T succ ps next).2+2 ≤ _
      have hrow := ht.2.2.2
      change row.2 ≤ 47*(succ p).length at hrow
      have hrest := hi.2.2
      simp only [mass,List.length_cons]
      omega

theorem indexed_correct_cost (E : α → α → Bool) (r : α) (V pre suffix : List α) (d : α → Nat)
    (position : PositionStore.Store α) (succ : α → List α) (state : State α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V (pre ++ suffix))
    (hd : ShortestOn E r (pre ++ suffix) d) (hroot : r ∈ pre)
    (hseen : IndexedReach.Seen state.visited pre)
    (hm : FirstHitStore.Marked (VirtualFirstHit.project r state.fields))
    (hview : FirstHitStore.view position pre.length (VirtualFirstHit.project r state.fields) = ParentState.first E r pre)
    (hready : SettledLevels.Ready r (FirstHitStore.view position pre.length (VirtualFirstHit.project r state.fields))
      (VirtualFirstHit.project r state.fields).fields d)
    (he : ∀ p v, v ∈ succ p ↔ E p v = true)
    (htree : VirtualTree.Model r state.fields.tree)
    (hposition : PrefixVisited.Positions position (pre ++ suffix)) :
    VirtualTree.Model r (run r position pre.length succ suffix state).1.fields.tree ∧
      project r (run r position pre.length succ suffix state).1 =
        (FirstHitResume.run position pre.length succ suffix (project r state)).1 ∧
      (run r position pre.length succ suffix state).2 ≤
        47*mass (fun p => (succ p).length) suffix+2*suffix.length := by
  have hcut := ((FirstHitCut.initial_seen position pre suffix hposition ho.2.1) r).mpr hroot
  exact correct_cost E r V pre suffix d position pre.length succ state hr hn ho hd hroot
    hseen hm hview hready he htree hcut

end DynamicLexBFS.VirtualFirstHitResume
