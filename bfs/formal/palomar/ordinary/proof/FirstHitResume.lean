module
public import FirstHitRow

@[expose] public section

/-! Resume selective parent and level maintenance over an output suffix.
The visited set is extended at each pop. The fixed cut predicate is read
through the maintained index, without copying the retained prefix. -/
namespace DynamicLexBFS.FirstHitResume
open Completion ActualDistances IndexedCost
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  fields : FirstHitStore.State α
  visited : α → Bool

def run (position : PositionStore.Store α) (T : Nat) (succ : α → List α) :
    List α → State α → State α × Nat
  | [], state => (state,0)
  | p :: ps, state =>
    let visited := IndexedReach.mark state.visited p
    let row := FirstHitRow.run position T visited p (succ p) state.fields
    let rest := run position T succ ps ⟨row.1,visited⟩
    (rest.1,row.2+rest.2+2)

theorem correct_cost (E : α → α → Bool) (r : α) (V pre suffix : List α) (d : α → Nat)
    (position : PositionStore.Store α) (T : Nat) (succ : α → List α) (state : State α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V (pre ++ suffix))
    (hd : ShortestOn E r (pre ++ suffix) d) (hroot : r ∈ pre)
    (hseen : IndexedReach.Seen state.visited pre)
    (hm : FirstHitStore.Marked state.fields)
    (hview : FirstHitStore.view position T state.fields = ParentState.first E r pre)
    (hready : SettledLevels.Ready r (FirstHitStore.view position T state.fields) state.fields.fields d)
    (he : ∀ p v, v ∈ succ p ↔ E p v = true) :
    IndexedReach.Seen (run position T succ suffix state).1.visited (pre ++ suffix) ∧
      FirstHitStore.Marked (run position T succ suffix state).1.fields ∧
      FirstHitStore.view position T (run position T succ suffix state).1.fields = ParentState.first E r (pre ++ suffix) ∧
      SettledLevels.Ready r (FirstHitStore.view position T (run position T succ suffix state).1.fields)
        (run position T succ suffix state).1.fields.fields d ∧
      (run position T succ suffix state).2 ≤ 17*mass (fun p => (succ p).length) suffix+2*suffix.length := by
  induction suffix generalizing pre state with
  | nil =>
    simp only [List.append_nil] at *
    exact ⟨hseen,hm,hview,hready,by simp [run,mass]⟩
  | cons p ps ih =>
    let visited := IndexedReach.mark state.visited p
    let row := FirstHitRow.run position T visited p (succ p) state.fields
    let next : State α := ⟨row.1,visited⟩
    have hseen' : IndexedReach.Seen visited (pre ++ [p]) := IndexedReach.mark_seen state.visited pre p hseen
    have hroot' : r ∈ pre ++ [p] := List.mem_append_left _ hroot
    have hc := FirstHitRow.correct_cost E r p V pre ps (succ p) d position T visited state.fields
      hr hn ho hd hroot' hseen' hm hview hready (he p)
    have ho' : RootedOrder E r V ((pre ++ [p]) ++ ps) := by
      simpa only [List.append_assoc,List.singleton_append] using ho
    have hd' : ShortestOn E r ((pre ++ [p]) ++ ps) d := by
      simpa only [List.append_assoc,List.singleton_append] using hd
    have hi := ih (pre ++ [p]) next ho' hd' hroot' hseen' hc.1 hc.2.1 hc.2.2.1
    have hout : run position T succ (p :: ps) state =
        ((run position T succ ps next).1,row.2+(run position T succ ps next).2+2) := rfl
    rw [hout]
    refine ⟨?_,hi.2.1,?_,hi.2.2.2.1,?_⟩
    · simpa only [List.append_assoc,List.singleton_append] using hi.1
    · simpa only [List.append_assoc,List.singleton_append] using hi.2.2.1
    · have hrow := hc.2.2.2
      have hrest := hi.2.2.2.2
      change row.2 ≤ 17*(succ p).length at hrow
      simp only [mass,List.length_cons]
      omega

end DynamicLexBFS.FirstHitResume
