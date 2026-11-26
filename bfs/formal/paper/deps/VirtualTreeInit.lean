module
public import VirtualDiscoveryRun

@[expose] public section

/-! Initialize the concrete tree with its root and the executed outgoing
discovery pass. Final support, parents and shortest levels follow from
the computed rooted order, including absence of unreachable nodes. -/
namespace DynamicLexBFS.VirtualTreeInit
open Completion ActualDistances IndexedCost VirtualTree VirtualDiscovery
variable {α : Type} [DecidableEq α]

theorem complete_fields (E : α → α → Bool) (r : α) (V order : List α) (state : State α) (d : α → Nat)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order) (hd : ShortestOn E r order d)
    (hm : Model r state) (hreal : Real r state) (hp : parent r state = ParentState.first E r order)
    (hs : SettledLevels.Ready r (parent r state) (fields r state) d) :
    AuxFields.Model (fields r state) order (ParentState.first E r order) d := by
  have hroot : r ∈ order := by
    cases h : order with
    | nil =>
      have hh := ho.1
      rw [h] at hh
      cases hh
    | cons a tail =>
      have hh := ho.1
      rw [h] at hh
      have he : a = r := Option.some.inj hh
      simp [he]
  constructor
  · intro v
    change parent r state v = _
    rw [hp]
    by_cases hv : v ∈ order
    · simp only [ite_eq_left hv]
    · rw [ite_eq_right hv,SelectiveParentView.first_outside E r V order ho v hv]
  · intro v
    change state.level v = _
    by_cases hv : v ∈ order
    · rw [ite_eq_left hv]
      by_cases hvr : v = r
      · subst v
        have hz := PrefixLevels.root_zero E r order d hroot hd
        simpa only [hz] using hm.root_level
      · obtain ⟨p,hparent,_⟩ := parent_distance E r V order d hr hn ho hd v hv hvr
        exact hs.2 v p ((congrFun hp v).trans hparent)
    · rw [ite_eq_right hv]
      have hvr : v ≠ r := fun he => hv (he ▸ hroot)
      have hnone : parent r state v = none := (congrFun hp v).trans
        (SelectiveParentView.first_outside E r V order ho v hv)
      have habsent : state.present v = false := by
        cases he : state.present v with
        | false => rfl
        | true =>
          obtain ⟨p,hp⟩ := hreal v hvr he
          rw [hnone] at hp
          cases hp
      exact absent_level r state hm v habsent

def create (r : α) (succ : α → List α) (order : List α) : State α × Nat :=
  let started := initial r
  let built := VirtualDiscoveryRun.run r succ order started.1
  (built.1,started.2+built.2+2)

theorem create_correct_cost (E : α → α → Bool) (r : α) (V order : List α)
    (succ : α → List α) (d : α → Nat) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order) (hd : ShortestOn E r order d)
    (he : ∀ p w, w ∈ succ p ↔ E p w = true) :
    Model r (create r succ order).1 ∧
      AuxFields.Model (fields r (create r succ order).1) order (ParentState.first E r order) d ∧
      (create r succ order).2 ≤ 39*mass (fun p => (succ p).length) order+order.length+11 := by
  have hi := initial_correct_cost (α := α) r
  have hparent : parent r (initial r).1 = ParentState.first E r [] := by
    funext v
    simp [initial,parent,ParentState.first]
  have hready : SettledLevels.Ready r (parent r (initial r).1) (fields r (initial r).1) d := by
    refine ⟨hi.1.root_level,?_⟩
    intro v p hp
    rw [hparent] at hp
    simp [ParentState.first] at hp
  have hc := VirtualDiscoveryRun.correct_cost E r V [] order succ (initial r).1 d hr hn ho hd
    hi.1 (initial_real r) hparent hready he
  refine ⟨hc.1,complete_fields E r V order _ d hr hn ho hd hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1,?_⟩
  have hrun := hc.2.2.2.2
  change (initial r).2+(VirtualDiscoveryRun.run r succ order (initial r).1).2+2 ≤ _
  rw [hi.2]
  omega

end DynamicLexBFS.VirtualTreeInit
