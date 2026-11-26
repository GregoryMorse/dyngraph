module
public import CircularDiscoveryRun
public import VirtualTreeInit

@[expose] public section

/-! Build the indexed circular tree by actual outgoing discovery scans.
Parents and levels are computed by those scans, not supplied as inputs. -/
namespace DynamicLexBFS.CircularTreeInit
open Completion ActualDistances IndexedCost CircularTree
variable {α : Type} [DecidableEq α]

def create (r : α) (succ : α → List α) (order : List α) : State α × Nat :=
  let started := initial r
  let built := CircularDiscoveryRun.run r succ order started.1
  (built.1,started.2+built.2+2)

theorem refines (E : α → α → Bool) (r : α) (V order : List α)
    (succ : α → List α) (d : α → Nat) (hroot : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order) (hd : ShortestOn E r order d)
    (he : ∀ p w, w ∈ succ p ↔ E p w = true) :
    Related r (create r succ order).1 (VirtualTreeInit.create r succ order).1 ∧
      (create r succ order).2 ≤ 4*(VirtualTreeInit.create r succ order).2 := by
  have hi := initial_refines (α := α) r
  have hv := VirtualTree.initial_correct_cost (α := α) r
  have hparent : VirtualTree.parent r (VirtualTree.initial r).1 = ParentState.first E r [] := by
    funext v
    simp [VirtualTree.initial,VirtualTree.parent,ParentState.first]
  have hready : SettledLevels.Ready r (VirtualTree.parent r (VirtualTree.initial r).1)
      (VirtualTree.fields r (VirtualTree.initial r).1) d := by
    refine ⟨hv.1.root_level,?_⟩
    intro v p hp
    rw [hparent] at hp
    simp [ParentState.first] at hp
  have hc := CircularDiscoveryRun.refines E r V [] order succ d (initial r).1 (VirtualTree.initial r).1
    hroot hn ho hd hi.1 hv.1 (VirtualDiscovery.initial_real r) hparent hready he
  refine ⟨hc.1,?_⟩
  change (initial r).2+(CircularDiscoveryRun.run r succ order (initial r).1).2+2 ≤
    4*((VirtualTree.initial r).2+(VirtualDiscoveryRun.run r succ order (VirtualTree.initial r).1).2+2)
  have hb := hi.2
  have hrun := hc.2
  omega

theorem correct_cost (E : α → α → Bool) (r : α) (V order : List α)
    (succ : α → List α) (d : α → Nat) (hroot : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order) (hd : ShortestOn E r order d)
    (he : ∀ p w, w ∈ succ p ↔ E p w = true) :
    (∃ reference, VirtualTree.Model r reference ∧ Related r (create r succ order).1 reference) ∧
      AuxFields.Model (fields r (create r succ order).1) order (ParentState.first E r order) d ∧
      (create r succ order).2 ≤ 4*(39*mass (fun p => (succ p).length) order+order.length+11) := by
  have hc := refines E r V order succ d hroot hn ho hd he
  have hv := VirtualTreeInit.create_correct_cost E r V order succ d hroot hn ho hd he
  refine ⟨⟨_,hv.1,hc.1⟩,?_,Nat.le_trans hc.2 (Nat.mul_le_mul_left 4 hv.2.2)⟩
  rw [fields_eq r _ _ hc.1]
  exact hv.2.1

end DynamicLexBFS.CircularTreeInit
