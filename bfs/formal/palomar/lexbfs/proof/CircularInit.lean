module
public import CircularCore
public import VirtualInit

@[expose] public section

/-! The computed search order drives the actual circular discovery pass.
No parent array, child rows or future tree is an executable input. -/
namespace DynamicLexBFS.CircularInit
open Completion ActualDistances IndexedCost CircularCore
variable {α : Type} [DecidableEq α]

def create (succ pred : α → List α) (r : α) (V : List α) : Result α :=
  let built := RankCore.create succ pred r V
  let tree := CircularTreeInit.create r succ built.suffix
  ⟨built.suffix,⟨built.state,tree.1⟩,built.charge+tree.2+3⟩

theorem refines (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    (create succ pred r V).suffix = (VirtualInit.create succ pred r V).suffix ∧
      Related r (create succ pred r V).state (VirtualInit.create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 4*(VirtualInit.create succ pred r V).charge := by
  let built := RankCore.create succ pred r V
  let tree := CircularTreeInit.create r succ built.suffix
  let oldTree := VirtualTreeInit.create r succ built.suffix
  have hb := RankCore.create_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn
  have ho : RootedOrder E r V built.suffix := hb.1.core.rooted
  obtain ⟨d,_,hd,_,_⟩ := rooted_distances E r V built.suffix hr hn ho
  have ht := CircularTreeInit.refines E r V built.suffix succ d hr hn ho hd hsucc
  refine ⟨rfl,⟨rfl,ht.1⟩,?_⟩
  change built.charge+tree.2+3 ≤ 4*(built.charge+oldTree.2+3)
  have hc : tree.2 ≤ 4*oldTree.2 := ht.2
  omega

theorem create_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    Model E r V (create succ pred r V).suffix (create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 4*(89*mass (fun v => (succ v).length) V+
        2*mass (fun v => (pred v).length) V+73*V.length+98) := by
  have hc := refines E succ pred r V hsucc hsn hpred hclosed hr hn
  have hv := VirtualInit.create_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn
  refine ⟨?_,Nat.le_trans hc.2.2 (Nat.mul_le_mul_left 4 hv.2)⟩
  rw [hc.1]
  exact related_model E r V _ _ _ hc.2.1 hv.1

end DynamicLexBFS.CircularInit
