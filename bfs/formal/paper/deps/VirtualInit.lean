module
public import VirtualTreeInit

@[expose] public section

/-! Construct the maintained order/certificate core and its concrete
tree from the same computed order. Tree construction uses outgoing
first discoveries; no computed parent array is supplied to it. -/
namespace DynamicLexBFS.VirtualInit
open Completion ActualDistances IndexedCost VirtualCore
variable {α : Type} [DecidableEq α]

def create (succ pred : α → List α) (r : α) (V : List α) : Result α :=
  let built := RankCore.create succ pred r V
  let tree := VirtualTreeInit.create r succ built.suffix
  ⟨built.suffix,⟨built.state,tree.1⟩,built.charge+tree.2+3⟩

theorem create_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    Model E r V (create succ pred r V).suffix (create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 89*mass (fun v => (succ v).length) V+
        2*mass (fun v => (pred v).length) V+73*V.length+98 := by
  let built := RankCore.create succ pred r V
  let tree := VirtualTreeInit.create r succ built.suffix
  have hb := RankCore.create_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn
  have ho : RootedOrder E r V built.suffix := hb.1.core.rooted
  obtain ⟨d,_,hd,_,_⟩ := rooted_distances E r V built.suffix hr hn ho
  have ht := VirtualTreeInit.create_correct_cost E r V built.suffix succ d hr hn ho hd hsucc
  refine ⟨⟨⟨hb.1,⟨d,hd,ht.2.1⟩⟩,ht.1⟩,?_⟩
  have hsub : built.suffix ⊆ V := by
    intro v hv
    exact reachable_in E r V hclosed hr v ((ho.2.2.1 v).mpr hv)
  have hlen := ho.2.1.length_le_of_subset hsub
  have hmass := AuxMass.mass_subset (fun v => (succ v).length) built.suffix V ho.2.1 hsub
  have hbase := hb.2
  have htree := ht.2.2
  change built.charge ≤ 50*mass (fun v => (succ v).length) V+
    2*mass (fun v => (pred v).length) V+72*V.length+84 at hbase
  change tree.2 ≤ 39*mass (fun v => (succ v).length) built.suffix+built.suffix.length+11 at htree
  change built.charge+tree.2+3 ≤ _
  omega

end DynamicLexBFS.VirtualInit
