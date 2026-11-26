module
public import RankIndex

@[expose] public section

/-! The maintained core with both direct order indices. -/
namespace DynamicLexBFS.RankCore
open Completion IndexedCost
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  core : OrderCore.State α
  rank : RankStore.Store α

structure Model (E : α → α → Bool) (r : α) (V selected : List α) (state : State α) : Prop where
  core : OrderCore.Model E r V selected state.core
  rank : RankStore.Model state.rank selected

structure Result (α : Type) where
  suffix : List α
  state : State α
  charge : Nat

def create (succ pred : α → List α) (r : α) (V : List α) : Result α :=
  let built := OrderCore.create succ pred r V
  let ranked := RankStore.create built.suffix
  ⟨built.suffix,⟨built.state,ranked.1⟩,built.charge+ranked.2+2⟩

theorem create_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    Model E r V (create succ pred r V).suffix (create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 50*mass (fun v => (succ v).length) V+
        2*mass (fun v => (pred v).length) V+72*V.length+84 := by
  have hc := OrderCore.create_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn
  have hi := RankStore.create_correct_cost (OrderCore.create succ pred r V).suffix
  have hsub : (OrderCore.create succ pred r V).suffix ⊆ V := by
    intro v hv
    exact reachable_in E r V hclosed hr v ((hc.1.rooted.2.2.1 v).mpr hv)
  have hlen := hc.1.rooted.2.1.length_le_of_subset hsub
  refine ⟨⟨hc.1,hi.1⟩,?_⟩
  simp only [create,hi.2]
  omega

theorem supported (E : α → α → Bool) (r : α) (V selected : List α) (state : State α)
    (hm : Model E r V selected state) : StoredExecutable.Supported state.core.machine.base :=
  OrderCore.supported E r V selected state.core hm.core

theorem indices (E : α → α → Bool) (r : α) (V selected : List α) (state : State α)
    (hm : Model E r V selected state) (v : α) (i : Nat) :
    state.rank i = some v ↔ state.core.globalOrder.position v = some i :=
  RankIndex.lookup_iff state.rank state.core.globalOrder.position selected hm.rank
    hm.core.globalOrder.2.1 hm.core.rooted.2.1 v i

end DynamicLexBFS.RankCore
