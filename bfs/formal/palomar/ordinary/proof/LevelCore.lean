module
public import LevelRun

@[expose] public section

/-! Construct indexed level endpoints with the verified search stores.
Boundary values are computed from actual levels of the selected vertices. -/
namespace DynamicLexBFS.LevelCore
open Completion IndexedCost
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  base : ChildrenCore.State α
  bounds : LevelStore.State

structure Model (E : α → α → Bool) (r : α) (V selected : List α) (state : State α) : Prop where
  core : ChildrenCore.Model E r V selected state.base
  bounds : LevelStore.Model state.bounds (selected.map (LevelValues.level state.base.base))

structure Result (α : Type) where
  suffix : List α
  state : State α
  charge : Nat

def create (succ pred : α → List α) (r : α) (V : List α) : Result α :=
  let built := ChildrenCore.create succ pred r V
  let filled := LevelRun.fill (LevelValues.level built.state.base) LevelStore.empty 1 built.suffix
  ⟨built.suffix,⟨built.state,filled.1⟩,built.charge+filled.2+2⟩

theorem create_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    Model E r V (create succ pred r V).suffix (create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 50*mass (fun v => (succ v).length) V+
        6*mass (fun v => (pred v).length) V+95*V.length+94 := by
  let built := ChildrenCore.create succ pred r V
  let filled := LevelRun.fill (LevelValues.level built.state.base) LevelStore.empty 1 built.suffix
  have hc := ChildrenCore.create_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn
  have hf := LevelRun.fill_correct_cost E r V [] built.suffix built.state.base LevelStore.empty
    hc.1.core hr hn LevelStore.empty_model
  have hsub : built.suffix ⊆ V := by
    intro v hv
    exact reachable_in E r V hclosed hr v ((hc.1.core.core.core.rooted.2.2.1 v).mpr hv)
  have hlen := hc.1.core.core.core.rooted.2.1.length_le_of_subset hsub
  refine ⟨⟨hc.1,hf.1⟩,?_⟩
  have hb := hc.2
  have hfill := hf.2
  change built.charge ≤ 50*mass (fun v => (succ v).length) V+
    6*mass (fun v => (pred v).length) V+91*V.length+92 at hb
  change filled.2 = 4*built.suffix.length at hfill
  change built.suffix.length ≤ V.length at hlen
  change built.charge+filled.2+2 ≤ 50*mass (fun v => (succ v).length) V+
    6*mass (fun v => (pred v).length) V+95*V.length+94
  omega

theorem supported (E : α → α → Bool) (r : α) (V selected : List α) (state : State α)
    (hm : Model E r V selected state) : StoredExecutable.Supported state.base.base.base.core.machine.base :=
  ChildrenCore.supported E r V selected state.base hm.core

end DynamicLexBFS.LevelCore
