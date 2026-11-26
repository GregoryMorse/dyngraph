import BoundaryResume
import ChildrenUpdate

/-! Construct the boundary array emitted by the static Python search:
the initial root entry and completed non-root level endpoints. The final
open level does not contribute an endpoint. -/
namespace DynamicLexBFS.RawLevelCore
open Completion IndexedCost
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  base : ChildrenCore.State α
  bounds : BoundaryArray.State

structure Model (E : α → α → Bool) (r : α) (V selected : List α) (state : State α) : Prop where
  core : ChildrenCore.Model E r V selected state.base
  bounds : BoundaryArray.Model state.bounds
    (BoundaryTrace.build r (LevelValues.level state.base.base) selected)

structure Result (α : Type) where
  suffix : List α
  state : State α
  charge : Nat

def create (succ pred : α → List α) (r : α) (V : List α) : Result α :=
  let built := ChildrenCore.create succ pred r V
  let filled := BoundaryResume.create r (LevelValues.level built.state.base) built.suffix
  ⟨built.suffix,⟨built.state,filled.1⟩,built.charge+filled.2+2⟩

theorem create_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    Model E r V (create succ pred r V).suffix (create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 50*mass (fun v => (succ v).length) V+
        6*mass (fun v => (pred v).length) V+104*V.length+102 := by
  let built := ChildrenCore.create succ pred r V
  let filled := BoundaryResume.create r (LevelValues.level built.state.base) built.suffix
  have hc := ChildrenCore.create_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn
  have hf := BoundaryResume.create_correct_cost r (LevelValues.level built.state.base) built.suffix
    hc.1.core.core.core.rooted.1
  have hsub : built.suffix ⊆ V := by
    intro v hv
    exact reachable_in E r V hclosed hr v ((hc.1.core.core.core.rooted.2.2.1 v).mpr hv)
  have hlen := hc.1.core.core.core.rooted.2.1.length_le_of_subset hsub
  refine ⟨⟨hc.1,hf.1⟩,?_⟩
  have hb := hc.2
  have hfill := hf.2
  change built.charge ≤ 50*mass (fun v => (succ v).length) V+
    6*mass (fun v => (pred v).length) V+91*V.length+92 at hb
  change filled.2 ≤ 13*built.suffix.length+8 at hfill
  change built.suffix.length ≤ V.length at hlen
  change built.charge+filled.2+2 ≤ 50*mass (fun v => (succ v).length) V+
    6*mass (fun v => (pred v).length) V+104*V.length+102
  omega

theorem supported (E : α → α → Bool) (r : α) (V selected : List α) (state : State α)
    (hm : Model E r V selected state) : StoredExecutable.Supported state.base.base.base.core.machine.base :=
  ChildrenCore.supported E r V selected state.base hm.core

end DynamicLexBFS.RawLevelCore
