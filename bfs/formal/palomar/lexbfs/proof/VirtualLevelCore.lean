module
public import VirtualInit
public import BoundaryResume

@[expose] public section

/-! The concrete virtual-root tree and maintained search core, with the
raw boundary array emitted by the static search. The level read is a view
of the concrete tree's stored level field. -/
namespace DynamicLexBFS.VirtualLevelCore
open Completion IndexedCost
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  base : VirtualCore.State α
  bounds : BoundaryArray.State

structure Model (E : α → α → Bool) (r : α) (V selected : List α) (state : State α) : Prop where
  core : VirtualCore.Model E r V selected state.base
  bounds : BoundaryArray.Model state.bounds
    (BoundaryTrace.build r (LevelValues.level (VirtualCore.project r state.base)) selected)

structure Result (α : Type) where
  suffix : List α
  state : State α
  charge : Nat

def create (succ pred : α → List α) (r : α) (V : List α) : Result α :=
  let built := VirtualInit.create succ pred r V
  let filled := BoundaryResume.create r (LevelValues.level (VirtualCore.project r built.state)) built.suffix
  ⟨built.suffix,⟨built.state,filled.1⟩,built.charge+filled.2+2⟩

theorem create_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    Model E r V (create succ pred r V).suffix (create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 89*mass (fun v => (succ v).length) V+
        2*mass (fun v => (pred v).length) V+86*V.length+108 := by
  let built := VirtualInit.create succ pred r V
  let filled := BoundaryResume.create r (LevelValues.level (VirtualCore.project r built.state)) built.suffix
  have hc := VirtualInit.create_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn
  have hf := BoundaryResume.create_correct_cost r (LevelValues.level (VirtualCore.project r built.state)) built.suffix
    hc.1.core.core.core.rooted.1
  have hsub : built.suffix ⊆ V := by
    intro v hv
    exact reachable_in E r V hclosed hr v ((hc.1.core.core.core.rooted.2.2.1 v).mpr hv)
  have hlen := hc.1.core.core.core.rooted.2.1.length_le_of_subset hsub
  refine ⟨⟨hc.1,hf.1⟩,?_⟩
  have hb := hc.2
  have hfill := hf.2
  change built.charge ≤ 89*mass (fun v => (succ v).length) V+
    2*mass (fun v => (pred v).length) V+73*V.length+98 at hb
  change filled.2 ≤ 13*built.suffix.length+8 at hfill
  change built.suffix.length ≤ V.length at hlen
  change built.charge+filled.2+2 ≤ _
  omega

theorem supported (E : α → α → Bool) (r : α) (V selected : List α) (state : State α)
    (hm : Model E r V selected state) : StoredExecutable.Supported state.base.base.core.machine.base :=
  VirtualCore.supported E r V selected state.base hm.core

end DynamicLexBFS.VirtualLevelCore
