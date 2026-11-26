module
public import CircularInit
public import VirtualLevelCore

@[expose] public section

/-! Initial search, indexed circular tree and actual boundary array share
one state. Boundary construction reads the newly computed level field. -/
namespace DynamicLexBFS.CircularLevelCore
open Completion IndexedCost
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  base : CircularCore.State α
  bounds : BoundaryArray.State

structure Related (r : α) (state : State α) (reference : VirtualLevelCore.State α) : Prop where
  base : CircularCore.Related r state.base reference.base
  bounds : state.bounds = reference.bounds

structure Model (E : α → α → Bool) (r : α) (V selected : List α) (state : State α) : Prop where
  core : CircularCore.Model E r V selected state.base
  bounds : BoundaryArray.Model state.bounds
    (BoundaryTrace.build r (LevelValues.level (CircularCore.project r state.base)) selected)

structure Result (α : Type) where
  suffix : List α
  state : State α
  charge : Nat

def create (succ pred : α → List α) (r : α) (V : List α) : Result α :=
  let built := CircularInit.create succ pred r V
  let filled := BoundaryResume.create r (LevelValues.level (CircularCore.project r built.state)) built.suffix
  ⟨built.suffix,⟨built.state,filled.1⟩,built.charge+filled.2+2⟩

theorem related_model (E : α → α → Bool) (r : α) (V order : List α)
    (state : State α) (reference : VirtualLevelCore.State α)
    (hr : Related r state reference) (hm : VirtualLevelCore.Model E r V order reference) : Model E r V order state := by
  refine ⟨CircularCore.related_model E r V order state.base reference.base hr.base hm.core,?_⟩
  rw [hr.bounds,CircularCore.project_eq r state.base reference.base hr.base]
  exact hm.bounds

theorem refines (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    (create succ pred r V).suffix = (VirtualLevelCore.create succ pred r V).suffix ∧
      Related r (create succ pred r V).state (VirtualLevelCore.create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 4*(VirtualLevelCore.create succ pred r V).charge := by
  let built := CircularInit.create succ pred r V
  let oldBuilt := VirtualInit.create succ pred r V
  let filled := BoundaryResume.create r (LevelValues.level (CircularCore.project r built.state)) built.suffix
  let oldFilled := BoundaryResume.create r (LevelValues.level (VirtualCore.project r oldBuilt.state)) oldBuilt.suffix
  have hc := CircularInit.refines E succ pred r V hsucc hsn hpred hclosed hr hn
  have hfill : filled = oldFilled := by
    dsimp only [filled,oldFilled]
    rw [CircularCore.project_eq r built.state oldBuilt.state hc.2.1,hc.1]
  refine ⟨hc.1,⟨hc.2.1,congrArg Prod.fst hfill⟩,?_⟩
  change built.charge+filled.2+2 ≤ 4*(oldBuilt.charge+oldFilled.2+2)
  rw [hfill]
  have hb : built.charge ≤ 4*oldBuilt.charge := hc.2.2
  omega

theorem create_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    Model E r V (create succ pred r V).suffix (create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 4*(89*mass (fun v => (succ v).length) V+
        2*mass (fun v => (pred v).length) V+86*V.length+108) := by
  have hc := refines E succ pred r V hsucc hsn hpred hclosed hr hn
  have hv := VirtualLevelCore.create_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn
  refine ⟨?_,Nat.le_trans hc.2.2 (Nat.mul_le_mul_left 4 hv.2)⟩
  rw [hc.1]
  exact related_model E r V _ _ _ hc.2.1 hv.1

end DynamicLexBFS.CircularLevelCore
