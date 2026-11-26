module
public import ChildrenBridge

@[expose] public section

/-! Construct child lists together with the maintained order, certificate,
parents and levels. All edits use stable vertex-labelled addresses. -/
namespace DynamicLexBFS.ChildrenCore
open Completion IndexedCost
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  base : AuxCore.State α
  children : ChildrenLists.Store α

structure Model (E : α → α → Bool) (r : α) (V selected : List α) (state : State α) : Prop where
  core : AuxCore.Model E r V selected state.base
  children : ChildrenLists.Model state.children state.base.values.parent selected

structure Result (α : Type) where
  suffix : List α
  state : State α
  charge : Nat

def create (succ pred : α → List α) (r : α) (V : List α) : Result α :=
  let built := AuxCore.create succ pred r V
  let seeded := ChildrenInit.create V
  let filled := ChildrenRun.attach built.state.values.parent seeded.1 built.suffix
  ⟨built.suffix,⟨built.state,filled.1⟩,built.charge+seeded.2+filled.2+2⟩

theorem create_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    Model E r V (create succ pred r V).suffix (create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 50*mass (fun v => (succ v).length) V+
        6*mass (fun v => (pred v).length) V+91*V.length+92 := by
  let built := AuxCore.create succ pred r V
  let seeded := ChildrenInit.create (α := α) V
  let filled := ChildrenRun.attach built.state.values.parent seeded.1 built.suffix
  have hc := AuxCore.create_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn
  have hi := ChildrenInit.create_correct_cost built.state.values.parent V
  have hf := ChildrenRun.attach_correct_cost seeded.1 built.state.values.parent [] built.suffix hi.1
    hc.1.core.core.rooted.2.1
  have hsub : built.suffix ⊆ V := by
    intro v hv
    exact reachable_in E r V hclosed hr v ((hc.1.core.core.rooted.2.2.1 v).mpr hv)
  have hlen := hc.1.core.core.rooted.2.1.length_le_of_subset hsub
  refine ⟨⟨hc.1,hf.1⟩,?_⟩
  have hb := hc.2
  have hs := hi.2
  have ha := hf.2
  change built.charge ≤ 50*mass (fun v => (succ v).length) V+
    6*mass (fun v => (pred v).length) V+81*V.length+88 at hb
  change seeded.2 = 3*V.length+2 at hs
  change filled.2 ≤ 7*built.suffix.length at ha
  change built.suffix.length ≤ V.length at hlen
  change built.charge+seeded.2+filled.2+2 ≤ 50*mass (fun v => (succ v).length) V+
    6*mass (fun v => (pred v).length) V+91*V.length+92
  omega

theorem supported (E : α → α → Bool) (r : α) (V selected : List α) (state : State α)
    (hm : Model E r V selected state) : StoredExecutable.Supported state.base.base.core.machine.base :=
  AuxCore.supported E r V selected state.base hm.core

end DynamicLexBFS.ChildrenCore
