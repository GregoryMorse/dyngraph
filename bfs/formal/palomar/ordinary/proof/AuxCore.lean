module
public import AuxMass

@[expose] public section

/-! Construct actual parent and level stores with the maintained search
core. The graph distance function exists only in the specification; the
program obtains levels from already stored parent levels. -/
namespace DynamicLexBFS.AuxCore
open Completion IndexedCost ActualDistances
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  base : RankCore.State α
  values : AuxFields.State α

structure Model (E : α → α → Bool) (r : α) (V selected : List α) (state : State α) : Prop where
  core : RankCore.Model E r V selected state.base
  values : ∃ d : α → Nat, ShortestOn E r selected d ∧
    AuxFields.Model state.values selected (ParentState.first E r selected) d

structure Result (α : Type) where
  suffix : List α
  state : State α
  charge : Nat

def create (succ pred : α → List α) (r : α) (V : List α) : Result α :=
  let built := RankCore.create succ pred r V
  let filled := AuxRun.run built.state.core.globalOrder.position built.state.rank pred r AuxFields.empty built.suffix
  ⟨built.suffix,⟨built.state,filled.1⟩,built.charge+filled.2+4⟩

theorem create_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    Model E r V (create succ pred r V).suffix (create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 50*mass (fun v => (succ v).length) V+
        6*mass (fun v => (pred v).length) V+81*V.length+88 := by
  let built := RankCore.create succ pred r V
  have hc := RankCore.create_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn
  obtain ⟨d,_,hd,_,_⟩ := rooted_distances E r V built.suffix hr hn hc.1.core.rooted
  have hf := AuxRun.run_correct_cost E r V [] built.suffix AuxFields.empty
    built.state.core.globalOrder.position built.state.rank pred d hr hn hc.1.core.rooted hd
    (AuxFields.empty_model (ParentState.first E r built.suffix) d) hc.1.core.globalOrder.2.1 hc.1.rank hpred
  have hsub : built.suffix ⊆ V := by
    intro v hv
    exact reachable_in E r V hclosed hr v ((hc.1.core.rooted.2.2.1 v).mpr hv)
  have hlen := hc.1.core.rooted.2.1.length_le_of_subset hsub
  have hmass := AuxMass.mass_subset (fun v => (pred v).length) built.suffix V hc.1.core.rooted.2.1 hsub
  refine ⟨⟨hc.1,⟨d,hd,hf.1⟩⟩,?_⟩
  have hbase := hc.2
  have hfill := hf.2
  change built.charge+(AuxRun.run built.state.core.globalOrder.position built.state.rank pred r
    AuxFields.empty built.suffix).2+4 ≤ 50*mass (fun v => (succ v).length) V+
      6*mass (fun v => (pred v).length) V+81*V.length+88
  change built.charge ≤ 50*mass (fun v => (succ v).length) V+
    2*mass (fun v => (pred v).length) V+72*V.length+84 at hbase
  change built.suffix.length ≤ V.length at hlen
  omega

theorem supported (E : α → α → Bool) (r : α) (V selected : List α) (state : State α)
    (hm : Model E r V selected state) : StoredExecutable.Supported state.base.core.machine.base :=
  RankCore.supported E r V selected state.base hm.core

end DynamicLexBFS.AuxCore
