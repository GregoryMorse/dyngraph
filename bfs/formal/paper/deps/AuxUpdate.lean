module
public import AuxCore

@[expose] public section

/-! One update clears actual old-suffix parent/level fields, executes the
maintained order/history update and fills those fields on its computed new
suffix. Retained values are justified by prefix parent/distance equality. -/
namespace DynamicLexBFS.AuxUpdate
open Completion IndexedCost ActualDistances AuxCore
variable {α : Type} [DecidableEq α]

def update (state : State α) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result α :=
  let gathered := GlobalOrder.suffix state.base.core.globalOrder pivot
  let cleared := AuxFields.clear state.values gathered.1
  let changed := RankUpdate.update state.base hs ins pivot y r succ pred
  let filled := AuxRun.run changed.state.core.globalOrder.position changed.state.rank pred r cleared.1 changed.suffix
  ⟨changed.suffix,⟨changed.state,filled.1⟩,gathered.2+cleared.2+changed.charge+filled.2+4⟩

theorem update_correct_cost (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (succ pred : α → List α) (hm : Model E r V (pre ++ pivot :: post) state)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hclosed : Closed (Dynamic.update ins E pivot y) V) :
    let kept := pre ++ [pivot]
    let U := remaining V kept
    let Enew := Dynamic.update ins E pivot y
    let out := update state hs ins pivot y r succ pred
    Model Enew r V (kept ++ out.suffix) out.state ∧
      (CertificateFootprint.allocated out.state.base.core.machine.base.certificate).length ≤
        2*(V.length+Size.arcs Enew V)+3 ∧
      out.charge ≤ 50*mass (fun v => (succ v).length) U+6*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+189*U.length+134 := by
  let kept := pre ++ [pivot]
  let U := remaining V kept
  let Enew := Dynamic.update ins E pivot y
  let changed := RankUpdate.update state.base hs ins pivot y r succ pred
  let cleared := AuxFields.clear state.values post
  let filled := AuxRun.run changed.state.core.globalOrder.position changed.state.rank pred r cleared.1 changed.suffix
  have hc := RankUpdate.update_correct_cost ins E r pivot y V pre post state.base hs succ pred hm.core
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hnew : RootedOrder Enew r V (kept ++ changed.suffix) := hc.1.core.rooted
  have hold : RootedOrder E r V (kept ++ post) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.core.core.rooted
  obtain ⟨oldLevel,hOldLevel,hOldFields⟩ := hm.values
  have hretained := RankPrefix.update_retains_prefix ins E r pivot y V pre post state.base hs succ pred hm.core
    hr hn hy hkeep ha hsucc hsn hpred hclosed oldLevel hOldLevel
  obtain ⟨newLevel,hNewLevel,hParents,hLevels⟩ := hretained
  have hFields : AuxFields.Model state.values (kept ++ post) (ParentState.first E r (kept ++ post)) oldLevel := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hOldFields
  have hclear := AuxFields.clear_suffix state.values kept post (ParentState.first E r (kept ++ post)) oldLevel
    hFields hold.2.1
  have hready := AuxFields.transport cleared.1 kept (ParentState.first E r (kept ++ post))
    (ParentState.first Enew r (kept ++ changed.suffix)) oldLevel newLevel hclear hParents hLevels
  have hf := AuxRun.run_correct_cost Enew r V kept changed.suffix cleared.1
    changed.state.core.globalOrder.position changed.state.rank pred newLevel hr hn hnew hNewLevel hready
    hc.1.core.globalOrder.2.1 hc.1.rank hpred
  have hg := GlobalOrder.suffix_correct_cost state.base.core.globalOrder pre post pivot hm.core.core.globalOrder
  have hout : update state hs ins pivot y r succ pred =
      ⟨changed.suffix,⟨changed.state,filled.1⟩,
        3*post.length+1+cleared.2+changed.charge+filled.2+4⟩ := by
    simp only [update,hg.1,hg.2]
    rfl
  simp only [hout]
  refine ⟨⟨hc.1,⟨newLevel,hNewLevel,hf.1⟩⟩,hc.2.1,?_⟩
  have hOldClosed : Closed E V := by
    intro u hu v huv
    by_cases hv : v = y
    · simpa only [hv] using hy
    · apply hclosed u hu v
      unfold Dynamic.update
      split
      next he => subst u; simpa [Dynamic.changed,hv,Ne.symm hv] using huv
      next => exact huv
  have hOldLen := OrderCore.suffix_size E r V kept post hr hOldClosed hold
  have hNewLen := OrderCore.suffix_size Enew r V kept changed.suffix hr hclosed hnew
  have hSub := AuxMass.suffix_subset Enew r V kept changed.suffix hr hclosed hnew
  have hMass := AuxMass.mass_subset (fun v => (pred v).length) changed.suffix U
    (List.nodup_append.mp hnew.2.1).2.1 hSub
  have hbase := hc.2.2
  have hfill := hf.2
  have hclearCost := AuxFields.clear_charge state.values post
  change cleared.2 = 3*post.length at hclearCost
  change changed.charge ≤ 50*mass (fun v => (succ v).length) U+2*mass (fun v => (pred v).length) U+
    16*Size.weight (Size.degree E V) U+174*U.length+129 at hbase
  change filled.2 ≤ 4*mass (fun v => (pred v).length) changed.suffix+9*changed.suffix.length at hfill
  change post.length ≤ U.length at hOldLen
  change changed.suffix.length ≤ U.length at hNewLen
  change 3*post.length+1+cleared.2+changed.charge+filled.2+4 ≤
    50*mass (fun v => (succ v).length) U+6*mass (fun v => (pred v).length) U+
      16*Size.weight (Size.degree E V) U+189*U.length+134
  omega

end DynamicLexBFS.AuxUpdate
