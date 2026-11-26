import ChildrenCore
import SelectiveUpdate

/-! Compose selective parent/level fields with the established canonical
child-list heap. This wrapper still detaches and reattaches suffix child
links; Python's preserved sibling order and dummy-root links require the
separate selective child representation. -/
namespace DynamicLexBFS.SelectiveChildrenUpdate
open Completion IndexedCost ChildrenCore
variable {α : Type} [DecidableEq α]

def update (state : State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result α :=
  let gathered := GlobalOrder.suffix state.base.base.core.globalOrder pivot
  let detached := ChildrenRun.detach state.base.values.parent state.children gathered.1
  let changed := SelectiveUpdate.update state.base hs ins pivot y r succ pred
  let filled := ChildrenRun.attach changed.state.values.parent detached.1 changed.suffix
  ⟨changed.suffix,⟨changed.state,filled.1⟩,gathered.2+detached.2+changed.charge+filled.2+4⟩

theorem update_correct_cost (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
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
      (CertificateFootprint.allocated out.state.base.base.core.machine.base.certificate).length ≤
        2*(V.length+Size.arcs Enew V)+3 ∧
      out.charge ≤ 67*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+201*U.length+155 := by
  let kept := pre ++ [pivot]
  let U := remaining V kept
  let Enew := Dynamic.update ins E pivot y
  let detached := ChildrenRun.detach state.base.values.parent state.children post
  let changed := SelectiveUpdate.update state.base hs ins pivot y r succ pred
  let filled := ChildrenRun.attach changed.state.values.parent detached.1 changed.suffix
  have hc := SelectiveUpdate.update_correct_cost ins E r pivot y V pre post state.base hs succ pred hm.core
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hnew : RootedOrder Enew r V (kept ++ changed.suffix) := hc.1.core.core.rooted
  have hold : AuxCore.Model E r V (kept ++ post) state.base := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.core
  have hchildren : ChildrenLists.Model state.children state.base.values.parent (kept ++ post) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.children
  have hd := ChildrenRun.detach_correct_cost state.children state.base.values.parent kept post hchildren
  have hparents := ChildrenBridge.retained_parents ins E r pivot y V kept post changed.suffix
    state.base changed.state hold hc.1 hkeep
  have hready := ChildrenLists.transport detached.1 state.base.values.parent changed.state.values.parent kept
    hd.1 hparents
  have hf := ChildrenRun.attach_correct_cost detached.1 changed.state.values.parent kept changed.suffix
    hready hnew.2.1
  have hg := GlobalOrder.suffix_correct_cost state.base.base.core.globalOrder pre post pivot
    hm.core.core.core.globalOrder
  have hout : update state hs ins pivot y r succ pred =
      ⟨changed.suffix,⟨changed.state,filled.1⟩,
        3*post.length+1+detached.2+changed.charge+filled.2+4⟩ := by
    simp only [update,hg.1,hg.2]
    rfl
  simp only [hout]
  refine ⟨⟨hc.1,hf.1⟩,hc.2.1,?_⟩
  have hOldClosed : Closed E V := by
    intro u hu v huv
    by_cases hv : v = y
    · simpa only [hv] using hy
    · apply hclosed u hu v
      unfold Dynamic.update
      split
      next he => subst u; simpa [Dynamic.changed,hv,Ne.symm hv] using huv
      next => exact huv
  have hOldLen := OrderCore.suffix_size E r V kept post hr hOldClosed hold.core.core.rooted
  have hNewLen := OrderCore.suffix_size Enew r V kept changed.suffix hr hclosed hnew
  have hbase := hc.2.2
  have hdetach := hd.2
  have hfill := hf.2
  change changed.charge ≤ 67*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
    16*Size.weight (Size.degree E V) U+185*U.length+150 at hbase
  change detached.2 ≤ 6*post.length at hdetach
  change filled.2 ≤ 7*changed.suffix.length at hfill
  change post.length ≤ U.length at hOldLen
  change changed.suffix.length ≤ U.length at hNewLen
  change 3*post.length+1+detached.2+changed.charge+filled.2+4 ≤
    67*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
      16*Size.weight (Size.degree E V) U+201*U.length+155
  omega

end DynamicLexBFS.SelectiveChildrenUpdate
