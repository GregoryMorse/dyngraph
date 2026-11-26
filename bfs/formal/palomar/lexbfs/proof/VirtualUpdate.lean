module
public import VirtualCore

@[expose] public section

/-! Compose the maintained certificate/order procedure with selective
concrete tree edits. The changed head is prepared before index replacement;
the computed suffix and new index feed the subsequent tree completion.
This procedure preserves existing child occurrences whenever no edit is
needed and does not rebuild all suffix child lists. -/
namespace DynamicLexBFS.VirtualUpdate
open Completion IndexedCost ActualDistances VirtualCore
variable {α : Type} [DecidableEq α]

def update (state : State α) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result α :=
  let T := (state.base.core.globalOrder.position pivot).getD 0
  let head := VirtualHeadProgram.run ins r state.base.core.globalOrder.position state.tree pivot y pred
  let gathered := GlobalOrder.suffix state.base.core.globalOrder pivot
  let changed := RankUpdate.update state.base hs ins pivot y r succ pred
  let fields := VirtualSelectiveFields.complete r T head succ changed.state.core.globalOrder.position
    changed.suffix gathered.1
  ⟨changed.suffix,⟨changed.state,fields.1⟩,gathered.2+changed.charge+fields.2+4⟩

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
      out.charge ≤ 97*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+212*U.length+184 := by
  let kept := pre ++ [pivot]
  let U := remaining V kept
  let Enew := Dynamic.update ins E pivot y
  let changed := RankUpdate.update state.base hs ins pivot y r succ pred
  let fields := VirtualSelectiveFields.finish ins r (project r state) state.tree pivot y succ pred
    changed.state.core.globalOrder.position changed.suffix post
  have hc := RankUpdate.update_correct_cost ins E r pivot y V pre post state.base hs succ pred hm.core.core
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hnew : RootedOrder Enew r V (kept ++ changed.suffix) := hc.1.core.rooted
  obtain ⟨d,_,hd,_,_⟩ := rooted_distances Enew r V (kept ++ changed.suffix) hr hn hnew
  have hf := VirtualSelectiveFields.correct_cost ins E r pivot y V pre post changed.suffix
    (project r state) state.tree succ pred changed.state.core.globalOrder.position d hm.core hm.tree rfl
    hr hn hkeep ha hnew hd hc.1.core.globalOrder.2.1 hsucc (hpred y)
  have hg := GlobalOrder.suffix_correct_cost state.base.core.globalOrder pre post pivot hm.core.core.core.globalOrder
  have hout : update state hs ins pivot y r succ pred =
      ⟨changed.suffix,⟨changed.state,fields.1⟩,3*post.length+1+changed.charge+fields.2+4⟩ := by
    simp only [update,hg.1,hg.2]
    rfl
  rw [hout]
  refine ⟨⟨⟨hc.1,⟨d,hd,hf.2.1⟩⟩,hf.1⟩,hc.2.1,?_⟩
  have hOldClosed : Closed E V := by
    intro u hu v huv
    by_cases hv : v = y
    · simpa only [hv] using hy
    · apply hclosed u hu v
      unfold Dynamic.update
      split
      next he => subst u; simpa [Dynamic.changed,hv,Ne.symm hv] using huv
      next => exact huv
  have hold : RootedOrder E r V (kept ++ post) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.core.core.core.rooted
  have hOldLen := OrderCore.suffix_size E r V kept post hr hOldClosed hold
  have hNewLen := OrderCore.suffix_size Enew r V kept changed.suffix hr hclosed hnew
  have hSub := AuxMass.suffix_subset Enew r V kept changed.suffix hr hclosed hnew
  have hMass := AuxMass.mass_subset (fun v => (succ v).length) changed.suffix U
    (List.nodup_append.mp hnew.2.1).2.1 hSub
  have hyU : y ∈ U := (mem_remaining V kept y).mpr ⟨hy,hkeep⟩
  have hyMass : (pred y).length ≤ mass (fun v => (pred v).length) U := by
    have hh := AuxMass.mass_subset (fun v => (pred v).length) [y] U (by simp)
      (by intro v hv; have he : v = y := List.mem_singleton.mp hv; simpa only [he] using hyU)
    simpa only [mass,Nat.add_zero] using hh
  have hbase := hc.2.2
  have hfield := hf.2.2.2
  change changed.charge ≤ 50*mass (fun v => (succ v).length) U+2*mass (fun v => (pred v).length) U+
    16*Size.weight (Size.degree E V) U+174*U.length+129 at hbase
  change fields.2 ≤ 47*mass (fun v => (succ v).length) changed.suffix+10*(pred y).length+
    2*changed.suffix.length+33*post.length+50 at hfield
  change post.length ≤ U.length at hOldLen
  change changed.suffix.length ≤ U.length at hNewLen
  change 3*post.length+1+changed.charge+fields.2+4 ≤
    97*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
      16*Size.weight (Size.degree E V) U+212*U.length+184
  omega

end DynamicLexBFS.VirtualUpdate
