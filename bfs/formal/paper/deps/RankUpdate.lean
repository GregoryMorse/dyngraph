module
public import RankCore

@[expose] public section

/-! Compose actual inverse-rank writes with the maintained update. -/
namespace DynamicLexBFS.RankUpdate
open Completion IndexedCost RankCore
variable {α : Type} [DecidableEq α]

def update (state : State α) (hs : StoredExecutable.Supported state.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result α :=
  let T := (state.core.globalOrder.position pivot).getD 0
  let changed := OrderUpdate.update state.core hs ins pivot y r succ pred
  let ranked := RankStore.replace state.rank T state.core.globalOrder.count changed.suffix
  ⟨changed.suffix,⟨changed.state,ranked.1⟩,changed.charge+ranked.2+4⟩

theorem update_correct_cost (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α) (hs : StoredExecutable.Supported state.core.machine.base)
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
      (CertificateFootprint.allocated out.state.core.machine.base.certificate).length ≤
        2*(V.length+Size.arcs Enew V)+3 ∧
      out.charge ≤ 50*mass (fun v => (succ v).length) U+2*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+174*U.length+129 := by
  let kept := pre ++ [pivot]
  let U := remaining V kept
  let Enew := Dynamic.update ins E pivot y
  let changed := OrderUpdate.update state.core hs ins pivot y r succ pred
  have hc := OrderUpdate.update_correct_cost ins E r pivot y V pre post state.core hs succ pred hm.core
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  dsimp only at hc
  have ht := GlobalOrder.pivot_position state.core.globalOrder pre post pivot hm.core.globalOrder
  have hcount : state.core.globalOrder.count = kept.length+post.length := by
    simpa only [kept,List.length_append,List.length_cons,List.length_singleton,List.length_nil,
      Nat.zero_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using hm.core.globalOrder.2.2
  have hmRank : RankStore.Model state.rank (kept ++ post) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.rank
  have hRank := RankStore.replace_correct_cost state.rank kept post changed.suffix hmRank
  have hT : pre.length+1 = kept.length := by simp [kept]
  have hOldClosed : Closed E V := by
    intro u hu v huv
    by_cases hv : v = y
    · simpa only [hv] using hy
    · apply hclosed u hu v
      unfold Dynamic.update
      split
      next he => subst u; simpa [Dynamic.changed,hv,Ne.symm hv] using huv
      next => exact huv
  have hOldRoot : RootedOrder E r V (kept ++ post) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.core.rooted
  have hOldLen := OrderCore.suffix_size E r V kept post hr hOldClosed hOldRoot
  have hNewLen := OrderCore.suffix_size Enew r V kept changed.suffix hr hclosed hc.1.rooted
  have hout : update state hs ins pivot y r succ pred =
      ⟨changed.suffix,⟨changed.state,(RankStore.replace state.rank kept.length
        (kept.length+post.length) changed.suffix).1⟩,
        changed.charge+(RankStore.replace state.rank kept.length
          (kept.length+post.length) changed.suffix).2+4⟩ := by
    simp only [update,ht,Option.getD_some,hT,hcount]
    rfl
  simp only [hout]
  refine ⟨⟨hc.1,hRank.1⟩,hc.2.1,?_⟩
  have hcost := hc.2.2
  change changed.charge ≤ 50*mass (fun v => (succ v).length) U+2*mass (fun v => (pred v).length) U+
    16*Size.weight (Size.degree E V) U+170*U.length+123 at hcost
  change post.length ≤ U.length at hOldLen
  change changed.suffix.length ≤ U.length at hNewLen
  change changed.charge+(RankStore.replace state.rank kept.length
    (kept.length+post.length) changed.suffix).2+4 ≤
      50*mass (fun v => (succ v).length) U+2*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+174*U.length+129
  rw [hRank.2]
  omega

end DynamicLexBFS.RankUpdate
