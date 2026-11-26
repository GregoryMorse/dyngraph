module
public import LevelCore

@[expose] public section

/-! Replace level endpoints using only the old and computed new suffixes.
Actual stored levels provide the keys; the cut position is read from the
maintained order index. Prefix values are transported by proved equality. -/
namespace DynamicLexBFS.LevelUpdate
open Completion IndexedCost LevelCore
variable {α : Type} [DecidableEq α]

def update (state : State α) (hs : StoredExecutable.Supported state.base.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result α :=
  let T := (state.base.base.base.core.globalOrder.position pivot).getD 0
  let gathered := GlobalOrder.suffix state.base.base.base.core.globalOrder pivot
  let trimmed := LevelStore.trim (LevelValues.level state.base.base) state.bounds pivot T gathered.1
  let changed := ChildrenUpdate.update state.base hs ins pivot y r succ pred
  let filled := LevelRun.fill (LevelValues.level changed.state.base) trimmed.1 (T+1) changed.suffix
  ⟨changed.suffix,⟨changed.state,filled.1⟩,gathered.2+trimmed.2+changed.charge+filled.2+5⟩

theorem update_correct_cost (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α) (hs : StoredExecutable.Supported state.base.base.base.core.machine.base)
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
      (CertificateFootprint.allocated out.state.base.base.base.core.machine.base.certificate).length ≤
        2*(V.length+Size.arcs Enew V)+3 ∧
      out.charge ≤ 50*mass (fun v => (succ v).length) U+6*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+215*U.length+150 := by
  let kept := pre ++ [pivot]
  let U := remaining V kept
  let Enew := Dynamic.update ins E pivot y
  let trimmed := LevelStore.trim (LevelValues.level state.base.base) state.bounds pivot (pre.length+1) post
  let changed := ChildrenUpdate.update state.base hs ins pivot y r succ pred
  let filled := LevelRun.fill (LevelValues.level changed.state.base) trimmed.1 (kept.length+1) changed.suffix
  have hc := ChildrenUpdate.update_correct_cost ins E r pivot y V pre post state.base hs succ pred hm.core
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hnew : RootedOrder Enew r V (kept ++ changed.suffix) := hc.1.core.core.core.rooted
  have hold : AuxCore.Model E r V (kept ++ post) state.base.base := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.core.core
  have hb : LevelStore.Model state.bounds
      ((pre.map (LevelValues.level state.base.base) ++ [LevelValues.level state.base.base pivot]) ++
        post.map (LevelValues.level state.base.base)) := by
    simpa only [List.map_append,List.map_cons,List.append_assoc,List.singleton_append] using hm.bounds
  have hpre : ∀ j ∈ pre.map (LevelValues.level state.base.base), j ≤ LevelValues.level state.base.base pivot := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    exact LevelValues.prefix_le_pivot E r pivot V pre post state.base.base hm.core.core hr hn v hv
  have ht := LevelStore.trim_model (LevelValues.level state.base.base) state.bounds pivot
    (pre.map (LevelValues.level state.base.base)) post hb hpre
    (LevelValues.pivot_le_tail E r pivot V pre post state.base.base hm.core.core hr hn)
  have htrim : LevelStore.Model trimmed.1 (kept.map (LevelValues.level state.base.base)) := by
    simpa only [kept,List.map_append,List.map_cons,List.map_nil,List.length_map] using ht.1
  have hlevels := LevelValues.retained ins E r pivot y V kept post changed.suffix
    state.base.base changed.state.base hold hc.1.core hkeep hr hn
  have hlabels : kept.map (LevelValues.level state.base.base) = kept.map (LevelValues.level changed.state.base) :=
    List.map_congr_left hlevels
  have hready : LevelStore.Model trimmed.1 (kept.map (LevelValues.level changed.state.base)) := by
    rw [← hlabels]
    exact htrim
  have hf := LevelRun.fill_correct_cost Enew r V kept changed.suffix changed.state.base trimmed.1
    hc.1.core hr hn hready
  have hg := GlobalOrder.suffix_correct_cost state.base.base.base.core.globalOrder pre post pivot
    hm.core.core.core.core.globalOrder
  have hp := GlobalOrder.pivot_position state.base.base.base.core.globalOrder pre post pivot
    hm.core.core.core.core.globalOrder
  have hout : update state hs ins pivot y r succ pred =
      ⟨changed.suffix,⟨changed.state,filled.1⟩,
        3*post.length+1+trimmed.2+changed.charge+filled.2+5⟩ := by
    simp only [update,hg.1,hg.2,hp,Option.getD_some,filled,trimmed,changed,kept,
      List.length_append,List.length_singleton]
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
  have htrimCost := ht.2
  have hfill := hf.2
  change changed.charge ≤ 50*mass (fun v => (succ v).length) U+6*mass (fun v => (pred v).length) U+
    16*Size.weight (Size.degree E V) U+205*U.length+139 at hbase
  simp only [List.length_map] at htrimCost
  change trimmed.2 = 3*post.length+5 at htrimCost
  change filled.2 = 4*changed.suffix.length at hfill
  change post.length ≤ U.length at hOldLen
  change changed.suffix.length ≤ U.length at hNewLen
  change 3*post.length+1+trimmed.2+changed.charge+filled.2+5 ≤
    50*mass (fun v => (succ v).length) U+6*mass (fun v => (pred v).length) U+
      16*Size.weight (Size.degree E V) U+215*U.length+150
  omega

end DynamicLexBFS.LevelUpdate
