module
public import OrderCore

@[expose] public section

/-! One operational update reads its maintained cut position and input,
executes the stored certificate update, then writes the new global suffix.
There is no supplied position map, suffix/residue enumeration or new order.
Auxiliary graph-search stores and physical/expected costs remain separate. -/
namespace DynamicLexBFS.OrderUpdate
open History Completion CertificateHeap IndexedCost OrderCore
variable {α : Type} [DecidableEq α]

def update (state : State α) (hs : StoredExecutable.Supported state.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result α :=
  let T := (state.globalOrder.position pivot).getD 0
  let gathered := StoredEnumeration.build state.globalOrder state.machine pivot (state.registered+1)
  let changed := StoredExecutable.update state.machine.base state.machine.done T hs gathered.input
    ins pivot y r state.globalOrder.position succ pred state.registered
  let ordered := GlobalOrder.replace state.globalOrder pivot gathered.oldSuffix changed.suffix
  ⟨changed.suffix,⟨changed.state,ordered.1,state.registered⟩,
    gathered.charge+changed.charge+ordered.2+4⟩

theorem update_correct_cost (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α) (hs : StoredExecutable.Supported state.machine.base)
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
      (CertificateFootprint.allocated out.state.machine.base.certificate).length ≤ 2*(V.length+Size.arcs Enew V)+3 ∧
      out.charge ≤ 50*mass (fun v => (succ v).length) U+2*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+170*U.length+123 := by
  let kept := pre ++ [pivot]
  let U := remaining V kept
  let Enew := Dynamic.update ins E pivot y
  let T := pre.length+1
  let gathered := StoredEnumeration.build state.globalOrder state.machine pivot (V.length+1)
  let changed := StoredExecutable.update state.machine.base state.machine.done T hs gathered.input
    ins pivot y r state.globalOrder.position succ pred V.length
  obtain ⟨cells,order,shape,hbase,hstored,hdone⟩ := hm.machine.2
  have henum := StoredEnumeration.build_correct_cost state.globalOrder state.machine pre post pivot
    (run E 1 (pre ++ pivot :: post) (Size.initial r V)) cells order shape (V.length+1)
    hm.globalOrder hm.machine hbase hstored
    (StoredEnumeration.recorded_fuel E r V (pre ++ pivot :: post) (interpret cells shape) hr hstored)
  have ht := GlobalOrder.pivot_position state.globalOrder pre post pivot hm.globalOrder
  have hchange : changed = StoredUpdate.update state.machine.base state.machine.done shape T
      hbase.certificate hbase.footprint gathered.input ins pivot y r state.globalOrder.position succ pred V.length :=
    StoredExecutable.update_eq state.machine.base state.machine.done shape T hbase.certificate hbase.footprint hs
      gathered.input ins pivot y r state.globalOrder.position succ pred V.length
  have hc := StoredUpdate.update_correct_cost ins E r pivot y V pre post gathered.input state.machine.base
    state.machine.done cells order shape state.globalOrder.position succ pred hbase hdone hr hn hy hkeep ha
    hm.rooted hstored henum.2.1 hm.globalOrder.2.1 hsucc hsn hpred hclosed
  have hcost := StoredUpdateBound.core_affected_charge ins E r pivot y V pre post gathered.input state.machine.base
    state.machine.done cells order shape state.globalOrder.position succ pred hbase hdone hr hn hy hkeep ha
    hm.rooted hstored henum.2.1 hm.globalOrder.2.1 hsucc hsn hpred hclosed
  dsimp only at hc hcost
  rw [← hchange] at hc hcost
  have hroot : RootedOrder Enew r V (kept ++ changed.suffix) := hc.1
  obtain ⟨newCells,newOrder,newShape,hnew,hreplay,_,hsize⟩ := hc.2.2.2.1
  have hmodel := LeafModel.reference changed.state (kept ++ changed.suffix) _
    (run Enew 1 (kept ++ changed.suffix) (Size.initial r V)) newCells newOrder newShape hc.2.2.1 hnew hreplay
  have hglobal := GlobalOrder.replace_correct_cost state.globalOrder pre post changed.suffix pivot hm.globalOrder
    (by simpa only [kept,List.append_assoc,List.singleton_append] using hroot.2.1)
  have hout : update state hs ins pivot y r succ pred =
      ⟨changed.suffix,⟨changed.state,(GlobalOrder.replace state.globalOrder pivot post changed.suffix).1,state.registered⟩,
        gathered.charge+changed.charge+(GlobalOrder.replace state.globalOrder pivot post changed.suffix).2+4⟩ := by
    simp only [update,ht,Option.getD_some,hm.registered,henum.1]
    rfl
  simp only [hout]
  refine ⟨⟨hroot,hmodel,?_,hm.registered⟩,hsize,?_⟩
  · simpa only [kept,List.append_assoc,List.singleton_append] using hglobal.1
  · have hv : Execution.Valid E r [] 1 (kept ++ post) (Size.initial r V) := by
      simpa only [kept,List.append_assoc,List.singleton_append] using hm.rooted.2.2.2
    have he : Equiv (interpret cells shape) (run E 1 (kept ++ post) (Size.initial r V)) := by
      simpa only [kept,List.append_assoc,List.singleton_append] using hstored
    have hinput := OrderCore.input_size E r V kept post state.machine.base cells order shape hbase hr hn
      (by simp [kept]) hv he
    have hlen : gathered.input.length = U.length := by rw [henum.2.1]; exact hinput
    have hold : post.length ≤ U.length := by
      change post.length ≤ (remaining V kept).length
      have h := hinput
      simp only [List.length_append] at h
      omega
    have hnewLength := OrderCore.suffix_size Enew r V kept changed.suffix hr hclosed hroot
    have hgather := henum.2.2
    change gathered.charge ≤ 9*gathered.input.length+9 at hgather
    rw [hlen] at hgather
    have hglobalCharge := hglobal.2
    change changed.charge ≤ 50*mass (fun v => (succ v).length) U+2*mass (fun v => (pred v).length) U+
      16*Size.weight (Size.degree E V) U+151*U.length+102 at hcost
    change gathered.charge+changed.charge+(GlobalOrder.replace state.globalOrder pivot post changed.suffix).2+4 ≤
      50*mass (fun v => (succ v).length) U+2*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+170*U.length+123
    change changed.suffix.length ≤ U.length at hnewLength
    omega

end DynamicLexBFS.OrderUpdate
