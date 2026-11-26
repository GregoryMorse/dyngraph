module
public import PaperActiveGraph
public import PaperCachedRepair

@[expose] public section

/-! Cost the SAME ascend-before-update, new-heap right descent and local
cache normalization around the complete active graph client. Saved handles,
new cache validity and walk bounds come from the old graph model. -/
namespace DynamicLexBFS.PaperActiveCache
open PaperVerifierMeter CertificateHeap Completion IndexedCost
variable {α : Type} [DecidableEq α]

def ascend (heap : Heap α) (T : Nat) : Nat → Nat → Result Nat
  | 0,i => ⟨i,64,0⟩
  | fuel+1,i => match heap i with
    | none => ⟨i,64,1⟩
    | some node => if T≤node.born then
        let tail := ascend heap T fuel node.parent
        ⟨tail.value,tail.words+64,tail.requests+1⟩
      else ⟨i,64,1⟩

omit [DecidableEq α] in
theorem ascend_refines (heap : Heap α) (T fuel i : Nat) :
    (ascend heap T fuel i).value=(PaperCacheAscent.ascend heap T fuel i).node ∧
    units (ascend heap T fuel i) ≤ 128*(PaperCacheAscent.ascend heap T fuel i).charge+64 ∧
    (ascend heap T fuel i).requests=(PaperCacheAscent.ascend heap T fuel i).reads := by
  induction fuel generalizing i with
  | zero => exact ⟨rfl,by change 64 ≤ 192; decide,rfl⟩
  | succ fuel ih =>
    cases hn : heap i with
    | none => exact ⟨by simp only [ascend,PaperCacheAscent.ascend,hn],
        by simp only [ascend,PaperCacheAscent.ascend,hn,units]; omega,
        by simp only [ascend,PaperCacheAscent.ascend,hn]⟩
    | some node =>
      by_cases hb : T≤node.born
      · have ht := ih node.parent
        refine ⟨by simp only [ascend,PaperCacheAscent.ascend,hn,ite_eq_left hb,ht.1],?_,?_⟩
        · simp only [ascend,PaperCacheAscent.ascend,hn,ite_eq_left hb,units]
          simp only [units] at ht
          omega
        · simp only [ascend,PaperCacheAscent.ascend,hn,ite_eq_left hb,ht.2.2]
      · exact ⟨by simp only [ascend,PaperCacheAscent.ascend,hn,ite_eq_right hb],
          by simp only [ascend,PaperCacheAscent.ascend,hn,ite_eq_right hb,units]; omega,
          by simp only [ascend,PaperCacheAscent.ascend,hn,ite_eq_right hb]⟩

def descend (heap : Heap α) : Nat → Nat → Result Nat
  | 0,i => ⟨i,64,0⟩
  | fuel+1,i => match heap i with
    | some ⟨_,_,.branch _ _ _ right⟩ =>
      let tail := descend heap fuel right
      ⟨tail.value,tail.words+64,tail.requests+1⟩
    | _ => ⟨i,64,1⟩

omit [DecidableEq α] in
theorem descend_refines (heap : Heap α) (fuel i : Nat) :
    (descend heap fuel i).value=(PaperCacheWalk.descend heap fuel i).node ∧
    units (descend heap fuel i) ≤ 128*(PaperCacheWalk.descend heap fuel i).charge+64 ∧
    (descend heap fuel i).requests=(PaperCacheWalk.descend heap fuel i).reads := by
  induction fuel generalizing i with
  | zero => exact ⟨rfl,by change 64 ≤ 192; decide,rfl⟩
  | succ fuel ih =>
    cases hn : heap i with
    | none => exact ⟨by simp only [descend,PaperCacheWalk.descend,hn],
        by simp only [descend,PaperCacheWalk.descend,hn,units]; omega,
        by simp only [descend,PaperCacheWalk.descend,hn]⟩
    | some node =>
      rcases node with ⟨p,b,data⟩
      cases data with
      | cell c => exact ⟨by simp only [descend,PaperCacheWalk.descend,hn],
          by simp only [descend,PaperCacheWalk.descend,hn,units]; omega,
          by simp only [descend,PaperCacheWalk.descend,hn]⟩
      | done v t => exact ⟨by simp only [descend,PaperCacheWalk.descend,hn],
          by simp only [descend,PaperCacheWalk.descend,hn,units]; omega,
          by simp only [descend,PaperCacheWalk.descend,hn]⟩
      | branch k t left right =>
        have ht := ih right
        refine ⟨by simp only [descend,PaperCacheWalk.descend,hn,ht.1],?_,?_⟩
        · simp only [descend,PaperCacheWalk.descend,hn,units]
          simp only [units] at ht
          omega
        · simp only [descend,PaperCacheWalk.descend,hn,ht.2.2]

def atZero (state : LeafMachine.State α) (tip : Nat) : Result (LeafMachine.State α × Nat) :=
  let changed := PaperReclaim.viewCollapse (CollapseView.ofMachine state.base state.done) tip
  ⟨(⟨CollapseView.join changed.value state.base.partition,state.visited,changed.value.stores.done⟩,tip),
    changed.words+128,changed.requests⟩

theorem zero_refines (state : LeafMachine.State α) (tip : Nat) :
    (atZero state tip).value=((PaperCacheNormalize.atZero state tip).state,(PaperCacheNormalize.atZero state tip).tip) ∧
    units (atZero state tip) ≤ 512*((PaperCacheNormalize.atZero state tip).charge+1) := by
  have h := PaperReclaim.view_refines (CollapseView.ofMachine state.base state.done) tip
  refine ⟨by simp only [atZero,h.1,PaperCacheNormalize.atZero],?_⟩
  simp only [atZero,PaperCacheNormalize.atZero,units]
  simp only [units] at h
  omega

def normalize (state : LeafMachine.State α) (tip : Nat) : Result (LeafMachine.State α × Nat) :=
  match state.base.certificate.heap tip with
  | some ⟨_,_,.cell slot⟩ =>
    if slot=0 then
      let out := atZero state tip
      ⟨out.value,out.words+64,out.requests+1⟩
    else ⟨(state,tip),128,1⟩
  | _ => ⟨(state,tip),128,1⟩

theorem normalize_refines (state : LeafMachine.State α) (tip : Nat) :
    (normalize state tip).value=((PaperCacheNormalize.normalize state tip).state,(PaperCacheNormalize.normalize state tip).tip) ∧
    units (normalize state tip) ≤ 1024*((PaperCacheNormalize.normalize state tip).charge+1) := by
  cases hn : state.base.certificate.heap tip with
  | none => exact ⟨by simp only [normalize,PaperCacheNormalize.normalize,hn],
      by simp only [normalize,PaperCacheNormalize.normalize,hn,units]; omega⟩
  | some node =>
    rcases node with ⟨p,b,data⟩
    cases data with
    | done v t => exact ⟨by simp only [normalize,PaperCacheNormalize.normalize,hn],
        by simp only [normalize,PaperCacheNormalize.normalize,hn,units]; omega⟩
    | branch k t left right => exact ⟨by simp only [normalize,PaperCacheNormalize.normalize,hn],
        by simp only [normalize,PaperCacheNormalize.normalize,hn,units]; omega⟩
    | cell slot =>
      by_cases hz : slot=0
      · have h := zero_refines state tip
        refine ⟨by simp only [normalize,PaperCacheNormalize.normalize,hn,ite_eq_left hz,h.1],?_⟩
        simp only [normalize,PaperCacheNormalize.normalize,hn,ite_eq_left hz,units]
        simp only [units] at h
        omega
      · exact ⟨by simp only [normalize,PaperCacheNormalize.normalize,hn,ite_eq_right hz],
          by simp only [normalize,PaperCacheNormalize.normalize,hn,ite_eq_right hz,units]; omega⟩

def update (ins : Bool) (E : α → α → Bool) (r pivot y : α) (V pre post : List α)
    (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V (pre++pivot::post) state) (succ pred : α → List α) :
    Result (List α × PaperStoredRegistration.State α × List α) :=
  let core := state.base.base.base.core
  let T := (core.globalOrder.position pivot).getD 0
  let up := ascend core.machine.base.certificate.heap T (core.registered+3) state.tip
  let changed := PaperActiveGraph.update state.base (PaperLexCore.model_supported E r V _ state.base hm.1)
    ins pivot y r succ pred
  let walked := descend changed.value.2.1.base.base.core.machine.base.certificate.heap (core.registered+3) up.value
  let normalized := normalize changed.value.2.1.base.base.core.machine walked.value
  ⟨(changed.value.1,⟨PaperCachedInitialize.install changed.value.2.1 normalized.value.1,normalized.value.2⟩,changed.value.2.2),
    up.words+changed.words+walked.words+normalized.words+128,
    up.requests+changed.requests+walked.requests+normalized.requests+1⟩

theorem update_refines (ins : Bool) (E : α → α → Bool) (r pivot y : α) (V pre post : List α)
    (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V (pre++pivot::post) state) (succ pred : α → List α) :
    (update ins E r pivot y V pre post state hm succ pred).value=
      ((PaperCachedRepair.update ins E r pivot y V pre post state hm succ pred).suffix,
       (PaperCachedRepair.update ins E r pivot y V pre post state hm succ pred).state,
       (PaperCachedRepair.update ins E r pivot y V pre post state hm succ pred).deleted) ∧
    units (update ins E r pivot y V pre post state hm succ pred) ≤
      4398046511104*((PaperCachedRepair.update ins E r pivot y V pre post state hm succ pred).charge+1) := by
  let core := state.base.base.base.core
  let T := (core.globalOrder.position pivot).getD 0
  let changed := PaperLexCore.update ins E r pivot y V pre post state.base hm.1 succ pred
  let up := PaperCacheAscent.ascend core.machine.base.certificate.heap T (core.registered+3) state.tip
  let walked := PaperCacheWalk.descend changed.state.base.base.core.machine.base.certificate.heap (core.registered+3) up.node
  have hu := ascend_refines core.machine.base.certificate.heap T (core.registered+3) state.tip
  have hc := PaperActiveGraph.update_refines state.base (PaperLexCore.model_supported E r V _ state.base hm.1) ins pivot y r succ pred
  have hd := descend_refines changed.state.base.base.core.machine.base.certificate.heap (core.registered+3) up.node
  have hn := normalize_refines changed.state.base.base.core.machine walked.node
  dsimp only [core,T,changed,up,walked,PaperLexCore.update] at hu hd hn
  refine ⟨?_,?_⟩
  · simp only [update,hu.1,hc.1,hd.1,hn.1,PaperCachedRepair.update,PaperLexCore.update]
  · simp only [update,hu.1,hc.1,hd.1,PaperCachedRepair.update,PaperLexCore.update,units]
    simp only [units] at hu hc hd hn
    omega

theorem correct_client_bound (ins : Bool) (E : α → α → Bool) (r pivot y : α) (V pre post : List α)
    (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V (pre++pivot::post) state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre++[pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w=true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v=true)
    (hcold : Closed E V) (hcnew : Closed (Dynamic.update ins E pivot y) V) :
    let U := remaining V (pre++[pivot])
    let out := update ins E r pivot y V pre post state hm succ pred
    PaperStoredRegistration.Model (Dynamic.update ins E pivot y) r V ((pre++[pivot])++out.value.1) out.value.2.1 ∧
    units out ≤ 36028797018963968*(U.length+mass (fun v => (succ v).length) U+mass (fun v => (pred v).length) U) := by
  have href := update_refines ins E r pivot y V pre post state hm succ pred
  have hc := PaperCachedRepair.update_correct ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha hsucc hsn hpred hcold hcnew
  have hb := PaperCachedRepair.update_paper_charge ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha hsucc hsn hpred hcold hcnew
  have hp := PaperDegrees.remaining_positive pivot y V pre hy hkeep
  dsimp only
  rw [href.1]
  exact ⟨hc.1,by omega⟩

end DynamicLexBFS.PaperActiveCache
