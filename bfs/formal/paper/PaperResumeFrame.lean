module
public import PaperBoundaryFrame

@[expose] public section

/-! S02.correct/S03.maintenance / LEX:extra:cache. Actual pop/hit loops
and stored resume preserve old branch records. Composition reaches the
same CircularRawUpdate used by the graph correctness theorem. -/
namespace DynamicLexBFS.PaperResumeFrame
open History Completion CertificateHeap CertificateContext PaperHeapFrame
variable {α : Type} [DecidableEq α]

theorem split_before (T : Nat) (state : CertificateMachine.State α) (cells : Nat → List α)
    (pre post : List Nat) (source : Nat) (shape : Shape α) (hits : List α) (pivot : α) (time : Nat) (A : α → Bool)
    (hm : CertificateMachine.Model state cells (pre ++ source :: post) shape)
    (hh : hits.Nodup) (hne : hits ≠ []) (hmatch : ∀ v, v ∈ hits ↔ v ∈ cells source ∧ A v = true) :
    Before T state.certificate.heap (CertificateMachine.split state source hits pivot time).1.certificate.heap := by
  obtain ⟨target,ctx,_,hshape,hnew,_,_⟩ := CertificateMachine.split_correct_cost state cells pre post source shape hits pivot time A hm hh hne hmatch
  have hold : CertificateRecord.Valid state.certificate (plug ctx (.cell target source)) := hshape ▸ hm.certificate
  have hfoot : CertificateFootprint.Exact state.certificate (plug ctx (.cell target source)) := hshape ▸ hm.footprint
  exact replacement_before _ _ cells ctx _ _ T hold hfoot hnew.certificate rfl True.intro

theorem pop_before (T : Nat) (state : CertificateMachine.State α) (cells : Nat → List α)
    (source : Nat) (cs : List Nat) (shape : Shape α) (v : α) (vs : List α) (time : Nat)
    (hm : CertificateMachine.Model state cells (source :: cs) shape) (hc : cells source = v :: vs) :
    Before T state.certificate.heap (CertificateMachinePop.pop state source v time).1.certificate.heap := by
  obtain ⟨target,ctx,_,hshape,hnew,_,_⟩ := CertificateMachinePop.pop_correct_cost state cells source cs shape v vs time hm hc
  have hold : CertificateRecord.Valid state.certificate (plug ctx (.cell target source)) := hshape ▸ hm.certificate
  have hfoot : CertificateFootprint.Exact state.certificate (plug ctx (.cell target source)) := hshape ▸ hm.footprint
  have hroot : root (CertificatePop.popShape target source state.certificate.next v time vs.isEmpty) = root (.cell target source : Shape α) := by
    cases vs.isEmpty <;> rfl
  exact replacement_before _ _ cells ctx _ _ T hold hfoot hnew.certificate hroot True.intro

theorem loop_before (T : Nat) (state : CertificateMachine.State α) (cells : Nat → List α)
    (order : List Nat) (shape : Shape α) (groups : List (Nat × List α)) (pivot : α) (time : Nat) (A : α → Bool)
    (hm : CertificateMachine.Model state cells order shape) (hg : CertificateSweep.Matches cells groups A)
    (hk : (groups.map Prod.fst).Nodup) :
    Before T state.certificate.heap (CertificateSweep.loop groups pivot time state).1.certificate.heap := by
  induction groups generalizing state cells order shape with
  | nil => exact before_refl _ _
  | cons group groups ih =>
    rcases group with ⟨source,hits⟩
    have hh := hg (source,hits) (List.mem_cons_self)
    have hlive := NeighborSweep.contract_head_live state.partition cells order ((source,hits) :: groups) (source,hits)
      hm.partition (CertificateSweep.as_contract cells _ A hg) (List.mem_cons_self)
    obtain ⟨pre,post,horder⟩ := IndexedSplit.member_split source order hlive
    have hf := split_before T state cells pre post source shape hits pivot time A (horder ▸ hm) hh.1 hh.2.1 hh.2.2
    obtain ⟨target,ctx,_,_,hmodel,_,_⟩ := CertificateMachine.split_correct_cost state cells pre post source shape hits pivot time A
      (horder ▸ hm) hh.1 hh.2.1 hh.2.2
    have ht := CertificateSweep.tail_matches state cells order shape source hits groups A hm hg hk
    have hk' : (groups.map Prod.fst).Nodup := (List.nodup_cons.mp hk).2
    have hr := ih (CertificateMachine.split state source hits pivot time).1 _ _ _ hmodel ht hk'
    simpa only [CertificateSweep.loop] using before_trans T _ _ _ hf hr

theorem refine_before (T : Nat) (state : CertificateMachine.State α) (cells : Nat → List α)
    (order : List Nat) (shape : Shape α) (neighbors : List α) (pivot : α) (time : Nat) (A : α → Bool)
    (hm : CertificateMachine.Model state cells order shape)
    (ha : ∀ v, v ∈ neighbors ↔ A v = true) (hn : neighbors.Nodup) :
    Before T state.certificate.heap (CertificateSweep.refine state neighbors pivot time).1.certificate.heap := by
  have hg := CertificateSweep.computed_matches state cells order shape neighbors A hm ha hn
  have hf := loop_before T state cells order shape (NeighborGroups.groups state.partition.members.owner neighbors) pivot time A hm hg
    (NeighborGroups.touched_keys_unique state.partition.members.owner neighbors)
  simpa only [CertificateSweep.refine,NeighborGroups.groups,NeighborGroups.labels] using hf

theorem advance_before (T : Nat) (E : α → α → Bool) (succ : α → List α) (state : LeafMachine.State α)
    (seen : List α) (h : Tree α) (source : Nat) (v : α) (time : Nat)
    (hm : LeafMachine.Model state seen h) (hp : (IndexedFront.peek state.base.partition).1 = some (source,v))
    (ha : ∀ w, w ∈ succ v ↔ E v w = true) (hn : (succ v).Nodup) :
    Before T state.base.certificate.heap (LeafMachine.advance succ state source v time).1.base.certificate.heap := by
  obtain ⟨cells,order,shape,hbase,he,hd⟩ := hm.2
  obtain ⟨cs,vs,horder,hcell⟩ := IndexedFront.peek_some state.base.partition cells order source v hbase.partition hp
  have hf := pop_before T state.base cells source cs shape v vs time (horder ▸ hbase) hcell
  obtain ⟨_,ctx,_,_,hpop,_,_⟩ := CertificateMachinePop.pop_correct_cost state.base cells source cs shape v vs time (horder ▸ hbase) hcell
  have hr := refine_before T (CertificateMachinePop.pop state.base source v time).1 _ _ _ (succ v) v time (E v) hpop ha hn
  simpa only [LeafMachine.advance] using before_trans T _ _ _ hf hr

theorem finish_before (T : Nat) (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (fuel time : Nat) (state : LeafMachine.State α) (seen : List α) (h : Tree α)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hn : ∀ v, (succ v).Nodup)
    (hm : LeafMachine.Model state seen h) :
    Before T state.base.certificate.heap (LeafCompletion.finish succ pred r fuel time state).state.base.certificate.heap := by
  induction fuel generalizing time state seen h with
  | zero => exact before_refl _ _
  | succ fuel ih =>
    cases hp : (IndexedFront.peek state.base.partition).1 with
    | none => simpa only [LeafCompletion.finish,hp] using before_refl T state.base.certificate.heap
    | some pair =>
      rcases pair with ⟨source,v⟩
      by_cases hb : (IndexedReach.test pred r state.visited v).1 = true
      · have hf := advance_before T E succ state seen h source v time hm hp (ha v) (hn v)
        have hnew := LeafMachine.advance_correct_cost E succ state seen h source v time hm hp (ha v) (hn v)
        have hr := ih (time+1) (LeafMachine.advance succ state source v time).1 (seen ++ [v]) (History.step E v time h) hnew.1
        simpa only [LeafCompletion.finish,hp,ite_eq_left hb] using before_trans T _ _ _ hf hr
      · simpa only [LeafCompletion.finish,hp,ite_eq_right hb] using before_refl T state.base.certificate.heap

theorem stored_update_before (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre suffix input : List α) (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (position : α → Option Nat) (succ pred : α → List α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre ++ pivot :: suffix))
    (hh : Equiv (interpret cells shape) (run E 1 (pre ++ pivot :: suffix) (Size.initial r V)))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre ++ pivot :: suffix))
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true) (hsn : ∀ v, (succ v).Nodup) :
    Before (pre.length+1) state.certificate.heap
      (StoredUpdate.update state done shape (pre.length+1) hm.certificate hm.footprint input
        ins pivot y r position succ pred V.length).state.base.certificate.heap := by
  let T := pre.length+1
  let kept := pre ++ [pivot]
  let history := Dynamic.amend ins pivot y T (cut T (interpret cells shape))
  let repaired := StoredBoundary.correct state done shape T hm.certificate hm.footprint input ins pivot y
  have hv : Execution.Valid E r [] 1 (kept ++ suffix) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using ho.2.2.2
  have he : Equiv (interpret cells shape) (run E 1 (kept ++ suffix) (Size.initial r V)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hh
  have hcut := StoredPrefix.cut_remaining E r V kept suffix (interpret cells shape) hr hn (by simp [kept]) hv he
  have hlen : kept.length = T := by simp only [kept,T,List.length_append,List.length_singleton]
  rw [hlen] at hcut
  have hactive : y ∈ (fringe (cut T (interpret cells shape))).flatten :=
    hcut.mem_iff.mpr ((mem_remaining V kept y).mpr ⟨hy,hkeep⟩)
  have hf := PaperBoundaryFrame.correct_before ins E r pivot y V pre suffix input state done cells order shape hm hd hr hn ho.2.2.2 hh hi hactive ha
  have hb := StoredBoundary.correct_cost ins E r pivot y V pre suffix input state done cells order shape hm hd hr hn ho.2.2.2 hh hi hactive ha
  obtain ⟨newCells,newShape,newOrder,hmodel,hdone,hhistory,horder⟩ := hb.1
  have hseen := IndexedUpdate.prefix_index_seen position pre pivot suffix hp ho.2.1
  have hstart : LeafMachine.Model (StoredUpdate.start repaired position T) kept history :=
    StoredUpdate.start_model repaired position T newCells newOrder newShape kept history hmodel hdone hhistory horder hseen
  have hfinish := finish_before T (Dynamic.update ins E pivot y) succ pred r V.length (T+1)
    (StoredUpdate.start repaired position T) kept history hsucc hsn hstart
  simpa only [StoredUpdate.update,StoredUpdate.start,repaired] using before_trans T _ _ _ hf hfinish

theorem order_update_before (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : OrderCore.State α) (hs : StoredExecutable.Supported state.machine.base)
    (succ pred : α → List α) (hm : OrderCore.Model E r V (pre ++ pivot :: post) state)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true) (hsn : ∀ v, (succ v).Nodup) :
    Before (pre.length+1) state.machine.base.certificate.heap
      (OrderUpdate.update state hs ins pivot y r succ pred).state.machine.base.certificate.heap := by
  let gathered := StoredEnumeration.build state.globalOrder state.machine pivot (V.length+1)
  obtain ⟨cells,order,shape,hbase,hstored,hdone⟩ := hm.machine.2
  have henum := StoredEnumeration.build_correct_cost state.globalOrder state.machine pre post pivot
    (run E 1 (pre ++ pivot :: post) (Size.initial r V)) cells order shape (V.length+1) hm.globalOrder hm.machine hbase hstored
    (StoredEnumeration.recorded_fuel E r V (pre ++ pivot :: post) (interpret cells shape) hr hstored)
  have ht := GlobalOrder.pivot_position state.globalOrder pre post pivot hm.globalOrder
  have hf := stored_update_before ins E r pivot y V pre post gathered.input state.machine.base state.machine.done
    cells order shape state.globalOrder.position succ pred hbase hdone hr hn hy hkeep ha hm.rooted hstored henum.2.1 hm.globalOrder.2.1 hsucc hsn
  simp only [OrderUpdate.update,ht,Option.getD_some,hm.registered]
  rw [StoredExecutable.update_eq state.machine.base state.machine.done shape _ hbase.certificate hbase.footprint]
  exact hf

theorem circular_raw_before (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : PaperLexCore.State α)
    (hs : StoredExecutable.Supported state.base.base.core.machine.base) (succ pred : α → List α)
    (hm : PaperLexCore.Model E r V (pre ++ pivot :: post) state)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true) (hsn : ∀ v, (succ v).Nodup) :
    Before (pre.length+1) state.base.base.core.machine.base.certificate.heap
      (CircularRawUpdate.update state hs ins pivot y r succ pred).state.base.base.core.machine.base.certificate.heap := by
  have hold : OrderCore.Model E r V (pre ++ pivot :: post) state.base.base.core := hm.core.core.core.core
  change Before (pre.length+1) state.base.base.core.machine.base.certificate.heap
    (OrderUpdate.update state.base.base.core hs ins pivot y r succ pred).state.machine.base.certificate.heap
  exact order_update_before ins E r pivot y V pre post state.base.base.core hs succ pred hold hr hn hy hkeep ha hsucc hsn

end DynamicLexBFS.PaperResumeFrame
