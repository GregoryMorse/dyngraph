module
public import PaperSuffixFinishMean
public import PaperActiveStored

@[expose] public section

/-! D2 / S04.expectation and S01.model; LEX:thm:complexity,
LEX:complexity:probability, LEX:lem:aux and LEX:lem:levels.
Derive the actual suffix phase's source readiness and finite vertex/distance
domains from the OLD maintained state and computed rank/head procedures.
No new order, shortest distances, next invariant or scan count is an input.
The observation below is proof data for existing calls, not another update. -/
namespace DynamicLexBFS.PaperActiveSuffixEntry
open Completion ActualDistances IndexedCost PaperHashBuckets PaperLinearCursor

structure Context where
  graph : PaperGraphIndex.State Nat
  tree : CircularTree.State Nat
  position : PositionStore.Store Nat
  cutoff : Nat
  suffix : List Nat

def context (state : CircularCore.State Nat) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (r x y : Nat) (graph : PaperGraphIndex.State Nat) : Context :=
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let head := PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y edited.incoming
  let ranked := PaperActiveCore.rank state.base hs ins x y r
    (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)
  ⟨edited,head.value,ranked.value.2.core.globalOrder.position,
    (state.base.core.globalOrder.position x).getD 0,ranked.value.1⟩

structure Established (E : Nat → Nat → Bool) (r : Nat) (V kept : List Nat)
    (ctx : Context) (d : Nat → Nat) (reference : VirtualTree.State Nat) : Prop where
  graph_model : PaperGraphIndex.Model E ctx.graph
  ready : PaperFirstHitSuffixSource.Ready E r V kept ctx.suffix d ctx.position ctx.cutoff
    ⟨ctx.tree,fun _ => false,fun _ => false⟩ reference
  cutoff_eq : ctx.cutoff=kept.length
  cutoff_le : ctx.cutoff≤V.length
  root_visible : PrefixVisited.prefixFlag ctx.position ctx.cutoff r=true
  suffix_subset : ctx.suffix⊆remaining V kept
  distance_bound : ∀ v,v∈ctx.suffix → d v+1≤V.length
  volume_bound : PaperFirstHitSuffixSource.volume ctx.graph.outgoing ctx.suffix≤
    (remaining V kept).length+
      mass (fun v => (PaperFirstHitPass.neighbors ctx.graph.outgoing v).length) (remaining V kept)

theorem view_congr (left right : PositionStore.Store Nat) (T : Nat) (state : FirstHitStore.State Nat)
    (he : PrefixVisited.prefixFlag left T=PrefixVisited.prefixFlag right T) :
    FirstHitStore.view left T state=FirstHitStore.view right T state := by
  funext v
  simp only [FirstHitStore.view,SelectiveParentView.indexedRetain,he]

theorem level_index_bound (E : Nat → Nat → Bool) (n : Nat) (parent level : Nat → Nat)
    (hp : Reachability.Earliest E n parent) (hl : Reachability.LevelRecurrence n parent level)
    (i : Nat) (hi : i<n) : level i≤i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hz : i=0
    · subst i;simpa only [hl.1] using (Nat.le_refl 0)
    · have hpos : 0<i := by omega
      have hpar := (hp i hpos hi).1
      have hprev := ih (parent i) hpar (by omega)
      rw [hl.2 i hpos hi]
      omega

theorem shortest_bound (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat) (d : Nat → Nat)
    (hr : r∈V) (hn : V.Nodup) (ho : RootedOrder E r V order) (hd : ShortestOn E r order d)
    (v : Nat) (hv : v∈order) : d v+1≤order.length := by
  obtain ⟨parent,level,hp,hl,_,hshort⟩ := Relabel.rooted_order_bfs E r V order hr hn ho
  obtain ⟨i,hi,hiv⟩ := Relabel.position_exists order r v hv
  have walk : Metric.Walk E r v (level i) := by
    rw [←hiv];exact Metric.walk_lower E r V order ho (hshort i hi).1
  have hdv := (hd v hv).2 (level i) walk
  have hli := level_index_bound (Relabel.graph E r order) order.length parent level hp hl i hi
  omega

theorem old_closed (ins : Bool) (E : Nat → Nat → Bool) (x y : Nat) (V : List Nat)
    (hy : y∈V) (hc : Closed (Dynamic.update ins E x y) V) : Closed E V := by
  intro u hu v he
  by_cases hv : v=y
  · simpa only [hv] using hy
  · apply hc u hu v
    unfold Dynamic.update
    split
    next hux => subst u;simpa [Dynamic.changed,hv] using he
    next => exact he

theorem head_ready (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post suffix : List Nat)
    (state : CircularCore.State Nat) (incoming : CircularIndex.State Nat Nat) (position : PositionStore.Store Nat)
    (d : Nat → Nat) (hm : CircularCore.Model E r V (pre++x::post) state)
    (hr : r∈V) (hn : V.Nodup) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (hpred : ∀ p,p∈PaperFirstHitPass.neighbors incoming y ↔ Dynamic.update ins E x y p y=true)
    (ho : RootedOrder (Dynamic.update ins E x y) r V ((pre++[x])++suffix))
    (hd : ShortestOn (Dynamic.update ins E x y) r ((pre++[x])++suffix) d)
    (hflags : PrefixVisited.prefixFlag position (pre++[x]).length=
      PrefixVisited.prefixFlag state.base.core.globalOrder.position (pre++[x]).length) :
    ∃ reference,PaperFirstHitSuffixSource.Ready (Dynamic.update ins E x y) r V (pre++[x]) suffix d position (pre++[x]).length
      ⟨(PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y incoming).value,
        fun _ => false,fun _ => false⟩ reference := by
  let kept := pre++[x]
  let aux := CircularCore.project r state
  let pred := PaperFirstHitPass.neighbors incoming
  obtain ⟨oldRef,oldValid,oldRelated⟩ := hm.tree
  have oldFields : VirtualTree.fields r oldRef=aux.values := (CircularTree.fields_eq r state.tree oldRef oldRelated).symm
  let reference := (VirtualHeadProgram.run ins r state.base.core.globalOrder.position oldRef x y pred).1
  let tree := (PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y incoming).value
  let head := (HeadProgram.run ins aux x y pred).1
  have hv := VirtualHeadProgram.correct_cost ins E r x y V pre post aux oldRef pred hm.core oldValid oldFields hkeep hpred
  have hp := CircularHeadProgram.refines ins E r x y V pre post aux state.tree oldRef pred hm.core oldValid oldFields hkeep hpred oldRelated
  have related : CircularTree.Related r tree reference := by
    dsimp only [tree,reference]
    rw [PaperHeadStored.same_tree]
    have hpredEq : pred=(fun p => (PaperGraphRead.row incoming p).value) := by funext p;rfl
    rw [←hpredEq]
    simpa only [aux,CircularCore.project] using hp.1
  have projected : PaperFirstHitSuffixSource.fields r ⟨tree,fun _ => false,fun _ => false⟩=FirstHitStore.initial head := by
    change (⟨CircularTree.fields r tree,fun _ => false⟩ : FirstHitStore.State Nat)=_
    rw [(CircularTree.fields_eq r tree reference related).trans hv.2.1]
    rfl
  have root := HeadFields.root_in_cut E r x V pre post hm.core.core.core.rooted
  have oldPositions : PrefixVisited.Positions state.base.core.globalOrder.position (kept++post) := by
    simpa only [CircularCore.project,kept,List.append_assoc,List.singleton_append] using hm.core.core.core.globalOrder.2.1
  have oldUnique : (kept++post).Nodup := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.core.core.core.rooted.2.1
  have seen : IndexedReach.Seen (PaperPrefixView.view position kept.length (fun _ => false)) kept := by
    change IndexedReach.Seen (PrefixVisited.prefixFlag position kept.length) kept
    rw [hflags]
    exact FirstHitCut.initial_seen state.base.core.globalOrder.position kept post oldPositions oldUnique
  have hc := HeadProgram.correct_cost ins E r x y V pre post aux pred hm.core hkeep ha hpred
  have hl := HeadProgram.ready ins E r x y V pre post suffix aux pred d hm.core hkeep ha hr hn hpred ho hd
  have transported : FirstHitStore.view position kept.length (FirstHitStore.initial head)=
      HeadFields.view state.base.core.globalOrder.position kept.length head := by
    rw [view_congr position state.base.core.globalOrder.position kept.length _ hflags,FirstHitStore.initial_view]
  have view : FirstHitStore.view position kept.length (PaperFirstHitSuffixSource.fields r ⟨tree,fun _ => false,fun _ => false⟩)=
      ParentState.first (Dynamic.update ins E x y) r kept := by
    rw [projected,transported]
    simpa only [aux,CircularCore.project,head,kept,List.length_append,List.length_singleton] using hc.1
  refine ⟨reference,⟨ho,hd,root,seen,?_,view,?_,related,hv.1⟩⟩
  · rw [projected];exact FirstHitStore.initial_marked head
  · rw [projected,transported]
    simpa only [aux,CircularCore.project,head,FirstHitStore.initial,kept,List.length_append,List.length_singleton] using hl

set_option maxHeartbeats 800000 in
theorem derive (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (state : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (hclosed : Closed (Dynamic.update ins E x y) V) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    let ctx := context state hs ins r x y graph
    ∃ d reference,Established (Dynamic.update ins E x y) r V (pre++[x]) ctx d reference := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := context state hs ins r x y graph
  let kept := pre++[x]
  change ∃ d reference,Established (Dynamic.update ins E x y) r V kept ctx d reference
  let succ := PaperFirstHitPass.neighbors ctx.graph.outgoing
  let pred := PaperFirstHitPass.neighbors ctx.graph.incoming
  have edited := PaperGraphIndex.edit_correct_bound ins graph E x y hg
  have graphModel : PaperGraphIndex.Model (Dynamic.update ins E x y) ctx.graph := edited.1
  have inputs := PaperGraphRead.row_inputs ctx.graph (Dynamic.update ins E x y) graphModel
  have canonical := RankUpdate.update_correct_cost ins E r x y V pre post state.base hs succ pred hm.core.core
    hr hn hy hkeep ha inputs.1 inputs.2.1 inputs.2.2 hclosed
  have rank := (PaperActiveCore.rank_refines state.base hs ins x y r succ pred).1
  have suffixEq : ctx.suffix=(RankUpdate.update state.base hs ins x y r succ pred).suffix := by
    change (PaperActiveCore.rank state.base hs ins x y r succ pred).value.1=_
    rw [rank];exact DeferredRank.suffix_eq state.base hs ins x y r succ pred
  have order : RootedOrder (Dynamic.update ins E x y) r V (kept++ctx.suffix) := by
    rw [suffixEq];exact canonical.1.core.rooted
  have cutoff : ctx.cutoff=kept.length := by
    have hp := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.core.globalOrder
    change (state.base.core.globalOrder.position x).getD 0=_
    simp only [hp,Option.getD_some,kept,List.length_append,List.length_singleton]
  have pending : ctx.position=(PositionStore.writeFrom state.base.core.globalOrder.position (kept.length+1) ctx.suffix).1 := by
    rw [←cutoff]
    change (PaperActiveCore.rank state.base hs ins x y r succ pred).value.2.core.globalOrder.position=
      (PositionStore.writeFrom state.base.core.globalOrder.position
        ((state.base.core.globalOrder.position x).getD 0+1)
        (PaperActiveCore.rank state.base hs ins x y r succ pred).value.1).1
    simpa only [rank] using DeferredRank.position state.base hs ins x y r succ pred
  have oldPositions : PrefixVisited.Positions state.base.core.globalOrder.position (kept++post) := by
    simpa only [CircularCore.project,kept,List.append_assoc,List.singleton_append] using hm.core.core.core.globalOrder.2.1
  have oldUnique : (kept++post).Nodup := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.core.core.core.rooted.2.1
  have flags : PrefixVisited.prefixFlag ctx.position kept.length=
      PrefixVisited.prefixFlag state.base.core.globalOrder.position kept.length := by
    rw [pending]
    exact DeferredPrefix.write_flag _ kept post ctx.suffix oldPositions oldUnique order.2.1
  obtain ⟨d,_,shortest,_,_⟩ := rooted_distances (Dynamic.update ins E x y) r V (kept++ctx.suffix) hr hn order
  obtain ⟨reference,ready⟩ := head_ready ins E r x y V pre post ctx.suffix state ctx.graph.incoming ctx.position d hm
    hr hn hkeep ha (inputs.2.2 y) order shortest flags
  have readyCtx : PaperFirstHitSuffixSource.Ready (Dynamic.update ins E x y) r V kept ctx.suffix d ctx.position ctx.cutoff
      ⟨ctx.tree,fun _ => false,fun _ => false⟩ reference := by
    rw [cutoff];exact ready
  generalize hctx : ctx = observed at *
  have subset : (kept++observed.suffix)⊆V := by
    intro v hv
    exact reachable_in _ r V hclosed hr v ((order.2.2.1 v).mpr hv)
  have length := order.2.1.length_le_of_subset subset
  have pops : observed.suffix⊆remaining V kept := by
    intro v hv
    refine (mem_remaining V kept v).mpr ⟨subset (List.mem_append_right _ hv),?_⟩
    intro hpre
    exact (List.nodup_append.mp order.2.1).2.2 v hpre v hv rfl
  have suffixUnique := (List.nodup_append.mp order.2.1).2.1
  have volume := AuxMass.mass_subset (fun v => (PaperFirstHitPass.neighbors observed.graph.outgoing v).length)
    observed.suffix (remaining V kept) suffixUnique pops
  have count := suffixUnique.length_le_of_subset pops
  have oldSubset : (pre++x::post)⊆V := by
    intro v hv
    exact reachable_in E r V (old_closed ins E x y V hy hclosed) hr v ((hm.core.core.core.rooted.2.2.1 v).mpr hv)
  have oldLength := hm.core.core.core.rooted.2.1.length_le_of_subset oldSubset
  refine ⟨d,reference,⟨graphModel,readyCtx,cutoff,?_,?_,pops,?_,?_⟩⟩
  · simp only [List.length_append,List.length_cons] at oldLength
    rw [cutoff];simp only [kept,List.length_append,List.length_singleton];omega
  · simpa only [PaperPrefixView.view,Bool.false_eq_true,ite_false] using ((readyCtx.seen r).mpr readyCtx.root)
  · intro v hv
    have h := shortest_bound (Dynamic.update ins E x y) r V (kept++observed.suffix) d hr hn order shortest v (List.mem_append_right _ hv)
    omega
  · have weight : PaperFirstHitSuffixSource.degree observed.graph.outgoing=
        (fun v => (PaperFirstHitPass.neighbors observed.graph.outgoing v).length) := by funext v;rfl
    simpa only [PaperFirstHitSuffixSource.volume,weight,Nat.add_comm] using Nat.add_le_add volume count

theorem word_domains (E : Nat → Nat → Bool) (r : Nat) (V kept : List Nat) (ctx : Context)
    (d : Nat → Nat) (reference : VirtualTree.State Nat) (he : Established E r V kept ctx d reference)
    (bits width : Nat) (hr : r∈V) (labels : ∀ v,v∈V → v<2^bits) (size : V.length<2^bits) (hw : bits≤width) :
    r<2^bits ∧ ctx.cutoff<2^width ∧ (∀ v,v∈ctx.suffix → v<2^bits) ∧ (∀ v,v∈ctx.suffix → d v+1<2^bits) := by
  refine ⟨labels r hr,?_,?_,?_⟩
  · have bound := Nat.pow_le_pow_right (by decide : 1≤2) hw
    have h := he.cutoff_le;omega
  · intro v hv;exact labels v ((mem_remaining V kept v).mp (he.suffix_subset hv)).1
  · intro v hv;have h:=he.distance_bound v hv;omega

/-! This theorem is a phase theorem: its table family is the OLD state at
the suffix call. The earlier dictionary executions must still produce that
representation when the full update is composed. Source readiness and the
paper-parameter work bound are supplied by `derive`, not assumed anew. -/
theorem phase_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V kept : List Nat)
    (ctx : Context) (d : Nat → Nat) (reference : VirtualTree.State Nat)
    (he : Established E r V kept ctx d reference) (hr : r∈V) (hn : V.Nodup)
    (labels : ∀ v,v∈V → v<2^bits) (size : V.length<2^bits) (hw : 2*bits+4≤width) (hb : 3≤bits)
    (bounds : Nat → Option Nat) (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors)
    (pc : Cursor) (positions graphRecords : List Entry) (gc : Cursor)
    (old : PaperAffineHash.Seed width → PaperFirstHitSuffixState.State)
    (hold : ∀ seed,PaperFirstHitSuffixState.Post bits seed records c pc positions graphRecords gc (old seed)
      ctx.graph.outgoing ctx.tree (fun _ => false) (fun _ => false) bounds)
    (hposition : PaperPositionWordModel.Rep bits positions ctx.position)
    (htree : PaperTreeWordState.Closed bits ctx.tree (fun _ => false) (fun _ => false) bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords ctx.graph.outgoing)
    (hgraphClosed : PaperRowWordModel.Closed bits ctx.graph.outgoing)
    (hnextChild : ctx.tree.children.nextId+4*mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) ctx.suffix<2^bits)
    (hnextRoot : ctx.tree.roots.nextId+2*mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) ctx.suffix<2^bits)
    (hroom : PaperTreeCallGrowth.Room width records (64*PaperFirstHitSuffixSource.volume ctx.graph.outgoing ctx.suffix+4))
    (proom : positions.length+1<2^(width-2)) (groom : graphRecords.length+2<2^(width-2)) :
    let changed := (PaperFirstHitFinish.run r ctx.position ctx.cutoff ctx.graph.outgoing ctx.suffix ctx.tree).value
    ∃ nr nc npc ngc,
      PaperTreeCallGrowth.Growth records nr (64*PaperFirstHitSuffixSource.volume ctx.graph.outgoing ctx.suffix) ∧
      PaperTreeWordState.Closed bits changed.fields.tree changed.marked changed.fields.hit bounds ∧
      changed.marked=(fun _ => false) ∧ changed.fields.hit=(fun _ => false) ∧
      (∀ seed,PaperFirstHitSuffixState.Post bits seed nr nc npc positions graphRecords ngc
        (PaperSuffixMeanProgram.finish bits r ctx.cutoff ctx.suffix seed (old seed)).value
        ctx.graph.outgoing changed.fields.tree changed.marked changed.fields.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (PaperSuffixMeanProgram.finish bits r ctx.cutoff ctx.suffix seed (old seed)))≤
        17179869184*((remaining V kept).length+
          mass (fun v => (PaperFirstHitPass.neighbors ctx.graph.outgoing v).length) (remaining V kept)+1)*PaperAffineHash.samples width := by
  obtain ⟨rows,model,_⟩ := he.graph_model.1
  have domains := word_domains E r V kept ctx d reference he bits width hr labels size (by omega)
  have phase := PaperSuffixFinishMean.correct_mean bits r ctx.cutoff E V kept ctx.suffix d ctx.graph.outgoing rows
    ctx.tree reference ctx.position bounds records c pc positions graphRecords gc old hold he.ready hposition htree
    hgraph hgraphClosed model he.graph_model.1 hr hn he.root_visible hw hb domains.1 domains.2.1 domains.2.2.1 domains.2.2.2
    hnextChild hnextRoot hroom proom groom
  obtain ⟨nr,nc,npc,ngc,growth,closed,marked,hit,post,mean⟩ := phase
  refine ⟨nr,nc,npc,ngc,growth,closed,marked,hit,post,?_⟩
  exact Nat.le_trans mean (Nat.mul_le_mul_right (PaperAffineHash.samples width)
    (Nat.mul_le_mul_left 17179869184 (Nat.add_le_add_right he.volume_bound 1)))

end DynamicLexBFS.PaperActiveSuffixEntry
