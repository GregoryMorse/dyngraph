module
public import PaperCleanupRunMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Proof views for D2. The deletion stream, reverse-rank leaf invariant,
residue work and final positions are derived from OLD maintained graph state.
None of these views is an input to the executable cleanup caller. -/
namespace DynamicLexBFS.PaperCleanupTailSource
open History Completion ActualDistances IndexedCost

def pending (state : CircularCore.State Nat) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (r x y : Nat) (graph : PaperGraphIndex.State Nat) : RankCore.State Nat :=
  let edited := (PaperGraphIndex.edit ins graph x y).value
  (DeferredRank.update state.base hs ins x y r (PaperFirstHitPass.neighbors edited.outgoing)
    (PaperFirstHitPass.neighbors edited.incoming)).state

def canonical (state : CircularCore.State Nat) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (r x y : Nat) (graph : PaperGraphIndex.State Nat) : RankCore.State Nat :=
  let edited := (PaperGraphIndex.edit ins graph x y).value
  (RankUpdate.update state.base hs ins x y r (PaperFirstHitPass.neighbors edited.outgoing)
    (PaperFirstHitPass.neighbors edited.incoming)).state

def before (r : Nat) (ctx : PaperActiveSuffixEntry.Context) :=
  (PaperFirstHitFinish.run r ctx.position ctx.cutoff ctx.graph.outgoing ctx.suffix ctx.tree).value.fields.tree

def stream (state : CircularCore.State Nat) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (r x y : Nat) (graph : PaperGraphIndex.State Nat) : List Nat :=
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let p := pending state hs ins r x y graph
  (PaperBucketProgram.build ctx.position ctx.cutoff
    (PartitionRead.residue p.core.machine.base.partition (p.core.registered+1)).1
    (state.base.core.globalOrder.count-ctx.cutoff)).value

theorem context_shape (state : CircularCore.State Nat) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (r x y : Nat) (graph : PaperGraphIndex.State Nat) :
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let p := pending state hs ins r x y graph
    let changed := DeferredRank.update state.base hs ins x y r (PaperFirstHitPass.neighbors edited.outgoing)
      (PaperFirstHitPass.neighbors edited.incoming)
    PaperActiveSuffixEntry.context state hs ins r x y graph=
      ⟨edited,(PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y edited.incoming).value,
        p.core.globalOrder.position,(state.base.core.globalOrder.position x).getD 0,changed.suffix⟩ := by
  dsimp only [PaperActiveSuffixEntry.context]
  rw [(PaperActiveCore.rank_refines state.base hs ins x y r _ _).1]
  rfl

theorem machine_shape (state : CircularCore.State Nat) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (r x y : Nat) (graph : PaperGraphIndex.State Nat) :
    (pending state hs ins r x y graph).core.machine=(PaperActiveJoinSource.search state hs ins r x y graph).state := by
  rfl

theorem run_frontier (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat)
    (xs : List Nat) (state : PaperFirstHitSuffixSource.Logical) :
    (PaperFirstHitSuffixSource.run r position T graph xs state).tree.children.nextId≤state.tree.children.nextId+
        4*mass (PaperFirstHitSuffixSource.degree graph) xs ∧
      (PaperFirstHitSuffixSource.run r position T graph xs state).tree.roots.nextId≤state.tree.roots.nextId+
        2*mass (PaperFirstHitSuffixSource.degree graph) xs := by
  induction xs generalizing state with
  | nil => exact ⟨by change state.tree.children.nextId≤state.tree.children.nextId+0;omega,
      by change state.tree.roots.nextId≤state.tree.roots.nextId+0;omega⟩
  | cons p ps ih =>
    have first := PaperFirstHitSuffixSource.row_frontier r position T (IndexedReach.mark state.marked p) state.hit p
      (PaperFirstHitSuffixSource.neighbors graph p) state.tree
    have tail := ih (PaperFirstHitSuffixSource.step r position T graph p state)
    have child : (PaperFirstHitSuffixSource.step r position T graph p state).tree.children.nextId≤
        state.tree.children.nextId+4*PaperFirstHitSuffixSource.degree graph p := first.1
    have root : (PaperFirstHitSuffixSource.step r position T graph p state).tree.roots.nextId≤
        state.tree.roots.nextId+2*PaperFirstHitSuffixSource.degree graph p := first.2
    exact ⟨by have h:=tail.1
              change (PaperFirstHitSuffixSource.run r position T graph ps (PaperFirstHitSuffixSource.step r position T graph p state)).tree.children.nextId≤
                state.tree.children.nextId+4*(PaperFirstHitSuffixSource.degree graph p+mass (PaperFirstHitSuffixSource.degree graph) ps)
              omega,
      by have h:=tail.2
         change (PaperFirstHitSuffixSource.run r position T graph ps (PaperFirstHitSuffixSource.step r position T graph p state)).tree.roots.nextId≤
           state.tree.roots.nextId+2*(PaperFirstHitSuffixSource.degree graph p+mass (PaperFirstHitSuffixSource.degree graph) ps)
         omega⟩

theorem before_frontier (r : Nat) (ctx : PaperActiveSuffixEntry.Context) :
    (before r ctx).children.nextId≤ctx.tree.children.nextId+4*mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) ctx.suffix ∧
      (before r ctx).roots.nextId≤ctx.tree.roots.nextId+2*mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) ctx.suffix := by
  let initial : PaperFirstHitSuffixSource.Logical := ⟨ctx.tree,fun _ => false,fun _ => false⟩
  have equality := congrArg (fun q : CircularFirstHitResume.State Nat => q.fields.tree)
    (PaperFirstHitSuffixSource.run_equiv r ctx.position ctx.cutoff ctx.graph.outgoing ctx.suffix initial)
  have same : before r ctx=(PaperFirstHitSuffixSource.run r ctx.position ctx.cutoff ctx.graph.outgoing ctx.suffix initial).tree := by
    rw [before,PaperFirstHitFinish.same_tree]
    exact equality.symm
  rw [same]
  exact run_frontier r ctx.position ctx.cutoff ctx.graph.outgoing ctx.suffix initial

theorem derive (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (state : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let p := pending state hs ins r x y graph
    let c := canonical state hs ins r x y graph
    let dead := stream state hs ins r x y graph
    let residue := PartitionRead.residue p.core.machine.base.partition (p.core.registered+1)
    ∃ reference,
      CircularTree.Related r (before r ctx) reference ∧
      VirtualCleanupInvariant.Invariant r (fun v => (pre++x::post).idxOf v) ((pre++[x])++ctx.suffix) dead reference ∧
      IndexedReach.Seen p.core.machine.visited ((pre++[x])++ctx.suffix) ∧
      dead.Pairwise (fun a b => (pre++x::post).idxOf b<(pre++x::post).idxOf a) ∧
      r∈((pre++[x])++ctx.suffix) ∧ residue.1⊆V ∧ dead⊆V ∧
      dead.length≤(remaining V (pre++[x])).length ∧
      residue.2+residue.1.length+(state.base.core.globalOrder.count-ctx.cutoff)+1≤
        32*PaperActiveJoinSource.budget ins graph x y V pre ∧
      (PositionStore.clear ctx.position dead).1=c.core.globalOrder.position ∧
      RankCore.Model (Dynamic.update ins E x y) r V ((pre++[x])++ctx.suffix) c := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let succ := PaperFirstHitPass.neighbors edited.outgoing
  let pred := PaperFirstHitPass.neighbors edited.incoming
  let changed := DeferredRank.update state.base hs ins x y r succ pred
  let p := changed.state
  let c := (RankUpdate.update state.base hs ins x y r succ pred).state
  let kept := pre++[x]
  let T := (state.base.core.globalOrder.position x).getD 0
  let suffix := changed.suffix
  let selected := kept++suffix
  have original : OrderCore.Model E r V (pre++x::post) state.base.core := hm.core.core.core
  have shape := context_shape state hs ins r x y graph
  change ctx=⟨edited,(PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y edited.incoming).value,
    p.core.globalOrder.position,T,suffix⟩ at shape
  -- Keep the computed context abstract during final semantic assembly.
  -- Rewrite only the queried field, rather than the entire nested state.
  have graphShape : ctx.graph=edited := congrArg PaperActiveSuffixEntry.Context.graph shape
  have positionShape : ctx.position=p.core.globalOrder.position := congrArg PaperActiveSuffixEntry.Context.position shape
  have cutoffShape : ctx.cutoff=T := congrArg PaperActiveSuffixEntry.Context.cutoff shape
  have suffixShape : ctx.suffix=suffix := congrArg PaperActiveSuffixEntry.Context.suffix shape
  have treeShape : ctx.tree=(PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y edited.incoming).value :=
    congrArg PaperActiveSuffixEntry.Context.tree shape
  have graphModel := (PaperGraphIndex.edit_correct_bound ins graph E x y hg).1
  have inputs := PaperGraphRead.row_inputs edited (Dynamic.update ins E x y) graphModel
  have current : RankCore.Model (Dynamic.update ins E x y) r V selected c := (RankUpdate.update_correct_cost ins E r x y V pre post state.base hs succ pred hm.core.core
    hr hn hy hkeep ha inputs.1 inputs.2.1 inputs.2.2 closed).1
  have old : OrderCore.Model E r V (kept++post) state.base.core := by
    simpa only [kept,List.append_assoc,List.singleton_append] using original
  have cut : T=kept.length := by
    have position := GlobalOrder.pivot_position state.base.core.globalOrder pre post x original.globalOrder
    simp only [T,position,Option.getD_some,kept,List.length_append,List.length_singleton]
  have restore : DeferredRank.withPosition p c.core.globalOrder.position=c := DeferredRank.restore state.base hs ins x y r succ pred
  have coreRestore : DeferredOrder.withPosition p.core c.core.globalOrder.position=c.core := congrArg (fun q : RankCore.State Nat => q.core) restore
  have machine : p.core.machine=c.core.machine := by
    have equality := congrArg (fun q : RankCore.State Nat => q.core.machine) restore
    exact equality
  have positions : p.core.globalOrder.position=(PositionStore.writeFrom state.base.core.globalOrder.position (kept.length+1) suffix).1 := by
    rw [←cut];exact DeferredRank.position state.base hs ins x y r succ pred
  have finalPositions : c.core.globalOrder.position=(PositionStore.replace state.base.core.globalOrder.position kept.length post suffix).1 := by
    change (PositionStore.replace state.base.core.globalOrder.position T (GlobalOrder.suffix state.base.core.globalOrder x).1
      (RankUpdate.update state.base hs ins x y r succ pred).suffix).1=_
    rw [(GlobalOrder.suffix_correct_cost state.base.core.globalOrder pre post x original.globalOrder).1,cut]
    rfl
  obtain ⟨oldRef,oldValid,oldRelated⟩ := hm.tree
  let aux := CircularCore.project r state
  have fields : VirtualTree.fields r oldRef=aux.values := (CircularTree.fields_eq r state.tree oldRef oldRelated).symm
  let ref := (VirtualBeforeCleanup.run ins r state.base.core.globalOrder.position oldRef x y succ pred c.core.globalOrder.position suffix).1
  have order : RootedOrder (Dynamic.update ins E x y) r V selected := current.core.rooted
  obtain ⟨d,_,distance,_,_⟩ := rooted_distances (Dynamic.update ins E x y) r V selected hr hn order
  have virtual := VirtualBeforeCleanup.correct_cost ins E r x y V pre post suffix aux oldRef succ pred c.core.globalOrder.position d
    hm.core oldValid fields hr hn hkeep ha order distance current.core.globalOrder.2.1 inputs.1 (inputs.2.2 y)
  have circular := CircularBeforeCleanup.refines ins E r x y V pre post suffix aux state.tree oldRef succ pred c.core.globalOrder.position d
    hm.core oldValid fields hr hn hkeep ha order distance current.core.globalOrder.2.1 inputs.1 (inputs.2.2 y) oldRelated
  have flags : PrefixVisited.prefixFlag p.core.globalOrder.position T=PrefixVisited.prefixFlag c.core.globalOrder.position T := by
    rw [positions,finalPositions,cut]
    exact DeferredPrefix.reference_flag _ kept post suffix old.globalOrder.2.1 old.rooted.2.1 order.2.1
  have sameResume := CircularPositionFrame.complete_eq r p.core.globalOrder.position c.core.globalOrder.position T
    (CircularHeadProgram.run ins r state.base.core.globalOrder.position state.tree x y pred) succ suffix flags
  have beforeRelated : CircularTree.Related r (before r ctx) ref.fields.tree := by
    have first := PaperFirstHitFinish.same_tree r p.core.globalOrder.position T edited.outgoing suffix
      (PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y edited.incoming).value
    have replay := (PaperFirstHit.run_refines r p.core.globalOrder.position T succ suffix
      ⟨⟨(PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y edited.incoming).value,fun _ => false⟩,
        PrefixVisited.prefixFlag p.core.globalOrder.position T⟩).1
    change CircularTree.Related r (before r ctx) ref.fields.tree
    dsimp only [before]
    rw [positionShape,cutoffShape,graphShape,suffixShape,treeShape]
    rw [first,replay,PaperHeadStored.same_tree]
    change CircularTree.Related r (CircularBeforeCleanup.complete r T
      (CircularHeadProgram.run ins r state.base.core.globalOrder.position state.tree x y pred) succ p.core.globalOrder.position suffix).1.fields.tree ref.fields.tree
    rw [sameResume]
    exact circular.1.fields.tree
  have selectedFields := FirstHitFrame.selected_fields (Dynamic.update ins E x y) r V selected d c.core.globalOrder.position T
    (VirtualFirstHit.project r ref.fields) hr hn order distance virtual.1.view virtual.1.ready
    (VirtualTree.root_normalized r ref.fields.tree virtual.1.tree)
  have values : VirtualTree.fields r ref.fields.tree=
      (VirtualBeforeCleanup.reference ins aux x y succ pred c.core.globalOrder.position suffix).1.fields.fields :=
    congrArg (fun q : FirstHitResume.State Nat => q.fields.fields) virtual.2.1
  have invariant := VirtualCleanupInput.invariant ins E r x y V pre post suffix aux ref.fields.tree succ pred
    c.core.globalOrder.position T d hm.core virtual.1.tree order inputs.1 (inputs.2.2 y) values selectedFields
  have read := CleanupResidue.read_correct_cost (Dynamic.update ins E x y) r V selected c.core current.core hr hn
  have visits : IndexedReach.Seen p.core.machine.visited selected := by rw [machine];exact read.2.2
  have rootSelected : r∈selected := List.mem_append_left _ (HeadFields.root_in_cut E r x V pre post original.rooted)
  have sorted : post.reverse.Pairwise (fun a b => (pre++x::post).idxOf b<(pre++x::post).idxOf a) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using VirtualOldRanks.reverse_suffix kept post old.rooted.2.1
  have tail := BucketTail.reference_eq_cost E (Dynamic.update ins E x y) r V kept post suffix state.base.core p.core c.core
    ref.fields.tree old current.core hr hn coreRestore positions finalPositions
  have rawBucket : (CleanupBuckets.build (CleanupBucketIndex.key p.core.globalOrder.position kept.length)
      (CleanupResidue.read p.core).1 (state.base.core.globalOrder.count-kept.length)).1=
      post.reverse.filter (fun v => !p.core.machine.visited v) := by
    have result := tail.2.2.1
    change (CleanupBuckets.build (CleanupBucketIndex.key p.core.globalOrder.position kept.length)
      (CleanupResidue.read p.core).1 (state.base.core.globalOrder.count-kept.length)).1=_ at result
    simpa only [machine] using result
  have deleted : stream state hs ins r x y graph=post.reverse.filter (fun v => !p.core.machine.visited v) := by
    have build := (PaperBucketProgram.build_refines p.core.globalOrder.position T
      (PartitionRead.residue p.core.machine.base.partition (p.core.registered+1)).1
      (state.base.core.globalOrder.count-T)).1
    change (PaperBucketProgram.build ctx.position ctx.cutoff
      (PartitionRead.residue p.core.machine.base.partition (p.core.registered+1)).1
      (state.base.core.globalOrder.count-ctx.cutoff)).value=_
    rw [positionShape,cutoffShape]
    rw [build,cut]
    exact rawBucket
  have cleanedPositions : (PositionStore.clear ctx.position (stream state hs ins r x y graph)).1=c.core.globalOrder.position := by
    rw [positionShape]
    change (PositionStore.clear p.core.globalOrder.position (stream state hs ins r x y graph)).1=_
    have output := tail.2.1
    change (PositionStore.clear p.core.globalOrder.position
      (CleanupBuckets.build (CleanupBucketIndex.key p.core.globalOrder.position kept.length)
        (CleanupResidue.read p.core).1 (state.base.core.globalOrder.count-kept.length)).1).1=_ at output
    rw [rawBucket] at output
    rw [deleted]
    exact output
  have oldSize := OrderCore.suffix_size E r V kept post hr (PaperActiveSuffixEntry.old_closed ins E x y V hy closed) old.rooted
  have count : state.base.core.globalOrder.count-T=post.length := by
    rw [old.globalOrder.2.2,cut,List.length_append];omega
  have remainingSubset : remaining V selected⊆remaining V kept := by
    intro v hv;have h:=(mem_remaining V selected v).mp hv
    exact (mem_remaining V kept v).mpr ⟨h.1,fun hk => h.2 (List.mem_append_left _ hk)⟩
  have remainingUnique : (remaining V selected).Nodup := hn.filter _
  have residueLength : (CleanupResidue.read c.core).1.length≤(remaining V kept).length := by
    rw [read.1.length_eq]
    exact remainingUnique.length_le_of_subset remainingSubset
  have residueSubset : (CleanupResidue.read c.core).1⊆V := fun v hv => ((mem_remaining V selected v).mp (read.1.mem_iff.mp hv)).1
  have oldSubset : post⊆V := by
    have ready := ready_prefix E r V (kept++post) hr hn (by intro he;have h:=old.rooted.1;rw [he] at h;cases h) old.rooted.2.2.2
    exact fun v hv => ready.subset (List.mem_append_right _ hv)
  have deadLength : (stream state hs ins r x y graph).length≤post.length := by
    rw [deleted];simpa only [List.length_reverse] using List.length_filter_le (fun v => !p.core.machine.visited v) post.reverse
  have Bsize : (remaining V kept).length+1≤PaperActiveJoinSource.budget ins graph x y V pre := by
    dsimp only [kept,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope];omega
  refine ⟨ref.fields.tree,beforeRelated,?_,?_,?_,?_,?_,?_,Nat.le_trans deadLength oldSize,?_,cleanedPositions,?_⟩
  · rw [deleted]
    rw [suffixShape]
    exact CleanupFilterSafety.filter_invariant r _ selected post.reverse p.core.machine.visited ref.fields.tree invariant visits
  · rw [suffixShape];exact visits
  · rw [deleted];exact sorted.filter _
  · rw [suffixShape];exact rootSelected
  · change (PartitionRead.residue p.core.machine.base.partition (p.core.registered+1)).1⊆V
    have sameRead : (CleanupResidue.read p.core).1=(CleanupResidue.read c.core).1 := by rw [←coreRestore];rfl
    exact fun v hv => residueSubset (sameRead ▸ hv)
  · intro v hv;rw [deleted] at hv;exact oldSubset (List.mem_reverse.mp (List.mem_filter.mp hv).1)
  · have sameRead : CleanupResidue.read p.core=CleanupResidue.read c.core := by rw [←coreRestore];rfl
    have a:=read.2.1
    change (PartitionRead.residue c.core.machine.base.partition (c.core.registered+1)).2+2≤9*(remaining V selected).length+7 at a
    have newSize : (remaining V selected).length≤(remaining V kept).length := remainingUnique.length_le_of_subset remainingSubset
    have sizeEq := read.1.length_eq
    have repCount : p.core.registered=c.core.registered := by
      have equality := congrArg (fun q : RankCore.State Nat => q.core.registered) restore
      exact equality
    change (PartitionRead.residue p.core.machine.base.partition (p.core.registered+1)).2+
      (PartitionRead.residue p.core.machine.base.partition (p.core.registered+1)).1.length+
      (state.base.core.globalOrder.count-ctx.cutoff)+1≤_
    rw [cutoffShape,machine,repCount,count]
    change (PartitionRead.residue c.core.machine.base.partition (c.core.registered+1)).2+
      (CleanupResidue.read c.core).1.length+post.length+1≤_
    omega
  · rw [suffixShape];exact current

end DynamicLexBFS.PaperCleanupTailSource
