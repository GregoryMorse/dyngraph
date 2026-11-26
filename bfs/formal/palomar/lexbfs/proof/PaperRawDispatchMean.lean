module
public import PaperRawDispatch

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Necessary composition for RAW_ENTRY_TARGETS.json. The actual guard's
returned stores feed the selected inert or active branch. Limits below are
OLD numeric margins only; no output, visit count or total cost is assumed.
This is a proof of the existing pseudocode, not a new representation layer. -/
namespace DynamicLexBFS.PaperRawDispatchMean
open History Completion IndexedCost PaperGraphSupport PaperBankProgram PaperVerifierMeter
open PaperRawEntryModel PaperRawEntryFacts PaperTreeCallGrowth

attribute [local irreducible] PaperRawEntryProgram.probe PaperRawEntryProgram.edit PaperCacheJoinMean.execute
attribute [local irreducible] PaperActiveCache.ascend PaperActiveCache.descend PaperCacheNormalize.normalize
attribute [local irreducible] PaperActiveCore.rank CircularRawUpdate.update PaperCacheJoinState.raw

def work (ins : Bool) (x y : Nat) (V order : List Nat) (source : PaperGrowingStored.State Nat) : Nat :=
  PaperStoredSearchMean.envelope (PaperGraphIndex.edit ins source.graph x y).value V
    (order.take ((source.bfs.base.base.base.core.globalOrder.position x).getD 0))

structure Limits (width bits : Nat) (ins : Bool) (x y : Nat) (V order : List Nat)
    (source : PaperGrowingStored.State Nat) (records : Records)
    (tr : PaperTreeWordState.Records) (pr : List PaperHashBuckets.Entry) : Prop where
  width_room : 2*bits+4≤width
  bits_room : 3≤bits
  universe_room : V.length<2^bits
  x_label : PaperMemberWordModel.Vertex bits x
  y_label : PaperMemberWordModel.Vertex bits y
  outgoing_room : source.graph.outgoing.nextId+1<2^bits
  incoming_room : source.graph.incoming.nextId+1<2^bits
  level_room : (source.bfs.base.base.tree.level x).getD 0+1<2^bits
  time_room : (source.bfs.base.base.base.core.globalOrder.position x).getD 0+1+work ins x y V order source<2^bits
  node_room : source.bfs.base.base.base.core.machine.base.certificate.next+2*work ins x y V order source+6<2^bits
  slot_room : PaperMemberWordModel.Cell bits (source.bfs.base.base.base.core.machine.base.nextSlot+2*work ins x y V order source+8)
  child_room : source.bfs.base.base.tree.children.nextId+8*work ins x y V order source+16<2^bits
  root_room : source.bfs.base.base.tree.roots.nextId+4*work ins x y V order source+8<2^bits
  dictionary_room : PaperBankProgram.Room width records (1048576*work ins x y V order source+32)
  tree_room : PaperTreeCallGrowth.Room width tr (512*work ins x y V order source)
  position_room : pr.length+64*work ins x y V order source+1<2^(width-2)

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V order : List Nat) (source : PaperGrowingStored.State Nat)
    (hm : PaperGrowingStored.Model E r V order source) (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (hins : ins=true → x∈V ∧ y∈V)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List PaperHashBuckets.Entry) (pc : PaperLinearCursor.Cursor) (records : Records) (cursors : Cursors)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (invariant : Invariant bits V source records pr bounds)
    (limits : Limits width bits ins x y V order source records tr pr) :
    let edited := (PaperGraphIndex.edit ins source.graph x y).value
    let final : PaperGrowingStored.State Nat := ⟨edited,(PaperEntryProgram.dispatch ins E r x y V order source.bfs hm.2
      (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).value⟩
    let B := work ins x y V order source
    let call := fun seed => PaperRawDispatch.execute bits ins r x y seed (old seed)
    ∃ nr nc nt nd np npc,
      Invariant bits V final nr np bounds ∧
      (∀ seed,Represented bits seed nt nd np npc nr nc (call seed).value final bounds) ∧
      (∀ bank,(nr bank).length≤(records bank).length+65536*B+32) ∧
      np.length≤pr.length+2*B ∧ Growth tr nt (256*B) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        1152921504606846976*PaperEntryProgram.budget ins E x y V order
          source.bfs.base.base.base.core.globalOrder.position
          (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)*PaperAffineHash.samples width := by
  let edited := (PaperGraphIndex.edit ins source.graph x y).value
  let B := work ins x y V order source
  let guard := fun seed => PaperRawEntryProgram.probe bits ins x y seed (old seed).core.fields
  have positive : 1≤B := by dsimp only [B,work,PaperStoredSearchMean.envelope];omega
  have hx := PaperMemberWordModel.vertex_bound bits x limits.x_label
  have hy := PaperMemberWordModel.vertex_bound bits y limits.y_label
  obtain ⟨gc,gpc,guardPost,guardMean⟩ := PaperRawEntryProbe.correct_mean bits ins E x y
    source.bfs.base.base.tree source.graph source.bfs.base.base.base.core.globalOrder.position hm.1 bounds
    tr tc pr pc records cursors (fun seed => (old seed).core.fields) (fun seed => (hold seed).fields)
    invariant.position invariant.machine.outgoing (by have h:=limits.width_room;omega) hx hy
    (by have h:=limits.dictionary_room .outgoing;omega) (by have h:=limits.position_room;omega)
  let ready := fun seed => view source.bfs (guard seed).value.2
  have readyFrame : ∀ seed,Represented bits seed tr tc pr gpc records gc (ready seed) source bounds :=
    fun seed => ⟨(guardPost seed).1,native_view _ _⟩
  have guardReply (seed : PaperAffineHash.Seed width) :
      (PaperRawEntryProgram.probe bits ins x y seed (old seed).core.fields).value.1=
        (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle :=
    (guardPost seed).2
  by_cases idle : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=true
  · obtain ⟨nr,nc,graphModel,outRep,outClosed,inRep,inClosed,other,actual,growth,mean⟩ :=
      PaperRawEntryEdit.correct_mean bits ins E x y source.bfs.base.base.tree source.graph hm.1 bounds
        tr tc pr gpc records gc (fun seed => (guard seed).value.2) (fun seed => (guardPost seed).1)
        invariant.machine.outgoing invariant.outgoing invariant.machine.incoming invariant.incoming
        (by have h:=limits.width_room;omega) hx hy limits.outgoing_room limits.incoming_room
        (by have h:=limits.dictionary_room .outgoing;omega) (by have h:=limits.dictionary_room .incoming;omega)
    let next := fun seed => PaperRawEntryProgram.edit bits ins x y seed (guard seed).value.2
    have execution (seed : PaperAffineHash.Seed width) :
        PaperRawDispatch.execute bits ins r x y seed (old seed)=
          ⟨view source.bfs (next seed).value,units (guard seed)+units (next seed)+256,0⟩ := by
      rw [PaperRawDispatch.execute,guardReply seed,ite_eq_left idle,native_eta (old seed) source.bfs (hold seed).native]
      rfl
    have finalEq : (PaperEntryProgram.dispatch ins E r x y V order source.bfs hm.2
        (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).value=source.bfs := by
      simp only [PaperEntryProgram.dispatch,ite_eq_left idle]
    dsimp only
    rw [finalEq]
    refine ⟨nr,nc,tr,tc,pr,gpc,?_,?_,?_,by omega,?_,?_⟩
    · refine ⟨⟨?_,?_,?_,?_,invariant.machine.visited,outRep,inRep⟩,?_,invariant.position,invariant.tree,outClosed,inClosed,invariant.labels⟩
      · rw [other .certificate (by decide) (by decide)];exact invariant.machine.certificate
      · exact invariant.machine.closed
      · rw [other .done (by decide) (by decide)];exact invariant.machine.done
      · exact invariant.machine.done_closed
      · rw [other .certificate (by decide) (by decide)];exact invariant.memo
    · intro seed
      rw [execution seed]
      exact ⟨actual seed,native_view _ _⟩
    · intro bank;have h:=growth bank;omega
    · exact ⟨by omega,by omega,by omega⟩
    · have cost : (fun seed => units (PaperRawDispatch.execute bits ins r x y seed (old seed)))=
          (fun seed => units (guard seed)+units (next seed)+256) := by
        funext seed;rw [execution seed];exact Nat.add_zero _
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      simp only [PaperEntryProgram.budget,ite_eq_left idle]
      have gm : PaperAffineHash.mean (fun seed => units (guard seed))≤4194304*PaperAffineHash.samples width := guardMean
      have em : PaperAffineHash.mean (fun seed => units (next seed))≤33554432*PaperAffineHash.samples width := mean
      omega
  · have active : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=false := by
      cases h : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle with
      | false => rfl
      | true => exact False.elim (idle h)
    obtain ⟨pre,post,orderEq,arcEq,keep⟩ := PaperFrontend.active_segment ins E x y _ order hm.2.1.core.core.core.core.globalOrder active
    have segment : PaperStoredRegistration.Model E r V (pre++x::post) source.bfs := by rw [←orderEq];exact hm.2
    have keptEq : order.take ((source.bfs.base.base.base.core.globalOrder.position x).getD 0)=pre++[x] := by
      rw [orderEq];exact PaperRawDispatch.position_room pre post x source.bfs segment.1.core.core.core.core.globalOrder
    have budgetEq : B=PaperActiveJoinSource.budget ins source.graph x y V pre := by
      dsimp only [B,work,PaperActiveJoinSource.budget];rw [keptEq]
    have pivotTime := GlobalOrder.pivot_position source.bfs.base.base.base.core.globalOrder pre post x segment.1.core.core.core.core.globalOrder
    have endpoints := changed_endpoints ins E x y V hs hins arcEq
    have closed := support_closed _ V (support_after ins E x y V V hs (fun _ h => h) hins)
    have edgeLabels : ∀ p v,v∈PaperFirstHitPass.neighbors source.graph.outgoing p → PaperMemberWordModel.Vertex bits v := by
      intro p v hv
      have arc := ((PaperGraphRead.row_inputs source.graph E hm.1).1 p v).mp hv
      exact invariant.labels v (hs p v arc).2
    have checked := PaperCallScratchCache.correct_mean bits ins E r x y source.bfs.tip V pre post
      source.bfs.base.base source.bfs.base.bounds source.graph segment.1.core hm.1 segment.1.bounds segment.2
      hr hn endpoints.2 keep arcEq closed bounds tr tc pr gpc records gc
      (fun seed => (guard seed).value.2) (fun seed => (guardPost seed).1)
      invariant.position invariant.machine.certificate invariant.machine.closed invariant.memo invariant.machine.done invariant.machine.done_closed
      invariant.tree invariant.machine.outgoing invariant.outgoing invariant.machine.incoming invariant.incoming
      limits.width_room limits.bits_room limits.universe_room invariant.labels edgeLabels limits.outgoing_room limits.incoming_room limits.level_room
      (by
        have h:=limits.time_room
        change (source.bfs.base.base.base.core.globalOrder.position x).getD 0+1+B<2^bits at h
        rw [pivotTime] at h
        rw [←budgetEq]
        simp only [Option.getD_some] at h
        omega)
      (by rw [←budgetEq];exact limits.node_room) (by rw [←budgetEq];exact limits.slot_room)
      (by rw [←budgetEq];exact limits.child_room) (by rw [←budgetEq];exact limits.root_room)
      (by intro bank;have h:=limits.dictionary_room bank;rw [←budgetEq];omega)
      (by rw [←budgetEq];exact limits.tree_room) (by rw [←budgetEq];have h:=limits.position_room;omega)
    obtain ⟨nr,nc,nt,nd,np,npc,model,machine,memo,position,tree,actual,growth,positionGrowth,treeGrowth,mean⟩ := checked
    let supported := CircularCore.supported E r V (pre++x::post) source.bfs.base.base segment.1.core
    let stages := PaperCacheJoinSource.context source.bfs.base.base source.bfs.base.bounds supported ins r x y source.bfs.tip source.graph
    let next := fun seed => PaperCacheJoinMean.execute bits ins r x y source.bfs.tip source.bfs.base.base.base.core.globalOrder.count
      source.bfs.base.base.base.core.registered source.bfs.base.base.base.core.machine.base.certificate.next
      source.bfs.base.base.base.core.machine.base.nextSlot source.bfs.base.base.base.core.globalOrder.links source.bfs.base.base.base.rank
      source.bfs.base.bounds seed (guard seed).value.2
    have execution (seed : PaperAffineHash.Seed width) :
        PaperRawDispatch.execute bits ins r x y seed (old seed)=
          ⟨⟨(next seed).value.body.core,(next seed).value.body.boundaries,(old seed).registered,(next seed).value.tip⟩,
            units (guard seed)+units (next seed)+256,0⟩ := by
      rw [PaperRawDispatch.execute,guardReply seed,ite_eq_right idle,native_eta (old seed) source.bfs (hold seed).native]
      rfl
    have finalEq : (PaperEntryProgram.dispatch ins E r x y V order source.bfs hm.2
        (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).value=stages.state := by
      simp only [PaperEntryProgram.dispatch,ite_eq_right idle]
      exact PaperRawDispatch.active_source ins E r x y V order pre post source.bfs source.graph hm.2 segment
    have registeredEq : source.bfs.base.base.base.core.registered=stages.state.base.base.base.core.registered :=
      hm.2.1.core.core.core.core.registered.trans model.1.core.core.core.core.registered.symm
    obtain ⟨outRows,outRowsModel,_⟩ := hm.1.1
    obtain ⟨inRows,inRowsModel,_⟩ := hm.1.2
    have oc := PaperRowWordProgram.correct (width:=width) bits ins x y (records .outgoing) source.graph.outgoing
      outRows (gc .outgoing) invariant.machine.outgoing invariant.outgoing outRowsModel
      (by have h:=limits.width_room;omega) hx hy limits.outgoing_room
    have ic := PaperRowWordProgram.correct (width:=width) bits ins y x (records .incoming) source.graph.incoming
      inRows (gc .incoming) invariant.machine.incoming invariant.incoming inRowsModel
      (by have h:=limits.width_room;omega) hy hx limits.incoming_room
    dsimp only
    rw [finalEq]
    refine ⟨nr,nc,nt,nd,np,npc,⟨machine,memo,position,tree,oc.closed,ic.closed,invariant.labels⟩,?_,?_,?_,?_,?_⟩
    · intro seed
      rw [execution seed]
      have h := actual seed
      exact ⟨h.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,
        h.2.2.2.1,(hold seed).native.2.2.2.2.2.2.1.trans registeredEq,h.2.2.2.2.2.2.2.2.2⟩
    · intro bank;have h:=growth bank;rw [←budgetEq] at h;omega
    · rw [←budgetEq] at positionGrowth;exact positionGrowth
    · rw [←budgetEq] at treeGrowth;exact treeGrowth
    · have cost : (fun seed => units (PaperRawDispatch.execute bits ins r x y seed (old seed)))=
          (fun seed => units (guard seed)+units (next seed)+256) := by
        funext seed;rw [execution seed];exact Nat.add_zero _
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      simp only [PaperEntryProgram.budget,ite_eq_right idle,keptEq]
      have gm : PaperAffineHash.mean (fun seed => units (guard seed))≤4194304*PaperAffineHash.samples width := guardMean
      have nm : PaperAffineHash.mean (fun seed => units (next seed))≤36028797018963968*(PaperActiveJoinSource.budget ins source.graph x y V pre-1)*PaperAffineHash.samples width := by
        simpa only [PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope,Nat.add_sub_cancel] using mean
      have b : 1≤PaperActiveJoinSource.budget ins source.graph x y V pre := by rw [←budgetEq];exact positive
      have boundEq : 1+(remaining V (pre++[x])).length+
          mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) (remaining V (pre++[x]))+
          mass (fun v => (PaperFirstHitPass.neighbors edited.incoming v).length) (remaining V (pre++[x]))=
          PaperActiveJoinSource.budget ins source.graph x y V pre := by
        dsimp only [PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope,edited];omega
      rw [boundEq]
      have scaled := Nat.mul_le_mul_right (PaperAffineHash.samples width) (by omega :
        4194304+36028797018963968*(PaperActiveJoinSource.budget ins source.graph x y V pre-1)+256≤
          1152921504606846976*PaperActiveJoinSource.budget ins source.graph x y V pre)
      apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add gm nm) (Nat.le_refl (PaperAffineHash.samples width*256)))
      rw [Nat.mul_comm (PaperAffineHash.samples width) 256,←Nat.add_mul,←Nat.add_mul]
      exact scaled

end DynamicLexBFS.PaperRawDispatchMean
