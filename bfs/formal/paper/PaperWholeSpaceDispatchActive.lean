module
public import PaperWholeSpaceDispatch
public import PaperWholeSpaceDispatchExecution
public import PaperRawDispatchMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! D4 / LEX:thm:correct and LEX:thm:complexity. The actual guard and
pivot lookup feed the release-aware active call. Derive its decomposition
and word margins from the same old entry limits as the accepted history. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open History Completion PaperGraphSupport PaperBankProgram PaperVerifierMeter PaperHashBuckets PaperLinearCursor

attribute [local irreducible] PaperRawEntryProgram.probe cut PaperWholeSpaceActivePublish.execute
attribute [local irreducible] PaperCachedStored.active PaperRawDispatchMean.work

theorem execute_active_with_agreement {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V order : List Nat) (source : PaperGrowingStored.State Nat) (hr : r∈V) (hn : V.Nodup)
    (support : Support E V) (insert : ins=true → x∈V ∧ y∈V)
    (active : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=false)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : Cursor)
    (records : Records) (cursors : Cursors) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source records pr bounds)
    (limits : PaperRawDispatchMean.Limits width bits ins x y V order source records tr pr) :
    let call := fun seed => execute bits ins r x y seed (old seed)
    ∃ (selected : List Nat) (next : PaperGrowingStored.State Nat) (nt : PaperTreeWordState.Records)
      (ntc : PaperTreeWordState.Cursors) (np : List Entry) (npc : Cursor) (nr : Records) (nc : Cursors),
      next.graph=(PaperGraphIndex.edit ins source.graph x y).value ∧
      PaperWholeSpaceEntry.Invariant bits (Dynamic.update ins E x y) r V selected next nr np bounds ∧
      (∀ seed,PaperRawEntryModel.Represented bits seed nt ntc np npc nr nc (call seed).value next bounds) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤1125899906842624*
        PaperRawDispatchMean.work ins x y V order source*PaperAffineHash.samples width ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (nr .certificate) ∧
      PaperTreeCallGrowth.Growth tr nt (256*PaperRawDispatchMean.work ins x y V order source) ∧
      ∀ (reference : PaperGrowingStored.State Nat) (model : PaperGrowingStored.Model E r V order reference),
        PaperWholeSpaceHistoryAlignment.Aligned source reference →
        let out := (PaperCachedStored.active ins E r x y V order reference.graph reference.bfs model.2).value
        selected=order.take ((source.bfs.base.base.base.core.globalOrder.position x).getD 0)++out.2.1 ∧
        PaperWholeSpaceHistoryAlignment.Aligned next ⟨out.1,out.2.2.1⟩ := by
  let base := source.bfs.base.base.base.core
  let pos := base.globalOrder.position
  let guard := fun seed => PaperRawEntryProgram.probe bits ins x y seed (old seed).core.fields
  let ready := fun seed => {(old seed) with core := {(old seed).core with fields := (guard seed).value.2}}
  let queried := fun seed => cut bits x seed (ready seed)
  have hw := limits.width_room
  have hx := PaperMemberWordModel.vertex_bound bits x limits.x_label
  have hy := PaperMemberWordModel.vertex_bound bits y limits.y_label
  have positionRoom : pr.length+1<2^(width-2) := by have h:=limits.position_room;omega
  obtain ⟨gc,gpc,replies,guardMean⟩ := PaperRawEntryProbe.correct_mean bits ins E x y
    source.bfs.base.base.tree source.graph pos inv.logical.1 bounds tr tc pr pc records cursors
    (fun seed => (old seed).core.fields) (fun seed => (hold seed).fields) inv.position (PaperWholeSpaceEntry.raw inv).machine.outgoing
    (by omega) hx hy (by have h:=limits.dictionary_room .outgoing;omega) positionRoom
  have represented (seed : PaperAffineHash.Seed width) :
      PaperRawEntryModel.Represented bits seed tr tc pr gpc records gc (ready seed) source bounds :=
    ⟨(replies seed).1,(hold seed).native⟩
  obtain ⟨nc,pivot,queryMean⟩ := cut_returns bits x source bounds tr tc pr gpc records gc ready represented inv.position
    (by omega) hx positionRoom
  obtain ⟨pre,before,orderEq,edge,keep⟩ :=
    PaperFrontend.active_segment ins E x y base.globalOrder order inv.logical.2.1.core.core.core.core.globalOrder active
  have segment : PaperWholeSpaceEntry.Invariant bits E r V (pre++x::before) source records pr bounds :=
    orderEq ▸ inv
  let T := pre.length+1
  let B := PaperActiveJoinSource.budget ins source.graph x y V pre
  have chosen := GlobalOrder.pivot_position base.globalOrder pre before x segment.logical.2.1.core.core.core.core.globalOrder
  have chosenPos : pos x = some (pre.length+1) := chosen
  have keptPrefix : order.take ((pos x).getD 0)=pre++[x] := by
    rw [orderEq]
    exact PaperRawDispatch.position_room pre before x source.bfs segment.logical.2.1.core.core.core.core.globalOrder
  have budgetEq : PaperRawDispatchMean.work ins x y V order source=B := by
    unfold PaperRawDispatchMean.work
    change PaperStoredSearchMean.envelope (PaperGraphIndex.edit ins source.graph x y).value V
      (order.take ((pos x).getD 0)) =
      PaperStoredSearchMean.envelope (PaperGraphIndex.edit ins source.graph x y).value V (pre++[x])
    rw [keptPrefix]
  have ends := changed_endpoints ins E x y V support insert edge
  have closed := support_closed _ V (support_after ins E x y V V support (fun _ h => h) insert)
  have tip := (PaperRegistrationDomain.cache_domains bits E r V order source.bfs inv.logical.2 (PaperWholeSpaceEntry.raw inv).machine.closed).1
  let changed := fun seed => PaperWholeSpaceActivePublish.execute bits ins r x y T base.globalOrder.count base.registered
    base.machine.base.certificate.next base.machine.base.nextSlot source.bfs.tip base.globalOrder.links
    source.bfs.base.base.base.rank source.bfs.base.bounds seed (queried seed).value.2.core.fields
  obtain ⟨after,dead,next,nr,fc,np,npc,nt,ntc,graph,invariant,removed,returned,bodyMean,certificateFrame,growth,compare⟩ :=
    PaperWholeSpaceActivePublish.execute_with_agreement bits ins E r x y V pre before source hr hn ends.2 keep edge closed support
      records gc pr nc tr tc bounds (fun seed => (queried seed).value.2) (fun seed => (pivot seed).2)
      segment hw limits.bits_room limits.universe_room tip limits.outgoing_room limits.incoming_room limits.level_room
      (by
        have time := limits.time_room
        change (pos x).getD 0+1+PaperRawDispatchMean.work ins x y V order source<2^bits at time
        rw [chosenPos,budgetEq,Option.getD_some] at time
        change pre.length+2+B<2^bits
        omega)
      (by simpa only [budgetEq] using limits.node_room) (by simpa only [budgetEq] using limits.slot_room)
      (by simpa only [budgetEq] using limits.child_room) (by simpa only [budgetEq] using limits.root_room)
      (by
        intro bank
        have room := limits.dictionary_room bank
        change (records bank).length+1048576*PaperRawDispatchMean.work ins x y V order source+32<2^(width-2) at room
        rw [budgetEq] at room
        change (records bank).length+1048576*B<2^(width-2)
        omega)
      (by simpa only [budgetEq] using limits.tree_room)
      (by
        have room := limits.position_room
        rw [budgetEq] at room
        change pr.length+64*B<2^(width-2)
        omega)
  have execution (seed : PaperAffineHash.Seed width) :
      execute bits ins r x y seed (old seed) =
        ⟨PaperWholeSpaceActivePublish.toEntry base.registered (changed seed).value,
          units (guard seed)+units (queried seed)+units (changed seed)+256,0⟩ := by
    have reply : (PaperRawEntryProgram.probe bits ins x y seed (old seed).core.fields).value.1=false :=
      (replies seed).2.trans active
    have index : (queried seed).value.1=T := by
      change (queried seed).value.1=pre.length+1
      rw [(pivot seed).1]
      change (pos x).getD 0=pre.length+1
      rw [chosenPos,Option.getD_some]
    exact active_execution bits ins r x y T seed (old seed) source.bfs reply index (pivot seed).2.native
  refine ⟨(pre++[x])++after,next,nt,ntc,np,npc,nr,fc,graph,invariant,?_,?_,certificateFrame,(by rw [budgetEq]; exact growth),?_⟩
  · intro seed
    dsimp only
    rw [execution seed]
    exact (returned seed).1
  · have cost : (fun seed => units (execute bits ins r x y seed (old seed))) =
        (fun seed => units (guard seed)+units (queried seed)+units (changed seed)+256) := by
      funext seed
      rw [execution seed]
      exact Nat.add_zero _
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,budgetEq]
    have positive : 1≤B := by simp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope]; omega
    have floor : PaperAffineHash.samples width≤B*PaperAffineHash.samples width := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (PaperAffineHash.samples width) positive
    have guardBound : PaperAffineHash.mean (fun seed => units (guard seed))≤4194304*PaperAffineHash.samples width := guardMean
    have queryBound : PaperAffineHash.mean (fun seed => units (queried seed))≤1048576*PaperAffineHash.samples width := queryMean
    change PaperAffineHash.mean (fun seed => units (changed seed))≤562949953421312*B*PaperAffineHash.samples width at bodyMean
    simp only [Nat.mul_assoc] at bodyMean ⊢
    omega
  · intro reference model same
    have segmented : PaperGrowingStored.Model E r V (pre++x::before) reference := orderEq ▸ model
    have matched := compare reference segmented same
    have referenceCall : (PaperCachedStored.active ins E r x y V order reference.graph reference.bfs model.2).value =
        (PaperCachedStored.active ins E r x y V (pre++x::before) reference.graph reference.bfs segmented.2).value := by
      subst order
      rfl
    dsimp only
    rw [referenceCall, keptPrefix]
    exact ⟨congrArg (fun tail => (pre++[x])++tail) matched.1,matched.2⟩

theorem execute_active_with_certificate_frame {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V order : List Nat) (source : PaperGrowingStored.State Nat) (hr : r∈V) (hn : V.Nodup)
    (support : Support E V) (insert : ins=true → x∈V ∧ y∈V)
    (active : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=false)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : Cursor)
    (records : Records) (cursors : Cursors) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source records pr bounds)
    (limits : PaperRawDispatchMean.Limits width bits ins x y V order source records tr pr) :
    let call := fun seed => execute bits ins r x y seed (old seed)
    ∃ (selected : List Nat) (next : PaperGrowingStored.State Nat) (nt : PaperTreeWordState.Records)
      (ntc : PaperTreeWordState.Cursors) (np : List Entry) (npc : Cursor) (nr : Records) (nc : Cursors),
      next.graph=(PaperGraphIndex.edit ins source.graph x y).value ∧
      PaperWholeSpaceEntry.Invariant bits (Dynamic.update ins E x y) r V selected next nr np bounds ∧
      (∀ seed,PaperRawEntryModel.Represented bits seed nt ntc np npc nr nc (call seed).value next bounds) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤1125899906842624*
        PaperRawDispatchMean.work ins x y V order source*PaperAffineHash.samples width ∧
       PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (nr .certificate) := by
  obtain ⟨selected,next,nt,ntc,np,npc,nr,nc,graph,invariant,returned,mean,certificate,_,_⟩ :=
    execute_active_with_agreement (width:=width) bits ins E r x y V order source hr hn support
      insert active tr tc pr pc records cursors bounds old hold inv limits
  exact ⟨selected,next,nt,ntc,np,npc,nr,nc,graph,invariant,returned,mean,certificate⟩

theorem execute_active_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V order : List Nat) (source : PaperGrowingStored.State Nat) (hr : r∈V) (hn : V.Nodup)
    (support : Support E V) (insert : ins=true → x∈V ∧ y∈V)
    (active : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=false)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : Cursor)
    (records : Records) (cursors : Cursors) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source records pr bounds)
    (limits : PaperRawDispatchMean.Limits width bits ins x y V order source records tr pr) :
    let call := fun seed => execute bits ins r x y seed (old seed)
    ∃ (selected : List Nat) (next : PaperGrowingStored.State Nat) (nt : PaperTreeWordState.Records)
      (ntc : PaperTreeWordState.Cursors) (np : List Entry) (npc : Cursor) (nr : Records) (nc : Cursors),
      next.graph=(PaperGraphIndex.edit ins source.graph x y).value ∧
      PaperWholeSpaceEntry.Invariant bits (Dynamic.update ins E x y) r V selected next nr np bounds ∧
      (∀ seed,PaperRawEntryModel.Represented bits seed nt ntc np npc nr nc (call seed).value next bounds) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤1125899906842624*
        PaperRawDispatchMean.work ins x y V order source*PaperAffineHash.samples width := by
  obtain ⟨selected,next,nt,ntc,np,npc,nr,nc,graph,invariant,returned,mean,_⟩ :=
    execute_active_with_certificate_frame (width:=width) bits ins E r x y V order source hr hn support
      insert active tr tc pr pc records cursors bounds old hold inv limits
  exact ⟨selected,next,nt,ntc,np,npc,nr,nc,graph,invariant,returned,mean⟩

end DynamicLexBFS.PaperWholeSpaceDispatch
