module
public import PaperWholeSpaceActiveBankJoin
public import PaperWholeSpaceInertSpace
public import PaperWholeSpaceDispatchActive

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! LEX:complexity:certificate_space. The guard and cut lookup preserve
the old key inventories. Their actual returned stores feed the active
replay observer. All intervals use the edited graph size. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open History Completion PaperGraphSupport PaperBankProgram PaperVerifierMeter PaperHashBuckets PaperLinearCursor
open PaperWholeSpaceCorrectionPoints (Within within_append within_mono)
open PaperTimeClausesModel (graphSize)

attribute [local irreducible] PaperRawEntryProgram.probe cut
attribute [local irreducible] PaperRawDispatchMean.work

theorem execute_active_bank_peak {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V order : List Nat) (source : PaperGrowingStored.State Nat) (hr : r∈V) (hn : V.Nodup)
    (support : Support E V) (insert : ins=true → x∈V ∧ y∈V)
    (active : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=false)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : Cursor)
    (records : Records) (cursors : Cursors) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source records pr bounds)
    (limits : PaperRawDispatchMean.Limits width bits ins x y V order source records tr pr)
    (keys : PaperWholeSpaceEntry.OnlyCertificate bits (records .certificate)) :
    ∀ seed, Within (350000*(graphSize (Dynamic.update ins E x y) V+1))
      (executeBankPoints bits ins r x y seed (old seed)) := by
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
  let C := source.bfs.base.base
  let graph := source.graph
  let E' := Dynamic.update ins E x y
  let G := graphSize E' V
  have nextSupport : Support E' V := support_after ins E x y V V support (fun _ h => h) insert
  obtain ⟨live,stored⟩ := segment.stored
  let first := fun seed => (queried seed).value.2.core.fields
  have edgeLabels := PaperInitialSearchFacts.neighbor_labels bits E graph V inv.logical.1 support inv.labels
  have capacity := PaperWholeSpaceEntry.occupied_banks (width:=width) bits E r V order source records pr bounds inv keys
    hr hn support (fun bank => ((hold (PaperAffineHash.sample width 0 0)).fields.banks bank).1.words)
  have bank := PaperWholeSpaceActiveCall.active_bank_peak (width:=width) bits ins E r x y V pre before C graph
    segment.logical.2.1.core inv.logical.1 hr hn ends.2 keep edge closed bounds tr tc pr nc records gc first
    (fun seed => (pivot seed).2.fields) segment.position segment.positionKeys live stored segment.inventory segment.scratch
    segment.doneKeys source.bfs.tip segment.logical.2.2 tip segment.tree segment.outgoing segment.incoming
    segment.outgoingKeys segment.incomingKeys hw limits.bits_room limits.universe_room segment.labels edgeLabels
    limits.outgoing_room limits.incoming_room limits.level_room
    (by
      have time := limits.time_room
      change (pos x).getD 0+1+PaperRawDispatchMean.work ins x y V order source<2^bits at time
      rw [chosenPos,budgetEq,Option.getD_some] at time
      change pre.length+2+B<2^bits
      omega)
    (by simpa only [budgetEq] using limits.node_room) (by simpa only [budgetEq] using limits.slot_room)
    (by simpa only [budgetEq] using limits.child_room) (by simpa only [budgetEq] using limits.root_room)
    (by
      intro b
      have room := limits.dictionary_room b
      change (records b).length+1048576*PaperRawDispatchMean.work ins x y V order source+32<2^(width-2) at room
      rw [budgetEq] at room
      change (records b).length+1048576*B<2^(width-2)
      omega)
    (by simpa only [budgetEq] using limits.tree_room)
    (by have room := limits.position_room; rw [budgetEq] at room; change pr.length+64*B<2^(width-2); omega)
    support nextSupport keys (capacity .certificate) (capacity .done) segment.positionCount
  have certRoom : (records .certificate).length<2^(width-2) := by have h := limits.dictionary_room .certificate; omega
  have liveRoom : (records .done).length<2^(width-2) := by have h := limits.dictionary_room .done; omega
  have prelude := PaperWholeSpaceGuardPeak.prelude_peak bits ins E x y C.tree graph pos inv.logical.1 bounds
    tr tc pr pc records cursors (fun seed => (old seed).core.fields) (fun seed => (hold seed).fields) inv.position
    (PaperWholeSpaceEntry.raw inv).machine.outgoing (by omega) hx hy
    (by have h := limits.dictionary_room .outgoing; omega) positionRoom certRoom liveRoom
  have orderSize : order.length≤V.length := by
    have rooted := inv.logical.2.1.core.core.core.core.rooted
    apply rooted.2.1.length_le_of_subset
    intro u member
    exact reachable_in E r V (support_closed _ _ support) hr u ((rooted.2.2.1 u).mpr member)
  have posKeys := inv.positionCount
  have certSize := capacity .certificate
  have liveSize := capacity .done
  have size : V.length≤G := by
    change V.length≤V.length+Size.arcs E' V
    exact Nat.le_add_right _ _
  have compared : graphSize E V ≤ G+1 := PaperWholeSpaceGraphBounds.old_graph ins E x y V hn
  have preludeCap : 128*(pr.length+(records .certificate).length+(records .done).length+4)≤350000*(G+1) := by omega
  intro seed
  have reply : (guard seed).value.1=false := (replies seed).2.trans active
  have index : (queried seed).value.1=T := by
    change (queried seed).value.1=pre.length+1
    rw [(pivot seed).1]
    change (pos x).getD 0=pre.length+1
    rw [chosenPos,Option.getD_some]
  have word := (pivot seed).2.native
  unfold executeBankPoints
  dsimp only
  simp only [show (PaperRawEntryProgram.probe bits ins x y seed (old seed).core.fields).value.1=false from reply,
    Bool.false_eq_true,ite_false]
  change Within _ (PaperWholeSpaceGuardPeak.prelude bits ins x y seed (old seed).core.fields ++
    activeBankPoints bits ins r x y (queried seed).value.1 (queried seed).value.2.core.count
      (queried seed).value.2.registered (queried seed).value.2.core.nextNode (queried seed).value.2.core.nextSlot
      (queried seed).value.2.tip (queried seed).value.2.core.links seed (first seed))
  rw [index,word.1,word.2.2.1,word.2.2.2.1,word.2.2.2.2.1,word.2.2.2.2.2.2.1,word.2.2.2.2.2.2.2]
  exact within_append (within_mono (prelude seed) preludeCap) (bank seed)

theorem execute_bank_peak {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V order : List Nat) (source : PaperGrowingStored.State Nat) (hr : r∈V) (hn : V.Nodup)
    (support : Support E V) (insert : ins=true → x∈V ∧ y∈V)
    (data : PaperRawHistoryModel.Witness) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawHistoryModel.Represented bits seed data (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source data.records data.position bounds)
    (keys : PaperWholeSpaceEntry.OnlyCertificate bits (data.records .certificate))
    (limits : PaperRawDispatchMean.Limits width bits ins x y V order source data.records data.tree data.position) :
    ∀ seed, Within (350000*(graphSize (Dynamic.update ins E x y) V+1)) (executeBankPoints bits ins r x y seed (old seed)) := by
  let base := source.bfs.base.base.base.core
  let probe := PaperFrontend.probe ins (E x y) base.globalOrder.position x y
  cases b : probe.idle with
  | false =>
    exact execute_active_bank_peak bits ins E r x y V order source hr hn support insert b data.tree data.treeCursor
      data.position data.positionCursor data.records data.cursors bounds old hold inv limits keys
  | true =>
    have peak := inert_dictionary_peak bits ins E r x y V order source hr hn support b data bounds old hold inv keys limits
    let fields := fun seed => (old seed).core.fields
    let checked := fun seed => PaperRawEntryProgram.probe bits ins x y seed (fields seed)
    obtain ⟨_,_,replies,_⟩ := PaperRawEntryProbe.correct_mean bits ins E x y source.bfs.base.base.tree source.graph
      base.globalOrder.position inv.logical.1 bounds data.tree data.treeCursor data.position data.positionCursor
      data.records data.cursors fields (fun seed => (hold seed).fields) inv.position (PaperWholeSpaceEntry.raw inv).machine.outgoing
      (by have h := limits.width_room; omega) (PaperMemberWordModel.vertex_bound bits x limits.x_label)
      (PaperMemberWordModel.vertex_bound bits y limits.y_label)
      (by have h := limits.dictionary_room .outgoing; omega) (by have h := limits.position_room; omega)
    intro seed
    have idle : (checked seed).value.1=true := (replies seed).2.trans b
    have same := (peak seed).2
    simp only [execute,show (PaperRawEntryProgram.probe bits ins x y seed (old seed).core.fields).value.1=true from idle,
      ite_true] at same
    unfold executeBankPoints
    dsimp only
    simp only [show (PaperRawEntryProgram.probe bits ins x y seed (old seed).core.fields).value.1=true from idle,
    ite_true]
    apply within_append (within_mono (peak seed).1 (by omega))
    intro used member
    rw [List.mem_singleton.mp member]
    exact Nat.le_trans same (by omega)

end DynamicLexBFS.PaperWholeSpaceDispatch
