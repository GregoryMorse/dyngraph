module
public import PaperWholeSpaceDispatchActive
public import PaperWholeSpaceDispatchInert
public import PaperRawHistoryModel

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2300000

/-! D4 and LEX:thm:complexity. The raw edit dispatch preserves the
certificate key domain and charges the manuscript's guarded work budget. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open Completion IndexedCost PaperGraphSupport PaperVerifierMeter
open PaperRawHistoryModel

attribute [local irreducible] PaperCachedStored.active PaperEntryProgram.active PaperActiveCache.update

private theorem entry_idle_budget (ins : Bool) (E : Nat → Nat → Bool) (x y : Nat)
    (V order : List Nat) (position : PositionStore.Store Nat) (succ pred : Nat → List Nat)
    (idle : (PaperFrontend.probe ins (E x y) position x y).idle=true) :
    PaperEntryProgram.budget ins E x y V order position succ pred=1 := by
  unfold PaperEntryProgram.budget
  exact ite_eq_left idle

private theorem entry_active_budget (ins : Bool) (E : Nat → Nat → Bool) (x y : Nat)
    (V order : List Nat) (source : PaperGrowingStored.State Nat)
    (active : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=false) :
    let graph := (PaperGraphIndex.edit ins source.graph x y).value
    PaperEntryProgram.budget ins E x y V order source.bfs.base.base.base.core.globalOrder.position
      (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) =
    PaperRawDispatchMean.work ins x y V order source := by
  dsimp only
  unfold PaperEntryProgram.budget
  have changed : ¬(PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=true :=
    fun h => Bool.noConfusion (active.symm.trans h)
  rw [ite_eq_right changed]
  let U := remaining V (order.take ((source.bfs.base.base.base.core.globalOrder.position x).getD 0))
  let graph := (PaperGraphIndex.edit ins source.graph x y).value
  let outgoing := mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) U
  let incoming := mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) U
  change 1+U.length+outgoing+incoming=U.length+outgoing+incoming+1
  omega

private theorem reference_active_entry (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V order : List Nat) (reference : PaperGrowingStored.State Nat)
    (model : PaperGrowingStored.Model E r V order reference)
    (acts : (PaperFrontend.probe ins (E x y) reference.bfs.base.base.base.core.globalOrder.position x y).idle=false) :
    let edited := (PaperGraphIndex.edit ins reference.graph x y).value
    (PaperEntryProgram.dispatch ins E r x y V order reference.bfs model.2
      (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).value =
      (PaperCachedStored.active ins E r x y V order reference.graph reference.bfs model.2).value.2.2.1 := by
  let old := reference.bfs
  let edited := (PaperGraphIndex.edit ins reference.graph x y).value
  let succ := PaperFirstHitPass.neighbors edited.outgoing
  let pred := PaperFirstHitPass.neighbors edited.incoming
  obtain ⟨pre,post,segments,_,_⟩ := PaperFrontend.active_segment ins E x y old.base.base.base.core.globalOrder order
    model.2.1.core.core.core.core.globalOrder acts
  have segment : PaperStoredRegistration.Model E r V (pre++x::post) old := segments ▸ model.2
  have cached := PaperCachedStored.active_eq ins E r x y V order pre post reference.graph old model.2 segment
  have entry := PaperEntryProgram.active_eq ins E r x y V order pre post old model.2 segment succ pred
  have basis : (PaperEntryProgram.dispatch ins E r x y V order old model.2 succ pred).value =
      (PaperEntryProgram.active ins E r x y V order old model.2 succ pred).value.2.1 := by
    unfold PaperEntryProgram.dispatch
    dsimp only
    rw [ite_eq_right (show ¬(PaperFrontend.probe ins (E x y) old.base.base.base.core.globalOrder.position x y).idle=true
      from fun h => Bool.noConfusion (acts.symm.trans h))]
  change (PaperEntryProgram.dispatch ins E r x y V order old model.2 succ pred).value = _
  exact basis.trans ((congrArg (fun out => out.value.2.1) entry).trans
    (congrArg (fun out => out.2.1) cached).symm)

theorem execute_with_agreement {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V order : List Nat) (source : PaperGrowingStored.State Nat)
    (hr : r∈V) (hn : V.Nodup) (support : Support E V) (insert : ins=true → x∈V ∧ y∈V)
    (data : Witness) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed, Represented bits seed data (old seed) source bounds)
    (invariant : PaperWholeSpaceEntry.Invariant bits E r V order source data.records data.position bounds)
    (keys : PaperWholeSpaceEntry.OnlyCertificate bits (data.records .certificate))
    (limits : PaperRawDispatchMean.Limits width bits ins x y V order source data.records data.tree data.position) :
    let graph := (PaperGraphIndex.edit ins source.graph x y).value
    let call := fun seed => execute bits ins r x y seed (old seed)
    let budget := PaperEntryProgram.budget ins E x y V order source.bfs.base.base.base.core.globalOrder.position
      (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming)
    ∃ (selected : List Nat) (next : PaperGrowingStored.State Nat) (returned : Witness),
      next.graph=graph ∧
      PaperWholeSpaceEntry.Invariant bits (Dynamic.update ins E x y) r V selected next returned.records returned.position bounds ∧
      (∀ seed, Represented bits seed returned (call seed).value next bounds) ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (returned.records .certificate) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤1125899906842624*budget*PaperAffineHash.samples width ∧
      PaperTreeCallGrowth.Growth data.tree returned.tree (256*PaperRawDispatchMean.work ins x y V order source) ∧
      ∀ (reference : PaperGrowingStored.State Nat) (model : PaperGrowingStored.Model E r V order reference),
        PaperWholeSpaceHistoryAlignment.Aligned source reference →
        let edited := (PaperGraphIndex.edit ins reference.graph x y).value
        let result := (PaperEntryProgram.dispatch ins E r x y V order reference.bfs model.2
          (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).value
        PaperWholeSpaceHistoryAlignment.Aligned next ⟨edited,result⟩ := by
  let position := source.bfs.base.base.base.core.globalOrder.position
  let graph := (PaperGraphIndex.edit ins source.graph x y).value
  by_cases idle : (PaperFrontend.probe ins (E x y) position x y).idle=true
  · obtain ⟨nr,nc,pc,inv,reply,cost,certificate⟩ :=
      execute_inert_with_certificate bits ins E r x y V order source hr hn support insert idle
        data.tree data.treeCursor data.position data.positionCursor data.records data.cursors bounds old hold invariant
        (by have h := limits.width_room; omega)
        (PaperMemberWordModel.vertex_bound bits x limits.x_label)
        (PaperMemberWordModel.vertex_bound bits y limits.y_label) limits.outgoing_room limits.incoming_room
        (by have h := limits.dictionary_room .outgoing; omega)
        (by have h := limits.dictionary_room .incoming; omega)
        (by have h := limits.position_room; omega)
    refine ⟨order,⟨graph,source.bfs⟩,⟨data.tree,data.treeCursor,data.position,pc,nr,nc⟩,rfl,inv,reply,?_,?_,?_,?_⟩
    · change PaperWholeSpaceEntry.OnlyCertificate bits (nr .certificate)
      rwa [certificate]
    · rw [entry_idle_budget ins E x y V order position _ _ idle, Nat.mul_one]
      exact Nat.le_trans cost (Nat.mul_le_mul_right _ (by decide : 67108864≤1125899906842624))
    · change PaperTreeCallGrowth.Growth data.tree data.tree _
      exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
    · intro reference model same
      have quiet : (PaperFrontend.probe ins (E x y) reference.bfs.base.base.base.core.globalOrder.position x y).idle=true := by
        simpa only [position,same.order] using idle
      simp only [PaperEntryProgram.dispatch,ite_eq_left quiet]
      exact ⟨congrArg (fun g => (PaperGraphIndex.edit ins g x y).value) same.graph,same.order,same.rank,
        same.tree,same.bounds,same.registered,same.tip,same.search⟩
  · have active : (PaperFrontend.probe ins (E x y) position x y).idle=false := by
      cases value : (PaperFrontend.probe ins (E x y) position x y).idle
      · rfl
      · exact False.elim (idle value)
    obtain ⟨selected,next,nt,ntc,np,npc,nr,nc,graphEq,inv,reply,cost,certificate,growth,compare⟩ :=
      execute_active_with_agreement bits ins E r x y V order source hr hn support insert active
        data.tree data.treeCursor data.position data.positionCursor data.records data.cursors bounds old hold invariant limits
    refine ⟨selected,next,⟨nt,ntc,np,npc,nr,nc⟩,graphEq,inv,reply,
      PaperWholeSpaceEntry.keeps_certificate_domain bits (data.records .certificate) (nr .certificate) keys certificate,?_,growth,?_⟩
    · rw [entry_active_budget ins E x y V order source active]
      exact cost
    · intro reference model same
      let old := reference.bfs
      let pos := old.base.base.base.core.globalOrder.position
      let edited := (PaperGraphIndex.edit ins reference.graph x y).value
      let succ := PaperFirstHitPass.neighbors edited.outgoing
      let pred := PaperFirstHitPass.neighbors edited.incoming
      have acts : (PaperFrontend.probe ins (E x y) pos x y).idle=false := by
        simpa only [pos,old,position,same.order] using active
      have published := (compare reference model same).2
      change PaperWholeSpaceHistoryAlignment.Aligned next ⟨edited,
        (PaperEntryProgram.dispatch ins E r x y V order old model.2 succ pred).value⟩
      have packet : (PaperCachedStored.active ins E r x y V order reference.graph old model.2).value.1=edited := by
        unfold PaperCachedStored.active
        rfl
      rw [reference_active_entry ins E r x y V order reference model acts,←packet]
      exact published

theorem execute_with_domain {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V order : List Nat) (source : PaperGrowingStored.State Nat)
    (hr : r∈V) (hn : V.Nodup) (support : Support E V) (insert : ins=true → x∈V ∧ y∈V)
    (data : Witness) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed, Represented bits seed data (old seed) source bounds)
    (invariant : PaperWholeSpaceEntry.Invariant bits E r V order source data.records data.position bounds)
    (keys : PaperWholeSpaceEntry.OnlyCertificate bits (data.records .certificate))
    (limits : PaperRawDispatchMean.Limits width bits ins x y V order source data.records data.tree data.position) :
    let graph := (PaperGraphIndex.edit ins source.graph x y).value
    let call := fun seed => execute bits ins r x y seed (old seed)
    let budget := PaperEntryProgram.budget ins E x y V order source.bfs.base.base.base.core.globalOrder.position
      (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming)
    ∃ (selected : List Nat) (next : PaperGrowingStored.State Nat) (returned : Witness),
      next.graph=graph ∧
      PaperWholeSpaceEntry.Invariant bits (Dynamic.update ins E x y) r V selected next returned.records returned.position bounds ∧
      (∀ seed, Represented bits seed returned (call seed).value next bounds) ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (returned.records .certificate) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤1125899906842624*budget*PaperAffineHash.samples width := by
  obtain ⟨selected,next,returned,graph,invariant,actual,domain,mean,_,_⟩ :=
    execute_with_agreement (width:=width) bits ins E r x y V order source hr hn support insert data
      bounds old hold invariant keys limits
  exact ⟨selected,next,returned,graph,invariant,actual,domain,mean⟩

end DynamicLexBFS.PaperWholeSpaceDispatch
