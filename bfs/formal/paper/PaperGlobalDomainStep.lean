module
public import PaperGlobalDomainGrowth

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D4 global-domain dependency: each actual registered/inert/active API
step has derived counter growth. The envelope is not a total-cost premise. -/
namespace DynamicLexBFS.PaperGlobalDomainStep
open History Completion IndexedCost PaperGrowingStored PaperGraphSupport PaperGlobalDomainModel

attribute [local irreducible] PaperEntryProgram.active PaperActiveCore.rank StoredExecutable.update StoredEnumeration.build

theorem registrations (H : Nat) (graph : PaperGraphIndex.State Nat) (source : PaperStoredRegistration.State Nat)
    (vertices : List Nat) (counts : Counters H ⟨graph,source⟩) :
    Counters (H+2*vertices.length) ⟨graph,PaperRegistrationBatchSource.apply source vertices⟩ := by
  have growth:=PaperRegistrationBatchSource.growth source vertices
  have frame:=PaperRawEntryFacts.outside source vertices
  have tree:=frame.2.2.1
  refine ⟨by have h:=counts.outgoing;first | (dsimp only at *; omega) | omega,by have h:=counts.incoming;first | (dsimp only at *; omega) | omega,
    by have h:=counts.nodes;have g:=growth.1;first | (dsimp only at *; omega) | omega,
    by have h:=counts.slots;have g:=growth.2.1;first | (dsimp only at *; omega) | omega,?_,?_⟩
  · change (PaperRegistrationBatchSource.apply source vertices).base.base.tree.children.nextId≤H+2*vertices.length
    rw [tree]
    have h:=counts.children
    first | (dsimp only at *; omega) | omega
  · change (PaperRegistrationBatchSource.apply source vertices).base.base.tree.roots.nextId≤H+2*vertices.length
    rw [tree]
    have h:=counts.roots
    first | (dsimp only at *; omega) | omega

theorem dispatch (H : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V order : List Nat)
    (source : PaperGrowingStored.State Nat) (model : Model E r V order source)
    (root : r∈V) (unique : V.Nodup) (support : Support E V)
    (endpoints : ins=true → x∈V ∧ y∈V) (counts : Counters H source) :
    let graph:=(PaperGraphIndex.edit ins source.graph x y).value
    let next:=(PaperEntryProgram.dispatch ins E r x y V order source.bfs model.2
      (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming)).value
    Counters (H+16*PaperRawDispatchMean.work ins x y V order source+16) ⟨graph,next⟩ := by
  let graph:=(PaperGraphIndex.edit ins source.graph x y).value
  let B:=PaperRawDispatchMean.work ins x y V order source
  have outgoing:=PaperGlobalDomainGrowth.row_counter ins source.graph.outgoing x y
  have incoming:=PaperGlobalDomainGrowth.row_counter ins source.graph.incoming y x
  have positive : 1≤B := by dsimp only [B,PaperRawDispatchMean.work,PaperStoredSearchMean.envelope];first | (dsimp only at *; omega) | omega
  have out : graph.outgoing.nextId≤H+16*B+16 := by have h:=counts.outgoing;change graph.outgoing.nextId≤source.graph.outgoing.nextId+1 at outgoing;first | (dsimp only at *; omega) | omega
  have inc : graph.incoming.nextId≤H+16*B+16 := by have h:=counts.incoming;change graph.incoming.nextId≤source.graph.incoming.nextId+1 at incoming;first | (dsimp only at *; omega) | omega
  by_cases idle : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=true
  · dsimp only
    simp only [PaperEntryProgram.dispatch,ite_eq_left idle]
    exact ⟨out,inc,by have h:=counts.nodes;first | (dsimp only at *; omega) | omega,by have h:=counts.slots;first | (dsimp only at *; omega) | omega,
      by have h:=counts.children;first | (dsimp only at *; omega) | omega,by have h:=counts.roots;first | (dsimp only at *; omega) | omega⟩
  · have live : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=false := by
      cases found : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle with
      | false => rfl
      | true => exact False.elim (idle found)
    obtain ⟨pre,post,orderEq,changed,kept⟩:=PaperFrontend.active_segment ins E x y _ order
      model.2.1.core.core.core.core.globalOrder live
    have segment : PaperStoredRegistration.Model E r V (pre++x::post) source.bfs := by rw [←orderEq];exact model.2
    have hy:=(changed_endpoints ins E x y V support endpoints changed).2
    have closed:=support_closed _ _ (support_after ins E x y V V support (fun _ h => h) endpoints)
    let hs:=CircularCore.supported E r V (pre++x::post) source.bfs.base.base segment.1.core
    let stages:=PaperCacheJoinSource.context source.bfs.base.base source.bfs.base.bounds hs ins r x y source.bfs.tip source.graph
    have growth:=PaperGlobalDomainGrowth.active ins E r x y V pre post source.bfs source.graph segment model.1
      root unique hy kept changed closed
    have sourceEq:=PaperRawDispatch.active_source ins E r x y V order pre post source.bfs source.graph model.2 segment
    have take:=PaperRawDispatch.position_room pre post x source.bfs segment.1.core.core.core.core.globalOrder
    have sameBudget : B=PaperActiveJoinSource.budget ins source.graph x y V pre := by
      dsimp only [B,PaperRawDispatchMean.work]
      rw [orderEq,take]
      rfl
    rw [←sameBudget] at growth
    change stages.state.base.base.base.core.machine.base.certificate.next≤source.bfs.base.base.base.core.machine.base.certificate.next+2*B+2 ∧
      stages.state.base.base.base.core.machine.base.nextSlot≤source.bfs.base.base.base.core.machine.base.nextSlot+2*B+3 ∧
      stages.state.base.base.tree.children.nextId≤source.bfs.base.base.tree.children.nextId+8*B+16 ∧
      stages.state.base.base.tree.roots.nextId≤source.bfs.base.base.tree.roots.nextId+4*B+8 at growth
    dsimp only
    simp only [PaperEntryProgram.dispatch,ite_eq_right idle]
    rw [sourceEq]
    refine ⟨out,inc,?_,?_,?_,?_⟩
    · change stages.state.base.base.base.core.machine.base.certificate.next≤H+16*B+16
      have h:=counts.nodes;have g:=growth.1;omega
    · change stages.state.base.base.base.core.machine.base.nextSlot≤H+16*B+16
      have h:=counts.slots;have g:=growth.2.1;omega
    · change stages.state.base.base.tree.children.nextId≤H+16*B+16
      have h:=counts.children;have g:=growth.2.2.1;omega
    · change stages.state.base.base.tree.roots.nextId≤H+16*B+16
      have h:=counts.roots;have g:=growth.2.2.2;omega

theorem step (H : Nat) (action : Action Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source) (root : r∈V) (unique : V.Nodup)
    (support : Support E V) (counts : Counters H source) :
    Counters (H+16*PaperRawEntryModel.budget action V order source+32)
      (PaperGrowingStored.step action E r V order source model root unique support).value := by
  cases action with
  | register v =>
    have added:=registrations H source.graph source.bfs [v] counts
    have same:= (PaperRegistrationProgram.ensure_refines source.bfs v).1
    change Counters (H+16*1+32) ⟨source.graph,(PaperRegistrationProgram.ensure source.bfs v).value⟩
    rw [same]
    have sized : H+2*[v].length≤H+16*1+32 := by simp only [List.length_singleton];omega
    exact ⟨Nat.le_trans added.outgoing sized,Nat.le_trans added.incoming sized,
      Nat.le_trans added.nodes sized,Nat.le_trans added.slots sized,
      Nat.le_trans added.children sized,Nat.le_trans added.roots sized⟩
  | arc ins x y =>
    let vertices:=if ins then [x,y] else []
    let prepared:=PaperRegistrationBatchSource.apply source.bfs vertices
    let W:=PaperRegistrationBatchSource.universe V vertices
    let next : State Nat:=⟨source.graph,prepared⟩
    have corrected:=PaperEndpointRegistration.prepare_correct ins E r x y V order source.bfs model.2 root unique support
    have preparedEq:=PaperRawEntryFacts.prepared_apply ins source.bfs x y
    have universeEq:=PaperRawEntryFacts.prepared_universe ins V x y
    change prepared=(PaperEndpointRegistration.prepare ins source.bfs x y).1 at preparedEq
    change W=PaperEndpointRegistration.preparedVertices ins V x y at universeEq
    have nextModel : Model E r W order next := ⟨model.1,PaperRegistrationBatchSource.correct E r V order vertices source.bfs model.2 root unique support⟩
    have size : vertices.length≤2 := by cases ins <;> simp [vertices]
    have grown:=registrations H source.graph source.bfs vertices counts
    have nextCounts : Counters (H+4) next :=
      ⟨Nat.le_trans grown.outgoing (by first | (dsimp only at *; omega) | omega),Nat.le_trans grown.incoming (by first | (dsimp only at *; omega) | omega),
        Nat.le_trans grown.nodes (by first | (dsimp only at *; omega) | omega),Nat.le_trans grown.slots (by first | (dsimp only at *; omega) | omega),
        Nat.le_trans grown.children (by first | (dsimp only at *; omega) | omega),Nat.le_trans grown.roots (by first | (dsimp only at *; omega) | omega)⟩
    have wRoot : r∈W := by rw [universeEq];exact corrected.2.1
    have wUnique : W.Nodup := by rw [universeEq];exact corrected.2.2.1
    have wSupport : Support E W := by rw [universeEq];exact corrected.2.2.2.1
    have wEndpoints : ins=true → x∈W ∧ y∈W := by rw [universeEq];exact corrected.2.2.2.2.1
    have run:=dispatch (H+4) ins E r x y W order next nextModel wRoot wUnique wSupport wEndpoints nextCounts
    have sameBudget : PaperRawDispatchMean.work ins x y W order next=PaperRawEntryModel.budget (.arc ins x y) V order source :=
      PaperRawEntryLimits.prepared_work ins x y V order source
    rw [sameBudget] at run
    have same : (PaperGrowingStored.step (.arc ins x y) E r V order source model root unique support).value=
        ⟨(PaperGraphIndex.edit ins source.graph x y).value,
          (PaperEntryProgram.dispatch ins E r x y W order prepared nextModel.2
            (PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins source.graph x y).value.outgoing)
            (PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins source.graph x y).value.incoming)).value⟩ := by
      change (PaperGrowingStored.arc ins E r x y V order source model root unique support).value=_
      rw [PaperGrowingStored.arc_same]
      simp only [PaperAllEntry.arcStep,(PaperRegistrationProgram.prepare_refines ins source.bfs x y).1,←preparedEq,←universeEq]
    rw [same]
    exact ⟨Nat.le_trans run.outgoing (by first | (dsimp only at *; omega) | omega),Nat.le_trans run.incoming (by first | (dsimp only at *; omega) | omega),
      Nat.le_trans run.nodes (by first | (dsimp only at *; omega) | omega),Nat.le_trans run.slots (by first | (dsimp only at *; omega) | omega),
      Nat.le_trans run.children (by first | (dsimp only at *; omega) | omega),Nat.le_trans run.roots (by first | (dsimp only at *; omega) | omega)⟩

end DynamicLexBFS.PaperGlobalDomainStep
