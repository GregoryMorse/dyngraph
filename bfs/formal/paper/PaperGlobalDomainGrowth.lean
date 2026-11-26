module
public import PaperFiniteDomainSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D4 necessary dependency of the frozen global Safe target. These are
actual mathematical state-counter bounds. Existing tree/list/dictionary
operation laws are reused; no new backend or per-field encoding is built. -/
namespace DynamicLexBFS.PaperGlobalDomainGrowth
open History Completion CertificateHeap IndexedCost PaperGrowingStored PaperGraphSupport PaperGlobalDomainModel

attribute [local irreducible] PaperActiveCore.rank StoredExecutable.update StoredEnumeration.build
attribute [local irreducible] PaperActiveStored.bucket CircularRawUpdate.update

theorem row_counter (ins : Bool) (graph : CircularIndex.State Nat Nat) (x y : Nat) :
    (PaperGraphIndex.editRow ins graph x y).value.nextId≤graph.nextId+1 := by
  exact PaperRowWordProgram.source_counter ins graph x y

theorem normalize_counters (state : LeafMachine.State Nat) (tip : Nat) :
    (PaperCacheNormalize.normalize state tip).state.base.certificate.next=state.base.certificate.next ∧
      (PaperCacheNormalize.normalize state tip).state.base.nextSlot≤state.base.nextSlot+1 := by
  cases found : state.base.certificate.heap tip with
  | none => simp only [PaperCacheNormalize.normalize,found];exact ⟨True.intro,by omega⟩
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | branch kind time left right => simp only [PaperCacheNormalize.normalize,found];exact ⟨True.intro,by omega⟩
    | done v time => simp only [PaperCacheNormalize.normalize,found];exact ⟨True.intro,by omega⟩
    | cell slot =>
      by_cases zero : slot=0
      · simp only [PaperCacheNormalize.normalize,found,ite_eq_left zero]
        exact ⟨rfl,Nat.le_refl _⟩
      · simp only [PaperCacheNormalize.normalize,found,ite_eq_right zero]
        exact ⟨True.intro,by omega⟩

theorem cleanup_frontier (r : Nat) (visited : Nat → Bool) (xs : List Nat) (tree : CircularTree.State Nat) :
    (PaperBucketProgram.cleanup r visited xs tree).value.children.nextId≤tree.children.nextId+3*xs.length ∧
      (PaperBucketProgram.cleanup r visited xs tree).value.roots.nextId≤tree.roots.nextId+xs.length := by
  induction xs generalizing tree with
  | nil => exact ⟨by change tree.children.nextId≤tree.children.nextId+0;omega,
      by change tree.roots.nextId≤tree.roots.nextId+0;omega⟩
  | cons v rest ih =>
    by_cases seen : visited v=true
    · have tail:=ih tree
      simp only [PaperBucketProgram.cleanup,ite_eq_left seen,List.length_cons]
      exact ⟨by omega,by omega⟩
    · have one:=PaperTreeControllerSource.cleanup_frontier r tree v
      change (PaperTreeEdits.cleanup r tree v).value.children.nextId≤tree.children.nextId+3 ∧
        (PaperTreeEdits.cleanup r tree v).value.roots.nextId≤tree.roots.nextId+1 at one
      have tail:=ih (PaperTreeEdits.cleanup r tree v).value
      simp only [PaperBucketProgram.cleanup,ite_eq_right seen,List.length_cons]
      exact ⟨by omega,by omega⟩

theorem active_tree (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (state : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (model : CircularCore.Model E r V (pre++x::post) state) (graphModel : PaperGraphIndex.Model E graph)
    (root : r∈V) (unique : V.Nodup) (hy : y∈V) (kept : y∉pre++[x]) (changed : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) :
    let hs:=CircularCore.supported E r V (pre++x::post) state model
    let out:=PaperBoundaryJoinSource.body state hs ins r x y graph
    let B:=PaperActiveJoinSource.budget ins graph x y V pre
    out.tree.children.nextId≤state.tree.children.nextId+8*B+16 ∧
      out.tree.roots.nextId≤state.tree.roots.nextId+4*B+8 := by
  let hs:=CircularCore.supported E r V (pre++x::post) state model
  let ctx:=PaperActiveSuffixEntry.context state hs ins r x y graph
  let B:=PaperActiveJoinSource.budget ins graph x y V pre
  let pending:=PaperCleanupTailSource.pending state hs ins r x y graph
  let dead:=PaperCleanupTailSource.stream state hs ins r x y graph
  obtain ⟨distance,reference,established⟩:=PaperActiveSuffixEntry.derive ins E r x y V pre post state graph model graphModel
    root unique hy kept changed closed
  obtain ⟨ref,related,invariant,visits,sorted,rootSelected,residueSubset,deadSubset,deadLength,residueCost,positions,rank⟩:=
    PaperCleanupTailSource.derive ins E r x y V pre post state graph model graphModel root unique hy kept changed closed
  have head:=PaperActiveJoinSource.head_frontier ins r x y state.base.core.globalOrder.position state.tree
    (PaperGraphIndex.edit ins graph x y).value.incoming
  have before:=PaperCleanupTailSource.before_frontier r ctx
  have cleanup:=cleanup_frontier r pending.core.machine.visited dead (PaperCleanupTailSource.before r ctx)
  have shape:=PaperBoundaryJoinSource.body_shape state hs ins r x y graph
  have volume : mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) ctx.suffix+ctx.suffix.length≤
      (remaining V (pre++[x])).length+
      mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) (remaining V (pre++[x])) := established.volume_bound
  have size : (remaining V (pre++[x])).length≤B := by
    dsimp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope]
    omega
  have massBound : mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) ctx.suffix≤B := by
    have formula : B=(remaining V (pre++[x])).length+
        mass (PaperFirstHitSuffixSource.degree ctx.graph.outgoing) (remaining V (pre++[x]))+
        mass (PaperFirstHitSuffixSource.degree ctx.graph.incoming) (remaining V (pre++[x]))+1 := by
      dsimp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope]
      rfl
    omega
  change dead.length≤(remaining V (pre++[x])).length at deadLength
  change ctx.tree.children.nextId≤state.tree.children.nextId+4 ∧ ctx.tree.roots.nextId≤state.tree.roots.nextId+2 at head
  change (PaperBoundaryJoinSource.body state hs ins r x y graph).tree.children.nextId≤state.tree.children.nextId+8*B+16 ∧
    (PaperBoundaryJoinSource.body state hs ins r x y graph).tree.roots.nextId≤state.tree.roots.nextId+4*B+8
  rw [shape.2]
  change (PaperBucketProgram.cleanup r pending.core.machine.visited dead (PaperCleanupTailSource.before r ctx)).value.children.nextId≤
      state.tree.children.nextId+8*B+16 ∧
    (PaperBucketProgram.cleanup r pending.core.machine.visited dead (PaperCleanupTailSource.before r ctx)).value.roots.nextId≤
      state.tree.roots.nextId+4*B+8
  exact ⟨by omega,by omega⟩

theorem active (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (source : PaperStoredRegistration.State Nat) (graph : PaperGraphIndex.State Nat)
    (model : PaperStoredRegistration.Model E r V (pre++x::post) source) (graphModel : PaperGraphIndex.Model E graph)
    (root : r∈V) (unique : V.Nodup) (hy : y∈V) (kept : y∉pre++[x]) (changed : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) :
    let hs:=CircularCore.supported E r V (pre++x::post) source.base.base model.1.core
    let out:=(PaperCacheJoinSource.context source.base.base source.base.bounds hs ins r x y source.tip graph).state
    let B:=PaperActiveJoinSource.budget ins graph x y V pre
    out.base.base.base.core.machine.base.certificate.next≤source.base.base.base.core.machine.base.certificate.next+2*B+2 ∧
      out.base.base.base.core.machine.base.nextSlot≤source.base.base.base.core.machine.base.nextSlot+2*B+3 ∧
      out.base.base.tree.children.nextId≤source.base.base.tree.children.nextId+8*B+16 ∧
      out.base.base.tree.roots.nextId≤source.base.base.tree.roots.nextId+4*B+8 := by
  let hs:=CircularCore.supported E r V (pre++x::post) source.base.base model.1.core
  let stages:=PaperCacheJoinSource.context source.base.base source.base.bounds hs ins r x y source.tip graph
  have machine:=PaperCacheJoinCounters.actual_growth ins E r x y V pre post source.base.base graph
    model.1.core graphModel root unique hy kept changed closed
  have tree:=active_tree ins E r x y V pre post source.base.base graph model.1.core graphModel root unique hy kept changed closed
  have rawMachine:=PaperCacheJoinState.raw_machine source.base.base source.base.bounds hs ins r x y graph
  have rawTree:=congrArg (fun s : CircularCore.State Nat => s.tree)
    (PaperCacheJoinState.raw_shape source.base.base source.base.bounds hs ins r x y graph).2.1
  have normalized:=normalize_counters stages.raw.state.base.base.core.machine stages.down.value
  change stages.state.base.base.base.core.machine.base.certificate.next≤source.base.base.base.core.machine.base.certificate.next+
      2*PaperActiveJoinSource.budget ins graph x y V pre+2 ∧
    stages.state.base.base.base.core.machine.base.nextSlot≤source.base.base.base.core.machine.base.nextSlot+
      2*PaperActiveJoinSource.budget ins graph x y V pre+3 ∧
    stages.state.base.base.tree.children.nextId≤source.base.base.tree.children.nextId+8*PaperActiveJoinSource.budget ins graph x y V pre+16 ∧
    stages.state.base.base.tree.roots.nextId≤source.base.base.tree.roots.nextId+4*PaperActiveJoinSource.budget ins graph x y V pre+8
  have nodeEq : stages.state.base.base.base.core.machine.base.certificate.next=
      stages.raw.state.base.base.core.machine.base.certificate.next := normalized.1
  have slotBound : stages.state.base.base.base.core.machine.base.nextSlot≤
      stages.raw.state.base.base.core.machine.base.nextSlot+1 := normalized.2
  have rawNode:=congrArg (fun m : LeafMachine.State Nat => m.base.certificate.next) rawMachine
  have rawSlot:=congrArg (fun m : LeafMachine.State Nat => m.base.nextSlot) rawMachine
  change stages.raw.state.base.base.core.machine.base.certificate.next=
    (PaperActiveJoinSource.search source.base.base hs ins r x y graph).state.base.certificate.next at rawNode
  change stages.raw.state.base.base.core.machine.base.nextSlot=
    (PaperActiveJoinSource.search source.base.base hs ins r x y graph).state.base.nextSlot at rawSlot
  have node:=machine.1
  have slot:=machine.2
  have childEq : stages.state.base.base.tree.children.nextId=
      (PaperBoundaryJoinSource.body source.base.base hs ins r x y graph).tree.children.nextId :=
    congrArg (fun t : CircularTree.State Nat => t.children.nextId) rawTree.symm
  have rootEq : stages.state.base.base.tree.roots.nextId=
      (PaperBoundaryJoinSource.body source.base.base hs ins r x y graph).tree.roots.nextId :=
    congrArg (fun t : CircularTree.State Nat => t.roots.nextId) rawTree.symm
  exact ⟨by omega,by omega,by have h:=tree.1;omega,by have h:=tree.2;omega⟩

end DynamicLexBFS.PaperGlobalDomainGrowth
