module
public import PaperInitializedDomainModel

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Necessary D4 input-domain dependencies. Reuse the actual initializer,
discovery-row operation law and cache normalization; no second program or
future state, record count, visit budget or total complexity is assumed. -/
namespace DynamicLexBFS.PaperInitializedDomainSource
open History Completion IndexedCost PaperGraphSupport PaperBankProgram
open PaperInitializedDomainModel PaperGlobalDomainModel PaperRawHistoryModel

theorem seed_lengths (graph : PaperGraphIndex.State Nat) (records : Records) (bank : Bank) :
    (PaperInitialSearchSeed.records records bank).length≤inputSize graph records := by
  cases bank <;> simp only [PaperInitialSearchSeed.records,inputSize,List.length_nil] <;> omega

theorem lengths (graph : PaperGraphIndex.State Nat) (V : List Nat) (records : Records) :
    Lengths (envelope graph V records) (initialFootprint graph V records) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro bank
    have bounded:=seed_lengths graph records bank
    change (PaperInitialSearchSeed.records records bank).length+65536*PaperInitialSearchFacts.volume graph V≤envelope graph V records
    unfold envelope
    omega
  · change 32*PaperInitialSearchFacts.volume graph V+2≤envelope graph V records
    unfold envelope
    omega
  · change 32*PaperInitialSearchFacts.volume graph V+2≤envelope graph V records
    unfold envelope
    omega
  · change 32*PaperInitialSearchFacts.volume graph V+2≤envelope graph V records
    unfold envelope
    omega
  · change PaperInitialSearchFacts.volume graph V≤envelope graph V records
    unfold envelope
    omega

theorem discovery_frontier (r : Nat) (succ : Nat → List Nat) (order : List Nat) (tree : CircularTree.State Nat) :
    (PaperInitialTree.run r succ order tree).value.children.nextId≤tree.children.nextId+
      4*mass (fun v => (succ v).length) order ∧
    (PaperInitialTree.run r succ order tree).value.roots.nextId≤tree.roots.nextId+
      2*mass (fun v => (succ v).length) order := by
  induction order generalizing tree with
  | nil => exact ⟨by change tree.children.nextId≤tree.children.nextId+0;omega,
      by change tree.roots.nextId≤tree.roots.nextId+0;omega⟩
  | cons p rest ih =>
    have first:=PaperInitialDiscoveryRow.frontier r p (succ p) tree
    have tail:=ih (PaperInitialTree.row r p (succ p) tree).value
    change (PaperInitialTree.run r succ rest (PaperInitialTree.row r p (succ p) tree).value).value.children.nextId≤
        tree.children.nextId+4*mass (fun v => (succ v).length) (p::rest) ∧
      (PaperInitialTree.run r succ rest (PaperInitialTree.row r p (succ p) tree).value).value.roots.nextId≤
        tree.roots.nextId+2*mass (fun v => (succ v).length) (p::rest)
    simp only [mass]
    exact ⟨by omega,by omega⟩

theorem tree_counters (E : Nat → Nat → Bool) (r : Nat) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : Support E V) (root : r∈V) (unique : V.Nodup) :
    let source:=PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r V
    source.state.base.base.tree.children.nextId≤4*PaperInitialSearchFacts.volume graph V ∧
      source.state.base.base.tree.roots.nextId≤2*PaperInitialSearchFacts.volume graph V := by
  let succ:=PaperFirstHitPass.neighbors graph.outgoing
  let pred:=PaperFirstHitPass.neighbors graph.incoming
  let selected:=(InitialSearch.search succ pred r V).suffix
  let source:=PaperCachedInitialize.create succ pred r V
  let B:=PaperInitialSearchFacts.volume graph V
  have semantic:=PaperInitialSearchFacts.semantic E r V graph hg support root unique
  have order : RootedOrder E r V selected := semantic.1
  have subset : selected⊆V := by
    intro v hv
    exact reachable_in E r V (support_closed E V support) root v ((order.2.2.1 v).mpr hv)
  have selectedMass:=AuxMass.mass_subset (fun v => (succ v).length) selected V order.2.1 subset
  have total : mass (fun v => (succ v).length) V≤B := by
    change mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) V≤B
    dsimp only [B,PaperInitialSearchFacts.volume,PaperLexCore.initialWork]
    omega
  have grown:=discovery_frontier r succ selected (PaperInitialTree.initial r).value
  have child0 : (PaperInitialTree.initial r).value.children.nextId=0 := rfl
  have root0 : (PaperInitialTree.initial r).value.roots.nextId=0 := rfl
  rw [child0,root0] at grown
  have tree : source.state.base.base.tree=
      (PaperInitialTree.run r succ selected (PaperInitialTree.initial r).value).value := PaperInitializerSource.tree succ pred r V
  change source.state.base.base.tree.children.nextId≤4*B ∧ source.state.base.base.tree.roots.nextId≤2*B
  rw [tree]
  exact ⟨by have h:=grown.1;omega,by have h:=grown.2;omega⟩

theorem counters (E : Nat → Nat → Bool) (r : Nat) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : Support E V) (root : r∈V) (unique : V.Nodup)
    (records : Records) :
    Counters (envelope graph V records)
      ⟨graph,(PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
        (PaperFirstHitPass.neighbors graph.incoming) r V).state⟩ := by
  let succ:=PaperFirstHitPass.neighbors graph.outgoing
  let pred:=PaperFirstHitPass.neighbors graph.incoming
  let searched:=InitialSearch.search succ pred r V
  let walked:=PaperActiveCache.descend searched.state.base.certificate.heap (V.length+3)
    (PaperCacheWalk.rootHandle searched.state r)
  let source:=PaperCachedInitialize.create succ pred r V
  let B:=PaperInitialSearchFacts.volume graph V
  have searchedBounds:=PaperInitializerDomains.search_counters E r V graph hg root unique
  have normalized:=PaperGlobalDomainGrowth.normalize_counters searched.state walked.value
  have machine:=PaperInitializerSource.machine succ pred r V
  have nodeEq : source.state.base.base.base.core.machine.base.certificate.next=searched.state.base.certificate.next :=
    (congrArg (fun m : LeafMachine.State Nat => m.base.certificate.next) machine).trans normalized.1
  have slotEq : source.state.base.base.base.core.machine.base.nextSlot=
      (PaperCacheNormalize.normalize searched.state walked.value).state.base.nextSlot :=
    congrArg (fun m : LeafMachine.State Nat => m.base.nextSlot) machine
  have nodeBound : source.state.base.base.base.core.machine.base.certificate.next≤4*B+6 := by
    rw [nodeEq]
    exact searchedBounds.1
  have slotBound : source.state.base.base.base.core.machine.base.nextSlot≤2*B+4 := by
    rw [slotEq]
    have first : searched.state.base.nextSlot≤2*B+3 := searchedBounds.2
    have second:=normalized.2
    omega
  have tree:=tree_counters E r V graph hg support root unique
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change graph.outgoing.nextId≤envelope graph V records
    unfold envelope inputSize
    omega
  · change graph.incoming.nextId≤envelope graph V records
    unfold envelope inputSize
    omega
  · change source.state.base.base.base.core.machine.base.certificate.next≤envelope graph V records
    unfold envelope
    change source.state.base.base.base.core.machine.base.certificate.next≤inputSize graph records+65536*B+256
    omega
  · change source.state.base.base.base.core.machine.base.nextSlot≤envelope graph V records
    unfold envelope
    change source.state.base.base.base.core.machine.base.nextSlot≤inputSize graph records+65536*B+256
    omega
  · change source.state.base.base.tree.children.nextId≤envelope graph V records
    have h : source.state.base.base.tree.children.nextId≤4*B := tree.1
    unfold envelope
    change source.state.base.base.tree.children.nextId≤inputSize graph records+65536*B+256
    omega
  · change source.state.base.base.tree.roots.nextId≤envelope graph V records
    have h : source.state.base.base.tree.roots.nextId≤2*B := tree.2
    unfold envelope
    change source.state.base.base.tree.roots.nextId≤inputSize graph records+65536*B+256
    omega

theorem volume_bound (E : Nat → Nat → Bool) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : Support E V) :
    PaperInitialSearchFacts.volume graph V≤degreeBudget V.length := by
  have outgoing:=PaperFiniteDomainSource.mass_bound (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) V V.length
    (fun v _ => (PaperFiniteDomainSource.rows E V graph hg support v).1)
  have incoming:=PaperFiniteDomainSource.mass_bound (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) V V.length
    (fun v _ => (PaperFiniteDomainSource.rows E V graph hg support v).2)
  unfold PaperInitialSearchFacts.volume PaperLexCore.initialWork degreeBudget
  omega

end DynamicLexBFS.PaperInitializedDomainSource
