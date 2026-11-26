module
public import OrdinaryBFSIndexedEmission
public import OrdinaryBFSCountedChildren

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24 and BFS:revised:accounting. Execute the stored child chain
and pending row separately. The child cursor reads the next link from
the edited state after each emission. The pending traversal charges
each row item and writes the changed child counts when requested. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedInsertionRuns
open OrdinaryBFSIndexedEmission OrdinaryBFSParentBody OrdinaryBFSInsertionQueues
open OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSLiveChildChain OrdinaryBFSParentLoop OrdinaryBFSCountedChildren OrdinaryBFSRowCounts
variable {α : Type} [DecidableEq α]

structure Run (α : Type) where
  body : IndexedBody α
  sizes : α → Nat
  parents : Nat
  children : Nat
  adjacency : Nat
  units : Nat

structure Matches (s : Run α) (old : Result α) : Prop where
  model : BodyMatch s.body old.state
  marked : Marked old.state.queues
  children : s.children = old.childVisits
  adjacency : s.adjacency = old.adjacencyVisits

def empty (s : IndexedBody α) (sizes : α → Nat) (units : Nat) : Run α :=
  ⟨s,sizes,0,0,0,units⟩

def prepend (first : IndexedEmission α) (rest : Run α) (extra : Nat) : Run α :=
  {rest with
    children := 1+rest.children
    adjacency := first.adjacency+rest.adjacency
    units := first.units+rest.units+extra}

def indexedHeap (r : α) (s : IndexedBody α) (owner : α) : OwnedChildLists.Heap α :=
  if owner = r then s.tree.roots else s.tree.children

def walkIndexed (succ : α → List α) (r owner : α) (lvl : Nat) (sizes : α → Nat) :
    Nat → IndexedBody α → OwnedChildLists.Address α → Option (Run α)
  | 0, s, previous =>
    if (indexedHeap r s owner).next previous = OwnedChildLists.sentinel owner then
      some (empty s sizes 8)
    else none
  | fuel+1, s, previous =>
    match (indexedHeap r s owner).next previous with
    | .inl _ => none
    | .inr (p,v) => do
      let first ← emitIndexed succ r owner v lvl s
      let rest ← walkIndexed succ r owner lvl sizes fuel first.body (.inr (p,v))
      return prepend first rest 8

theorem walk_refines (succ : α → List α) (r owner : α) (lvl : Nat) (sizes : α → Nat)
    (fuel : Nat) (s : IndexedBody α) (old : State α) (model : BodyMatch s old)
    (marked : Marked old.queues) (previous : OwnedChildLists.Address α)
    (out : CursorResult α) (executed : walkLinks succ r owner lvl fuel old previous = some out) :
    ∃ run, walkIndexed succ r owner lvl sizes fuel s previous = some run ∧
      Matches run out.body ∧ run.sizes = sizes ∧ run.parents = 0 ∧
      run.children = fuel ∧ run.units ≤ 80*run.children+48*run.adjacency+8 ∧ Pays s.queues run.body.queues run.units := by
  induction fuel generalizing s old previous out with
  | zero =>
    have heaps : indexedHeap r s owner = heapFor r old owner := by
      simp only [indexedHeap,heapFor,model.tree]
    by_cases stop : (heapFor r old owner).next previous = OwnedChildLists.sentinel owner
    · have shape : (⟨⟨old,0,0,0⟩,1⟩ : CursorResult α) = out := by
        simpa only [walkLinks,ite_eq_left stop,Option.some.injEq] using executed
      subst out
      refine ⟨empty s sizes 8,?_,⟨model,marked,rfl,rfl⟩,rfl,rfl,rfl,?_,pays_same _ _⟩
      · simp only [walkIndexed,heaps,ite_eq_left stop]
      · change 8 ≤ 80*0+48*0+8
        decide
    · simp only [walkLinks,ite_eq_right stop,reduceCtorEq] at executed
  | succ fuel ih =>
    have heaps : indexedHeap r s owner = heapFor r old owner := by
      simp only [indexedHeap,heapFor,model.tree]
    cases link : (heapFor r old owner).next previous with
    | inl _ => simp [walkLinks,link] at executed
    | inr pair =>
      rcases pair with ⟨p,v⟩
      cases head : emitChild succ r owner v lvl old with
      | none => simp [walkLinks,link,head] at executed
      | some first =>
        cases tail : walkLinks succ r owner lvl fuel first.state (.inr (p,v)) with
        | none => simp [walkLinks,link,head,tail] at executed
        | some rest =>
          have shape : (⟨combine first rest.body,rest.linkReads+1⟩ : CursorResult α) = out := by
            simpa [walkLinks,link,head,tail] using executed
          subst out
          obtain ⟨a,ranA,step,post,child,visits,budget,payA⟩ := emit_refines_cost succ r owner v lvl s old model marked first head
          obtain ⟨b,ranB,matchB,sameSizes,noParents,length,tailBudget,payB⟩ :=
            ih a.body first.state step post (.inr (p,v)) rest tail
          refine ⟨prepend a b 8,?_,⟨matchB.model,matchB.marked,?_,?_⟩,sameSizes,noParents,?_,?_,?_⟩
          · simp [walkIndexed,heaps,link,ranA,ranB]
          · simp only [prepend,combine,child,matchB.children]
          · simp only [prepend,combine,visits,matchB.adjacency]
          · change 1+b.children = fuel+1
            omega
          · change a.units+b.units+8 ≤ 80*(1+b.children)+48*(a.adjacency+b.adjacency)+8
            omega
          · exact pays_join payA payB (Nat.le_add_right _ _)

def pendingIndexed (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool) :
    IndexedBody α → (α → Nat) → List α → Option (Run α)
  | s, sizes, [] => some (empty s sizes 1)
  | s, sizes, v::vs => do
    let first ← emitIndexed succ r owner v lvl s
    let observed := countEmission track r v s.tree first.body.tree sizes
    let rest ← pendingIndexed succ r owner lvl track first.body observed.1 vs
    return prepend first rest (8+observed.2)

theorem count_emission_units (track : Bool) (r v : α) (old next : VirtualTree.State α)
    (sizes : α → Nat) : (countEmission track r v old next sizes).2 ≤ 9 := by
  cases track
  · change 0 ≤ 9
    decide
  · exact size_charge _ _

theorem pending_refines (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool)
    (s : IndexedBody α) (old : State α) (model : BodyMatch s old) (marked : Marked old.queues)
    (sizes : α → Nat) (row : List α) (out : CountedChildren α)
    (executed : runCountedChildren succ r owner lvl track old sizes row = some out) :
    ∃ run, pendingIndexed succ r owner lvl track s sizes row = some run ∧
      Matches run out.body ∧ run.sizes = out.sizes ∧ run.parents = 0 ∧
      run.children = row.length ∧ run.units ≤ 80*run.children+48*run.adjacency+1 ∧ Pays s.queues run.body.queues run.units := by
  induction row generalizing s old sizes out with
  | nil =>
    have shape : (⟨⟨old,0,0,0⟩,sizes,0⟩ : CountedChildren α) = out := Option.some.inj executed
    subst out
    refine ⟨empty s sizes 1,rfl,⟨model,marked,rfl,rfl⟩,rfl,rfl,rfl,?_,pays_same _ _⟩
    change 1 ≤ 80*0+48*0+1
    decide
  | cons v vs ih =>
    cases head : emitChild succ r owner v lvl old with
    | none => simp [runCountedChildren,head] at executed
    | some first =>
      let observed := countEmission track r v old.tree first.state.tree sizes
      cases tail : runCountedChildren succ r owner lvl track first.state observed.1 vs with
      | none =>
        simp only [runCountedChildren,head] at executed
        change (runCountedChildren succ r owner lvl track first.state observed.1 vs >>= _) = _ at executed
        simp [tail] at executed
      | some rest =>
        have step : runCountedChildren succ r owner lvl track old sizes (v::vs) =
            some ⟨combine first rest.body,rest.sizes,observed.2+rest.countUnits⟩ := by
          simp only [runCountedChildren,head]
          change (runCountedChildren succ r owner lvl track first.state observed.1 vs >>= _) = _
          simp [tail]
          rfl
        have shape := Option.some.inj (step.symm.trans executed)
        subst out
        obtain ⟨a,ranA,stepA,post,child,visits,budget,payA⟩ := emit_refines_cost succ r owner v lvl s old model marked first head
        obtain ⟨b,ranB,matchB,sameSizes,noParents,length,tailBudget,payB⟩ := ih a.body first.state stepA post observed.1 rest tail
        have observedEq : countEmission track r v s.tree a.body.tree sizes = observed := by
          simp only [model.tree,stepA.tree,observed]
        have countBudget : observed.2 ≤ 9 := count_emission_units track r v old.tree first.state.tree sizes
        refine ⟨prepend a b (8+observed.2),?_,⟨matchB.model,matchB.marked,?_,?_⟩,sameSizes,noParents,?_,?_,?_⟩
        · simp [pendingIndexed,ranA,observedEq,ranB]
        · simp only [prepend,combine,child,matchB.children]
        · simp only [prepend,combine,visits,matchB.adjacency]
        · change 1+b.children = vs.length+1
          omega
        · change a.units+b.units+(8+observed.2) ≤ 80*(1+b.children)+48*(a.adjacency+b.adjacency)+1
          omega
        · exact pays_join payA payB (Nat.le_add_right _ _)

theorem uncounted_children (succ : α → List α) (r owner : α) (lvl : Nat)
    (old : State α) (sizes : α → Nat) (row : List α) (out : Result α)
    (executed : runChildren succ r owner lvl old row = some out) :
    runCountedChildren succ r owner lvl false old sizes row = some ⟨out,sizes,0⟩ := by
  induction row generalizing old out with
  | nil =>
    cases executed
    rfl
  | cons v vs ih =>
    cases head : emitChild succ r owner v lvl old with
    | none => simp [runChildren,head] at executed
    | some first =>
      cases tail : runChildren succ r owner lvl first.state vs with
      | none => simp [runChildren,head,tail] at executed
      | some rest =>
        have shape : combine first rest = out := by
          simpa [runChildren,head,tail,combine] using executed
        subst out
        simp [runCountedChildren,head,countEmission,ih first.state rest tail]

end DynamicLexBFS.OrdinaryBFSIndexedInsertionRuns
