module
public import PaperInitializedDomainMean

@[expose] public section

/-! D3 deliverable 4 / LEX:thm:complexity. These are mathematical
measures of the SAME accepted execution, not input budgets or new code.
The retained seed is uniform once; inputs and logical states are common
across seeds. No conditional-on-observed-cost expectation is asserted. -/
namespace DynamicLexBFS.PaperTimeClausesModel
open History Completion IndexedCost PaperGrowingStored PaperRawHistoryModel

def touched (ins : Bool) (x y : Nat) (V order : List Nat) (source : State Nat) : List Nat :=
  remaining (PaperEndpointRegistration.preparedVertices ins V x y)
    (order.take ((source.bfs.base.base.base.core.globalOrder.position x).getD 0))

def volume (graph : PaperGraphIndex.State Nat) (xs : List Nat) : Nat :=
  xs.length+mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) xs+
    mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) xs

def idle (ins : Bool) (E : Nat → Nat → Bool) (x y : Nat) (source : State Nat) : Bool :=
  (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle

def measure (action : Action Nat) (E : Nat → Nat → Bool) (V order : List Nat) (source : State Nat) : Nat :=
  match action with
  | .register _ => 1
  | .arc ins x y => if idle ins E x y source then 1 else
      volume (PaperGraphIndex.edit ins source.graph x y).value (touched ins x y V order source)

def graphSize (E : Nat → Nat → Bool) (V : List Nat) : Nat := V.length+Size.arcs E V

def globalMeasure (action : Action Nat) (E : Nat → Nat → Bool) (V : List Nat) : Nat :=
  graphSize (nextGraph E action) (nextUniverse V action)

def total {r : Nat} : {E : Nat → Nat → Bool} → {V : List Nat} → {source : State Nat} →
    {actions : List (Action Nat)} → {final : State Nat} → {cost work : Nat} →
    Schedule r E V source actions final cost work → Nat
  | _,_,_,_,_,_,_,.nil _ => 0
  | _,_,_,_,_,_,_,@Schedule.cons _ E V order source action _ _ _ _ _ _ _ _ _ _ tail =>
      measure action E V order source+total tail

def CallTree {width : Nat} (bits r : Nat) (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State) :
    {E : Nat → Nat → Bool} → {V : List Nat} → {source : State Nat} →
    {actions : List (Action Nat)} → {final : State Nat} → {cost work : Nat} →
    Schedule r E V source actions final cost work → Prop
  | _,_,_,_,_,_,_,.nil _ => True
  | _,_,_,_,_,_,_,@Schedule.cons _ E V order source action _ _ _ _ _ _ _ _ _ _ tail =>
      (PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperRawEntryProgram.step bits r action seed (old seed)))≤
        6917529027641081856*measure action E V order source*PaperAffineHash.samples width) ∧
      (PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperRawEntryProgram.step bits r action seed (old seed)))≤
        13835058055282163712*globalMeasure action E V*PaperAffineHash.samples width) ∧
      CallTree bits r (fun seed => (PaperRawEntryProgram.step bits r action seed (old seed)).value) tail

end DynamicLexBFS.PaperTimeClausesModel
