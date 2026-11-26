module
public import PaperWholeSpaceCacheCall

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Observe the exact guarded
mathematical API across isolated registrations, inert edits and active
edits. The heap tree records this component of the space measure. -/
namespace DynamicLexBFS.PaperWholeSpaceEntryHeap
open History PaperGrowingStored PaperEndpointRegistration PaperGraphSupport
open PaperCertificatePeakProgram PaperRawHistoryModel

def arcPoints (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source)
    (root : r ∈ V) (unique : V.Nodup) (support : Support E V) : List Snapshot :=
  let registration := PaperWholeSpaceRegistrationTrace.points source.bfs (if ins then [x,y] else [])
  let prepared := (PaperRegistrationProgram.prepare ins source.bfs x y).value
  let preparedModel : PaperStoredRegistration.Model E r (preparedVertices ins V x y) order prepared := by
    dsimp only [prepared]
    rw [(PaperRegistrationProgram.prepare_refines ins source.bfs x y).1]
    exact (prepare_correct ins E r x y V order source.bfs model.2 root unique support).1
  let found := PaperGraphIndex.contains source.graph x y
  let core := prepared.base.base.base.core
  let guard := PaperFrontend.probe ins found.value core.globalOrder.position x y
  if guard.idle then registration
  else
    let certificate := PaperLexCore.model_supported E r (preparedVertices ins V x y) order prepared.base preparedModel.1
    let edited := (PaperGraphIndex.edit ins source.graph x y).value
    let cache := PaperWholeSpaceCache.active ins E r x y (preparedVertices ins V x y) order
      source.graph prepared preparedModel
    registration ++ (PaperCertificatePeakProgram.order core certificate ins x y r
      (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming) ++
      (observe cache.output.1.base.certificate :: cache.nodes))

def points (action : Action Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source)
    (root : r ∈ V) (unique : V.Nodup) (support : Support E V) : List Snapshot :=
  let returned := (step action E r V order source model root unique support).value
  observe returned.bfs.base.base.base.core.machine.base.certificate ::
    match action with
    | .register v => PaperWholeSpaceRegistrationTrace.points source.bfs [v]
    | .arc ins x y => arcPoints ins E r x y V order source model root unique support

def HeapTree {r : Nat} : {E : Nat → Nat → Bool} → {V : List Nat} → {source : State Nat} →
    {actions : List (Action Nat)} → {final : State Nat} → {cost work : Nat} →
    Schedule r E V source actions final cost work → Prop
  | _,_,_,_,_,_,_,.nil _ => True
  | _,_,_,_,_,_,_,@Schedule.cons _ E V order source action _ _ _ _ _ model root unique support _ tail =>
    (∀ point, point ∈ points action E r V order source model root unique support →
      bounded point ∧ nodes point ≤ 4 * PaperTimeClausesModel.globalMeasure action E V + 10) ∧
      HeapTree tail

end DynamicLexBFS.PaperWholeSpaceEntryHeap
