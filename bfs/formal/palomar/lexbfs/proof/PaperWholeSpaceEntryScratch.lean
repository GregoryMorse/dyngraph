module
public import PaperWholeSpaceEntryHeapBound

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2200000

/-! LEX:complexity:certificate_space. Certificate workspaces follow the
same endpoint registration, inert guard and active replay as the heap
observer. The active bound conservatively retains the scratch budgets of
correction, suffix replay and cache walks while bounding preparation.
The charged drops and the actual returned state discard the workspaces
at the end of each call. The auxiliary BFS first-hit/level structures
and the input graph have their separate records. -/
namespace DynamicLexBFS.PaperWholeSpaceEntryScratch
open History PaperGrowingStored PaperEndpointRegistration PaperGraphSupport
open PaperRawHistoryModel
open PaperTimeClausesModel (globalMeasure)

def arcPoints (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source)
    (root : r∈V) (unique : V.Nodup) (support : Support E V) : List Nat :=
  let prepared := (PaperRegistrationProgram.prepare ins source.bfs x y).value
  let ready : PaperStoredRegistration.Model E r (preparedVertices ins V x y) order prepared := by
    dsimp only [prepared]
    rw [(PaperRegistrationProgram.prepare_refines ins source.bfs x y).1]
    exact (prepare_correct ins E r x y V order source.bfs model.2 root unique support).1
  let core := prepared.base.base.base.core
  let guard := PaperFrontend.probe ins (PaperGraphIndex.contains source.graph x y).value core.globalOrder.position x y
  if guard.idle then [64] else
    let supported := PaperLexCore.model_supported E r (preparedVertices ins V x y) order prepared.base ready.1
    let cutoff := (core.globalOrder.position x).getD 0
    let input := (StoredEnumeration.build core.globalOrder core.machine x (core.registered+1)).input
    let edited := (PaperGraphIndex.edit ins source.graph x y).value
    let repair := PaperWholeSpaceCorrection.words core.machine.base core.machine.done cutoff supported input ins x y
    let replay := PaperWholeSpaceResumeCall.allocated core supported ins x y r
      (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)
    let cache := PaperWholeSpaceCache.active ins E r x y (preparedVertices ins V x y) order source.graph prepared ready
    (PaperWholeSpacePrepare.points core.machine.base core.machine.done cutoff supported input).map
      (fun point => point+repair+replay+cache.scratch+64) ++ [0]

def points (action : Action Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source)
    (root : r∈V) (unique : V.Nodup) (support : Support E V) : List Nat :=
  match action with
  | .register _ => [64,0]
  | .arc ins x y => arcPoints ins E r x y V order source model root unique support

theorem bounded_points (action : Action Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source)
    (root : r∈V) (unique : V.Nodup) (support : Support E V) :
    ∀ used ∈ points action E r V order source model root unique support,
      used≤526400*(globalMeasure action E V+1) := by
  cases action with
  | register v =>
    intro used h
    change used∈[64,0] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> omega
  | arc ins x y =>
    let W := preparedVertices ins V x y
    let prepared := (PaperRegistrationProgram.prepare ins source.bfs x y).value
    let core := prepared.base.base.base.core
    obtain ⟨oldModel,newRoot,newUnique,oldSupport,added,sub,_⟩ :=
      prepare_correct ins E r x y V order source.bfs model.2 root unique support
    have ready : PaperStoredRegistration.Model E r W order prepared := by
      dsimp only [prepared]
      rw [(PaperRegistrationProgram.prepare_refines ins source.bfs x y).1]
      exact oldModel
    have newSupport := support_after ins E x y V W support sub added
    have queried := (PaperGraphIndex.contains_correct_bound source.graph E model.1 x y).1
    intro used h
    change used∈arcPoints ins E r x y V order source model root unique support at h
    unfold arcPoints at h
    dsimp only at h
    rw [queried] at h
    split at h
    · have eq := List.mem_singleton.mp h
      omega
    · rename_i noninert
      have active : (PaperFrontend.probe ins (E x y) core.globalOrder.position x y).idle=false := by
        cases known : (PaperFrontend.probe ins (E x y) core.globalOrder.position x y).idle
        · rfl
        · exact False.elim (noninert known)
      obtain ⟨pre,post,segments,changed,keep⟩ := PaperFrontend.active_segment ins E x y core.globalOrder
        order ready.1.core.core.core.core.globalOrder active
      have target := (changed_endpoints ins E x y W oldSupport added changed).2
      rcases List.mem_append.mp h with observed | released
      · obtain ⟨point,member,rfl⟩ := List.mem_map.mp observed
        subst order
        have bound := PaperWholeSpaceCacheCall.scratch_with_core ins E r x y W pre post source.graph
          model.1 prepared ready newRoot newUnique target keep changed (support_closed E W oldSupport) newSupport
        dsimp only at bound
        change _ ≤ 526400*(PaperTimeClausesModel.graphSize (Dynamic.update ins E x y) W+1)
        apply Nat.le_trans (Nat.add_le_add_right (bound point member) 64)
        omega
      · have eq := List.mem_singleton.mp released
        omega

end DynamicLexBFS.PaperWholeSpaceEntryScratch
