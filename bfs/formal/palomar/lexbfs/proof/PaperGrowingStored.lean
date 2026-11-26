module
public import PaperCachedStored
public import PaperAllEntry

@[expose] public section

/-! D3 / S03.cost, S02.termination: LEX:thm:correct, thm:complexity,
extra:registration and mixed_sequences. Inputs contain only API actions.
Both graph indices, guards and all adjacency data are computed internally. -/
namespace DynamicLexBFS.PaperGrowingStored
open PaperVerifierMeter PaperFirstHitPass Completion IndexedCost PaperGraphSupport PaperEndpointRegistration
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  graph : PaperGraphIndex.State α
  bfs : PaperStoredRegistration.State α

def Model (E : α → α → Bool) (r : α) (V order : List α) (state : State α) : Prop :=
  PaperGraphIndex.Model E state.graph ∧ PaperStoredRegistration.Model E r V order state.bfs

inductive Action (α : Type) where
  | register (v : α)
  | arc (ins : Bool) (x y : α)

def nextGraph (E : α → α → Bool) : Action α → α → α → Bool
  | .register _ => E
  | .arc ins x y => Dynamic.update ins E x y

def nextUniverse (V : List α) : Action α → List α
  | .register v => includeVertex V v
  | .arc ins x y => preparedVertices ins V x y

def arc (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : State α) (hm : Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V) : Result (State α) :=
  let prepared := PaperRegistrationProgram.prepare ins state.bfs x y
  let hp : PaperStoredRegistration.Model E r (preparedVertices ins V x y) order prepared.value := by
    rw [(PaperRegistrationProgram.prepare_refines ins state.bfs x y).1]
    exact (prepare_correct ins E r x y V order state.bfs hm.2 hr hn hs).1
  let found := PaperGraphIndex.contains state.graph x y
  let guard := PaperFrontend.probe ins found.value prepared.value.base.base.base.core.globalOrder.position x y
  if guard.idle then
    let changed := PaperGraphIndex.edit ins state.graph x y
    ⟨⟨changed.value,prepared.value⟩,prepared.words+found.words+guard.words+changed.words+256,
      prepared.requests+found.requests+guard.positionReads+changed.requests+2⟩
  else
    let changed := PaperCachedStored.active ins E r x y (preparedVertices ins V x y) order state.graph prepared.value hp
    ⟨⟨changed.value.1,changed.value.2.2.1⟩,prepared.words+found.words+guard.words+changed.words+256,
      prepared.requests+found.requests+guard.positionReads+changed.requests+2⟩

def arcBudget (ins : Bool) (E : α → α → Bool) (x y : α) (V order : List α) (state : State α) : Nat :=
  let edited := (PaperGraphIndex.edit ins state.graph x y).value
  PaperAllEntry.arcBudget ins E x y V order state.bfs (neighbors edited.outgoing) (neighbors edited.incoming)

theorem arc_same (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : State α) (hm : Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V) :
    (arc ins E r x y V order state hm hr hn hs).value=
      ⟨(PaperGraphIndex.edit ins state.graph x y).value,
        (PaperAllEntry.arcStep ins E r x y V order state.bfs hm.2 hr hn hs
          (neighbors (PaperGraphIndex.edit ins state.graph x y).value.outgoing)
          (neighbors (PaperGraphIndex.edit ins state.graph x y).value.incoming)).value⟩ := by
  have hfound := (PaperGraphIndex.contains_correct_bound state.graph E hm.1 x y).1
  let prepared := PaperRegistrationProgram.prepare ins state.bfs x y
  have hp : PaperStoredRegistration.Model E r (preparedVertices ins V x y) order prepared.value := by
    rw [(PaperRegistrationProgram.prepare_refines ins state.bfs x y).1]
    exact (prepare_correct ins E r x y V order state.bfs hm.2 hr hn hs).1
  by_cases hi : (PaperFrontend.probe ins (E x y) prepared.value.base.base.base.core.globalOrder.position x y).idle=true
  · dsimp only [prepared] at hi
    simp only [arc,hfound,PaperAllEntry.arcStep,PaperEntryProgram.dispatch,ite_eq_left hi]
  · have hf : (PaperFrontend.probe ins (E x y) prepared.value.base.base.base.core.globalOrder.position x y).idle=false := by
      cases h : (PaperFrontend.probe ins (E x y) prepared.value.base.base.base.core.globalOrder.position x y).idle with
      | false => rfl
      | true => exact False.elim (hi h)
    have hg := hp.1.core.core.core.core.globalOrder
    obtain ⟨pre,post,he,_,_⟩ := PaperFrontend.active_segment ins E x y _ order hg hf
    have hseg : PaperStoredRegistration.Model E r (preparedVertices ins V x y) (pre++x::post) prepared.value := by rw [←he];exact hp
    have ha := PaperCachedStored.active_eq ins E r x y (preparedVertices ins V x y) order pre post
      state.graph prepared.value hp hseg
    have hb := PaperEntryProgram.active_eq ins E r x y (preparedVertices ins V x y) order pre post prepared.value hp hseg
      (neighbors (PaperGraphIndex.edit ins state.graph x y).value.outgoing)
      (neighbors (PaperGraphIndex.edit ins state.graph x y).value.incoming)
    have hgraph : (PaperCachedStored.active ins E r x y (preparedVertices ins V x y) order state.graph prepared.value hp).value.1=
        (PaperGraphIndex.edit ins state.graph x y).value := rfl
    dsimp only [prepared] at hi ha hb hgraph
    simp only [arc,hfound,PaperAllEntry.arcStep,PaperEntryProgram.dispatch,ite_eq_right hi,ha,hb,hgraph]

theorem arc_correct_bound (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : State α) (hm : Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V) :
    (∃ selected,Model (Dynamic.update ins E x y) r (preparedVertices ins V x y) selected
      (arc ins E r x y V order state hm hr hn hs).value ∧
      r∈preparedVertices ins V x y ∧ (preparedVertices ins V x y).Nodup ∧
      Support (Dynamic.update ins E x y) (preparedVertices ins V x y)) ∧
    units (arc ins E r x y V order state hm hr hn hs)≤2305843009213693952*arcBudget ins E x y V order state := by
  let edited := (PaperGraphIndex.edit ins state.graph x y).value
  have hedit := PaperGraphIndex.edit_correct_bound ins state.graph E x y hm.1
  have inputs := PaperGraphRead.row_inputs edited (Dynamic.update ins E x y) hedit.1
  have hc := (PaperAllEntry.arc_correct_client ins E r x y V order state.bfs hm.2 hr hn hs
    (neighbors edited.outgoing) (neighbors edited.incoming) inputs.1 inputs.2.1 inputs.2.2).1
  refine ⟨?_,?_⟩
  · obtain ⟨selected,hmodel,hroot,hunique,hsupport⟩ := hc
    rw [arc_same];exact ⟨selected,⟨hedit.1,hmodel⟩,hroot,hunique,hsupport⟩
  · have hfound := PaperGraphIndex.contains_correct_bound state.graph E hm.1 x y
    have hprep := PaperRegistrationProgram.prepare_refines ins state.bfs x y
    have hp := prepare_correct ins E r x y V order state.bfs hm.2 hr hn hs
    let prepared := (PaperEndpointRegistration.prepare ins state.bfs x y).1
    have hguard := PaperFrontend.probe_metrics ins (E x y) prepared.base.base.base.core.globalOrder.position x y
    dsimp only [prepared] at hguard
    by_cases hi : (PaperFrontend.probe ins (E x y) prepared.base.base.base.core.globalOrder.position x y).idle=true
    · dsimp only [prepared] at hi
      simp only [arc,hfound.1,hprep.1,ite_eq_left hi,units,arcBudget,PaperAllEntry.arcBudget,PaperEntryProgram.budget]
      simp only [units] at hprep hedit hfound;omega
    · have hf : (PaperFrontend.probe ins (E x y) prepared.base.base.base.core.globalOrder.position x y).idle=false := by
        cases h : (PaperFrontend.probe ins (E x y) prepared.base.base.base.core.globalOrder.position x y).idle with
        | false => rfl
        | true => exact False.elim (hi h)
      have hg := hp.1.1.core.core.core.core.globalOrder
      obtain ⟨pre,post,horder,ha,hkeep⟩ := PaperFrontend.active_segment ins E x y _ order hg hf
      have hseg : PaperStoredRegistration.Model E r (preparedVertices ins V x y) (pre++x::post) prepared := by
        rw [←horder];exact hp.1
      have hxy := changed_endpoints ins E x y (preparedVertices ins V x y) hp.2.2.2.1 hp.2.2.2.2.1 ha
      have hb := PaperCachedStored.correct_bound ins E r x y (preparedVertices ins V x y) order pre post state.graph prepared
        hp.1 hseg hm.1 hp.2.1 hp.2.2.1 hxy.2 hkeep ha
        (support_closed _ _ hp.2.2.2.1)
        (support_closed _ _ (support_after ins E x y (preparedVertices ins V x y) (preparedVertices ins V x y)
          hp.2.2.2.1 (fun _ h => h) hp.2.2.2.2.1))
      have hpos := GlobalOrder.pivot_position prepared.base.base.base.core.globalOrder pre post x
        (by rw [←horder];exact hg)
      have hu : order.take ((prepared.base.base.base.core.globalOrder.position x).getD 0)=pre++[x] := by
        rw [hpos,horder];exact PaperEntryProgram.take_prefix pre x post
      dsimp only [prepared] at hi hu
      simp only [arc,hfound.1,hprep.1,ite_eq_right hi,units]
      simp only [units] at hb hprep hfound
      simp only [arcBudget,PaperAllEntry.arcBudget,PaperEntryProgram.budget,ite_eq_right hi,hu]
      dsimp only [edited,prepared] at hb
      omega

def step (action : Action α) (E : α → α → Bool) (r : α) (V order : List α)
    (state : State α) (hm : Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V) : Result (State α) :=
  match action with
  | .register v =>
    let added := PaperRegistrationProgram.ensure state.bfs v
    ⟨⟨state.graph,added.value⟩,added.words+64,added.requests⟩
  | .arc ins x y => arc ins E r x y V order state hm hr hn hs

def stepBudget (action : Action α) (E : α → α → Bool) (V order : List α) (state : State α) : Nat :=
  match action with
  | .register _ => 1
  | .arc ins x y => arcBudget ins E x y V order state

theorem step_correct_bound (action : Action α) (E : α → α → Bool) (r : α) (V order : List α)
    (state : State α) (hm : Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V) :
    (∃ selected,Model (nextGraph E action) r (nextUniverse V action) selected
      (step action E r V order state hm hr hn hs).value ∧ r∈nextUniverse V action ∧
      (nextUniverse V action).Nodup ∧ Support (nextGraph E action) (nextUniverse V action)) ∧
    units (step action E r V order state hm hr hn hs)≤4611686018427387904*stepBudget action E V order state := by
  cases action with
  | register v =>
    have he := PaperRegistrationProgram.ensure_refines state.bfs v
    have hc := PaperEndpointRegistration.ensure_correct E r V order state.bfs v hm.2 hr hn hs
    refine ⟨⟨order,⟨hm.1,?_⟩,include_subset V v hr,include_unique V v hn,
      support_mono E V _ hs (include_subset V v)⟩,?_⟩
    · change PaperStoredRegistration.Model E r (includeVertex V v) order (PaperRegistrationProgram.ensure state.bfs v).value
      rw [he.1];exact hc.1
    · simp only [step,stepBudget,units];simp only [units] at he;omega
  | arc ins x y =>
    have hc := arc_correct_bound ins E r x y V order state hm hr hn hs
    exact ⟨hc.1,Nat.le_trans hc.2 (Nat.mul_le_mul_right _ (by decide : 2305843009213693952≤4611686018427387904))⟩

theorem step_independent_order (action : Action α) (E : α → α → Bool) (r : α) (V left right : List α)
    (state : State α) (hl : Model E r V left state) (hright : Model E r V right state)
    (hr : r∈V) (hn : V.Nodup) (hs : Support E V) :
    step action E r V left state hl hr hn hs=step action E r V right state hright hr hn hs := by
  cases action with
  | register v => rfl
  | arc ins x y =>
    unfold step arc PaperCachedStored.active
    with_reducible rfl

end DynamicLexBFS.PaperGrowingStored
