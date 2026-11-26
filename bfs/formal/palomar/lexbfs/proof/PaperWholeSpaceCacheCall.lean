module
public import PaperWholeSpaceCacheBound

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Bind the cache observations to
the actual cached active update and its returned certificate. Compose the
cache bound with the already checked cut, correction and resume bounds. -/
namespace DynamicLexBFS.PaperWholeSpaceCacheCall
open History Completion PaperCertificatePeakProgram PaperWholeSpaceCache

private theorem add_scratch (n : Nat) :
    524288 * (n + 1) + 2048 * (n + 1) ≤ 526336 * (n + 1) := by omega

private theorem core_factor (old new : Nat) (bound : old ≤ new + 1) :
    2 * old + 2 * new + 8 ≤ 4 * new + 10 := by omega

private theorem cache_factor (size : Nat) : 2 * size + 5 ≤ 4 * size + 10 := by omega

theorem store_bound (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (core : OrderCore.State Nat) (model : OrderCore.Model E r V order core) :
    CertificateRecord.StoreBound core.machine.base.certificate := by
  obtain ⟨_,_,_,machine,_,_⟩ := model.machine.2
  exact machine.certificate.allocated

theorem installed (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V order : List Nat)
    (graph : PaperGraphIndex.State Nat) (state : PaperStoredRegistration.State Nat)
    (model : PaperStoredRegistration.Model E r V order state) :
    let trace := active ins E r x y V order graph state model
    let result := (PaperCachedStored.active ins E r x y V order graph state model).value.2.2.1
    trace.output = (result.base.base.base.core.machine,result.tip) := by
  simp only [active,observeCall,PaperCachedStored.active,PaperCachedInitialize.install]

theorem modeled_call_bound (ins : Bool) (E : Nat → Nat → Bool) (r x y tip : Nat)
    (V oldOrder newOrder : List Nat) (old next : OrderCore.State Nat)
    (beforeModel : OrderCore.Model E r V oldOrder old)
    (afterModel : OrderCore.Model (Dynamic.update ins E x y) r V newOrder next)
    (root : r ∈ V) (unique : V.Nodup) (closed : Closed E V)
    (newClosed : Closed (Dynamic.update ins E x y) V) :
    let trace := observeCall old tip x next.machine
    let size := PaperTimeClausesModel.graphSize (Dynamic.update ins E x y) V
    trace.scratch ≤ 2048 * (size + 1) ∧
      ∀ point, point ∈ observe trace.output.1.base.certificate :: trace.nodes →
        bounded point ∧ nodes point ≤ 2 * size + 5 := by
  let Enew := Dynamic.update ins E x y
  let size := PaperTimeClausesModel.graphSize Enew V
  have beforeSpace : nodes (observe old.machine.base.certificate) ≤ 2 * PaperTimeClausesModel.graphSize E V + 3 :=
    PaperCertificatePeakBound.model_bound E r V oldOrder old beforeModel root unique closed
  have afterSpace : nodes (observe next.machine.base.certificate) ≤ 2 * size + 3 :=
    PaperCertificatePeakBound.model_bound Enew r V newOrder next afterModel root unique newClosed
  have comparison : PaperTimeClausesModel.graphSize E V ≤ size + 1 :=
    PaperWholeSpaceGraphBounds.old_graph ins E x y V unique
  have normalized : max (nodes (observe old.machine.base.certificate)) (nodes (observe next.machine.base.certificate))
      ≤ 2 * size + 5 := by omega
  have observed := PaperWholeSpaceCacheBound.call_heap old tip x next.machine
    (store_bound E r V oldOrder old beforeModel) (store_bound Enew r V newOrder next afterModel)
  have scratch := PaperWholeSpaceCacheBound.call_scratch old tip x next.machine
  have registered : old.registered = V.length := beforeModel.registered
  have vertices : V.length ≤ size := by
    change V.length ≤ V.length + Size.arcs Enew V
    omega
  have count : old.registered ≤ size := by omega
  dsimp only
  refine ⟨?_,?_⟩
  · exact Nat.le_trans scratch (Nat.mul_le_mul_left 2048 (Nat.add_le_add_right count 1))
  · intro point member
    have checked := observed point member
    exact ⟨checked.1, Nat.le_trans checked.2 normalized⟩

theorem active_bound (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (graph : PaperGraphIndex.State Nat) (graphModel : PaperGraphIndex.Model E graph)
    (state : PaperStoredRegistration.State Nat)
    (model : PaperStoredRegistration.Model E r V (pre++x::post) state)
    (root : r ∈ V) (unique : V.Nodup) (target : y ∈ V)
    (keep : y ∉ pre++[x]) (changed : E x y = !ins) (closed : Closed E V)
    (newClosed : Closed (Dynamic.update ins E x y) V) :
    let trace := active ins E r x y V (pre++x::post) graph state model
    let size := PaperTimeClausesModel.graphSize (Dynamic.update ins E x y) V
    trace.scratch ≤ 2048 * (size + 1) ∧
      ∀ point, point ∈ observe trace.output.1.base.certificate :: trace.nodes →
        bounded point ∧ nodes point ≤ 2 * size + 5 := by
  dsimp only [active]
  generalize execution : PaperActiveStored.update state.base
    (PaperLexCore.model_supported E r V (pre++x::post) state.base model.1) ins x y r graph = stored
  have result := PaperActiveStored.update_correct_bound ins E r x y V pre post state.base graph model.1 graphModel
    root unique target keep changed newClosed
  dsimp only at result
  rw [execution] at result
  exact modeled_call_bound ins E r x y state.tip V (pre++x::post) ((pre++[x])++stored.value.2.1)
    state.base.base.base.core stored.value.2.2.1.base.base.core
    model.1.core.core.core.core result.2.1.core.core.core.core root unique closed newClosed

theorem scratch_with_core (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (graph : PaperGraphIndex.State Nat) (graphModel : PaperGraphIndex.Model E graph)
    (state : PaperStoredRegistration.State Nat)
    (model : PaperStoredRegistration.Model E r V (pre++x::post) state)
    (root : r ∈ V) (unique : V.Nodup) (target : y ∈ V)
    (keep : y ∉ pre++[x]) (changed : E x y = !ins) (closed : Closed E V)
    (newSupport : PaperGraphSupport.Support (Dynamic.update ins E x y) V) :
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let core := state.base.base.base.core
    let support := PaperLexCore.model_supported E r V (pre++x::post) state.base model.1
    let cutoff := (core.globalOrder.position x).getD 0
    let input := (StoredEnumeration.build core.globalOrder core.machine x (core.registered+1)).input
    let cache := active ins E r x y V (pre++x::post) graph state model
    ∀ point, point ∈ PaperWholeSpacePrepare.points core.machine.base core.machine.done cutoff support input →
      point + PaperWholeSpaceCorrection.words core.machine.base core.machine.done cutoff support input ins x y +
        PaperWholeSpaceResumeCall.allocated core support ins x y r
          (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming) +
        cache.scratch ≤ 526336 * (PaperTimeClausesModel.graphSize (Dynamic.update ins E x y) V + 1) := by
  have newClosed := PaperGraphSupport.support_closed _ _ newSupport
  have editedModel := (PaperGraphIndex.edit_correct_bound ins graph E x y graphModel).1
  have measured := (active_bound ins E r x y V pre post graph graphModel state model
    root unique target keep changed closed newClosed).1
  have other := PaperWholeSpaceGraphBounds.edited_envelope ins E r x y V pre post state.base.base.base.core
    (PaperLexCore.model_supported E r V (pre++x::post) state.base model.1)
    model.1.core.core.core.core root unique closed target keep changed
    (PaperGraphIndex.edit ins graph x y).value editedModel newSupport
  dsimp only at other ⊢
  intro point member
  have scratch := other point member
  exact Nat.le_trans (Nat.add_le_add scratch measured) (add_scratch _)

theorem heap_with_core (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (graph : PaperGraphIndex.State Nat) (graphModel : PaperGraphIndex.Model E graph)
    (state : PaperStoredRegistration.State Nat)
    (model : PaperStoredRegistration.Model E r V (pre++x::post) state)
    (root : r ∈ V) (unique : V.Nodup) (target : y ∈ V)
    (keep : y ∉ pre++[x]) (changed : E x y = !ins) (closed : Closed E V)
    (newSupport : PaperGraphSupport.Support (Dynamic.update ins E x y) V) :
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let core := state.base.base.base.core
    let support := PaperLexCore.model_supported E r V (pre++x::post) state.base model.1
    let cache := active ins E r x y V (pre++x::post) graph state model
    let coreNodes := PaperCertificatePeakProgram.order core support ins x y r
      (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)
    ∀ point, point ∈ coreNodes ++ (observe cache.output.1.base.certificate :: cache.nodes) →
      bounded point ∧ nodes point ≤ 4 * PaperTimeClausesModel.graphSize (Dynamic.update ins E x y) V + 10 := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let Enew := Dynamic.update ins E x y
  have newClosed : Closed Enew V := PaperGraphSupport.support_closed _ _ newSupport
  have editedModel : PaperGraphIndex.Model Enew edited :=
    (PaperGraphIndex.edit_correct_bound ins graph E x y graphModel).1
  have rows := PaperGraphRead.row_inputs edited Enew editedModel
  have cacheBound := (active_bound ins E r x y V pre post graph graphModel state model
    root unique target keep changed closed newClosed).2
  have coreBound := PaperCertificatePeakBound.order_bound ins E r x y V pre post state.base.base.base.core
    (PaperLexCore.model_supported E r V (pre++x::post) state.base model.1)
    (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)
    model.1.core.core.core.core root unique target keep changed rows.1 rows.2.1 rows.2.2 newClosed
  have comparison := PaperWholeSpaceGraphBounds.old_graph ins E x y V unique
  dsimp only
  intro point member
  rcases List.mem_append.mp member with corePoint | cachePoint
  · have measured := coreBound point corePoint
    exact ⟨measured.1, Nat.le_trans measured.2 (core_factor _ _ comparison)⟩
  · have measured := cacheBound point cachePoint
    exact ⟨measured.1, Nat.le_trans measured.2 (cache_factor _)⟩

end DynamicLexBFS.PaperWholeSpaceCacheCall
