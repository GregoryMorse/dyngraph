module
public import PaperWholeSpaceEntryHeap

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Derive the intermediate
certificate heap bound from the executed guards and the maintained model.
The bound is uniform in all entries of the existing finite schedule. -/
namespace DynamicLexBFS.PaperWholeSpaceEntryHeapBound
open History PaperGrowingStored PaperEndpointRegistration PaperGraphSupport
open PaperCertificatePeakProgram PaperRawHistoryModel PaperWholeSpaceEntryHeap

private theorem widen (size offset : Nat) (bound : offset ≤ 5) : 2 * size + offset ≤ 4 * size + 10 := by omega

theorem arc_bound (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source)
    (root : r ∈ V) (unique : V.Nodup) (support : Support E V) :
    ∀ point, point ∈ arcPoints ins E r x y V order source model root unique support →
      bounded point ∧
      nodes point ≤ 4 * PaperTimeClausesModel.globalMeasure (.arc ins x y) E V + 10 := by
  let W := preparedVertices ins V x y
  let prepared := (PaperRegistrationProgram.prepare ins source.bfs x y).value
  let Enew := Dynamic.update ins E x y
  let N := PaperTimeClausesModel.graphSize Enew W
  obtain ⟨oldModel, newRoot, newUnique, oldSupport, added, sub, _⟩ :=
    prepare_correct ins E r x y V order source.bfs model.2 root unique support
  have ready : PaperStoredRegistration.Model E r W order prepared := by
    dsimp only [prepared]
    rw [(PaperRegistrationProgram.prepare_refines ins source.bfs x y).1]
    exact oldModel
  have newSupport : Support Enew W := support_after ins E x y V W support sub added
  have registered := PaperWholeSpaceRegistrationPeak.endpoints_bound ins E r x y V order
    source.bfs model.2 root unique support
  have first (point : Snapshot)
      (member : point ∈ PaperWholeSpaceRegistrationTrace.points source.bfs (if ins then [x,y] else [])) :
      bounded point ∧ nodes point ≤ 4 * N + 10 := by
    have checked := registered point member
    have count : nodes point ≤ 2 * N + 5 := checked.2
    exact ⟨checked.1, Nat.le_trans count (widen N 5 (Nat.le_refl _))⟩
  have queried := (PaperGraphIndex.contains_correct_bound source.graph E model.1 x y).1
  intro point member
  change bounded point ∧ nodes point ≤ 4 * N + 10
  unfold arcPoints at member
  dsimp only at member
  rw [queried] at member
  split at member
  · exact first point member
  · rename_i noninert
    have activeGuard : (PaperFrontend.probe ins (E x y)
        prepared.base.base.base.core.globalOrder.position x y).idle = false := by
      cases branch : (PaperFrontend.probe ins (E x y)
        prepared.base.base.base.core.globalOrder.position x y).idle with
      | false => rfl
      | true => exact False.elim (noninert branch)
    obtain ⟨pre,post,segmented,changed,keep⟩ := PaperFrontend.active_segment ins E x y
      prepared.base.base.base.core.globalOrder order ready.1.core.core.core.core.globalOrder activeGuard
    have target := (changed_endpoints ins E x y W oldSupport added changed).2
    rcases List.mem_append.mp member with registration | update
    · exact first point registration
    · subst order
      have covered := PaperWholeSpaceCacheCall.heap_with_core ins E r x y W pre post source.graph model.1
        prepared ready newRoot newUnique target keep changed (support_closed E W oldSupport) newSupport
      dsimp only at covered
      with_reducible exact covered point update

theorem step_bound (action : Action Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source)
    (root : r ∈ V) (unique : V.Nodup) (support : Support E V) :
    ∀ point, point ∈ points action E r V order source model root unique support →
      bounded point ∧ nodes point ≤ 4 * PaperTimeClausesModel.globalMeasure action E V + 10 := by
  let returned := (step action E r V order source model root unique support).value
  let core := returned.bfs.base.base.base.core
  let N := PaperTimeClausesModel.globalMeasure action E V
  intro point member
  unfold points at member
  dsimp only at member
  rcases List.mem_cons.mp member with output | internal
  · subst point
    obtain ⟨selected, correct, newRoot, newUnique, newSupport⟩ :=
      (step_correct_bound action E r V order source model root unique support).1
    have orderModel : OrderCore.Model (nextGraph E action) r (nextUniverse V action) selected core :=
      correct.2.1.core.core.core.core
    have valid := PaperWholeSpaceCacheCall.store_bound _ r _ selected core orderModel
    have count : nodes (observe core.machine.base.certificate) ≤ 2 * N + 3 :=
      PaperCertificatePeakBound.model_bound _ r _ selected core orderModel
        newRoot newUnique (support_closed _ _ newSupport)
    change bounded (observe core.machine.base.certificate) ∧ nodes (observe core.machine.base.certificate) ≤ 4 * N + 10
    exact ⟨valid,Nat.le_trans count (widen N 3 (by decide))⟩
  · cases action with
    | register v =>
      have measured := PaperWholeSpaceRegistrationPeak.block_bound E r V order [v] source.bfs
        model.2 root unique support point internal
      have count : nodes point ≤ 2 * PaperTimeClausesModel.globalMeasure (.register v) E V + 3 := measured.2
      exact ⟨measured.1,Nat.le_trans count (widen _ 3 (by decide))⟩
    | arc ins x y =>
      exact arc_bound ins E r x y V order source model root unique support point internal

theorem heap_tree {r : Nat} {E : Nat → Nat → Bool} {V : List Nat} {source : State Nat}
    {actions : List (Action Nat)} {final : State Nat} {cost work : Nat}
    (schedule : Schedule r E V source actions final cost work) : HeapTree schedule := by
  induction schedule with
  | nil model => exact True.intro
  | @cons E V order source action rest final cost work nextOrder model root unique support nextModel tail ih =>
    exact ⟨step_bound action E r V order source model root unique support,ih⟩

end DynamicLexBFS.PaperWholeSpaceEntryHeapBound
