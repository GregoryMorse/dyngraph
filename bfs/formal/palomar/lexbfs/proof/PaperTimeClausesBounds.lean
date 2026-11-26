module
public import PaperTimeClausesDegrees

@[expose] public section

/-! D3 / LEX:thm:complexity: branch-exact time measures for the accepted
raw API source. Positivity of the active suffix and all n+m comparisons
are derived from the OLD model and graph input, not assumed scan budgets. -/
namespace DynamicLexBFS.PaperTimeClausesBounds
open History Completion IndexedCost PaperGrowingStored PaperGraphSupport PaperTimeClausesModel

theorem prepared_order (ins : Bool) (source : PaperStoredRegistration.State Nat) (x y : Nat) :
    (PaperEndpointRegistration.prepare ins source x y).1.base.base.base.core.globalOrder=source.base.base.base.core.globalOrder := by
  rw [←PaperRawEntryFacts.prepared_apply]
  exact (PaperRawEntryFacts.outside source (if ins then [x,y] else [])).1

theorem active_positive (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source) (root : r∈V) (unique : V.Nodup) (support : Support E V)
    (active : idle ins E x y source=false) : 1≤volume (PaperGraphIndex.edit ins source.graph x y).value (touched ins x y V order source) := by
  have prepared:=PaperEndpointRegistration.prepare_correct ins E r x y V order source.bfs model.2 root unique support
  have orderModel:=model.2.1.core.core.core.core.globalOrder
  obtain ⟨pre,post,equal,changed,keep⟩:=PaperFrontend.active_segment ins E x y _ order orderModel active
  have endpoints:=changed_endpoints ins E x y _ prepared.2.2.2.1 prepared.2.2.2.2.1 changed
  have position:=GlobalOrder.pivot_position source.bfs.base.base.base.core.globalOrder pre post x (by rw [←equal];exact orderModel)
  have taken : order.take ((source.bfs.base.base.base.core.globalOrder.position x).getD 0)=pre++[x]:=by
    rw [position,equal];exact PaperEntryProgram.take_prefix pre x post
  have positive:=PaperDegrees.remaining_positive x y _ pre endpoints.2 keep
  unfold touched volume
  rw [taken]
  omega

theorem step_bound (action : Action Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source) (root : r∈V) (unique : V.Nodup) (support : Support E V) :
    stepBudget action E V order source≤3*measure action E V order source := by
  cases action with
  | register v => change 1≤3*1;decide
  | arc ins x y =>
    have frame:=prepared_order ins source.bfs x y
    by_cases h : idle ins E x y source=true
    · change (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=true at h
      simp only [stepBudget,arcBudget,PaperAllEntry.arcBudget,PaperEntryProgram.budget,frame,PaperTimeClausesModel.measure,idle,h,ite_true]
      decide
    · have active : idle ins E x y source=false:=by cases e : idle ins E x y source <;> simp_all
      have positive:=active_positive ins E r x y V order source model root unique support active
      change (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=false at active
      simp only [stepBudget,arcBudget,PaperAllEntry.arcBudget,PaperEntryProgram.budget,frame,PaperTimeClausesModel.measure,idle,active,Bool.false_eq_true,ite_false]
      unfold volume touched at positive ⊢
      omega

theorem global_bound (action : Action Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source) (root : r∈V) (unique : V.Nodup) (support : Support E V) :
    measure action E V order source≤2*globalMeasure action E V := by
  cases action with
  | register v =>
    have member:=include_subset V v root
    have nonempty : includeVertex V v≠[]:=by intro he;rw [he] at member;cases member
    have count : 1≤(includeVertex V v).length:=List.length_pos_iff.mpr nonempty
    change 1≤2*((includeVertex V v).length+Size.arcs E (includeVertex V v));omega
  | arc ins x y =>
    have prepared:=PaperEndpointRegistration.prepare_correct ins E r x y V order source.bfs model.2 root unique support
    have edited:=PaperGraphIndex.edit_correct_bound ins source.graph E x y model.1
    have nextSupport:=support_after ins E x y _ _ prepared.2.2.2.1 (fun _ h => h) prepared.2.2.2.2.1
    have volumeBound:=PaperTimeClausesDegrees.volume_global (Dynamic.update ins E x y)
      (PaperEndpointRegistration.preparedVertices ins V x y)
      (order.take ((source.bfs.base.base.base.core.globalOrder.position x).getD 0))
      (PaperGraphIndex.edit ins source.graph x y).value edited.1 nextSupport prepared.2.2.1
    have count : 1≤(PaperEndpointRegistration.preparedVertices ins V x y).length:=by
      have member:=prepared.2.1
      have nonempty : PaperEndpointRegistration.preparedVertices ins V x y≠[]:=by intro he;rw [he] at member;cases member
      exact List.length_pos_iff.mpr nonempty
    change (if idle ins E x y source then 1 else
      volume (PaperGraphIndex.edit ins source.graph x y).value (touched ins x y V order source))≤
        2*graphSize (Dynamic.update ins E x y) (PaperEndpointRegistration.preparedVertices ins V x y)
    by_cases h : idle ins E x y source=true
    · simp only [h,ite_true]
      unfold graphSize;omega
    · simp only [h]
      exact volumeBound

theorem scalar_bounds (action : Action Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source) (root : r∈V) (unique : V.Nodup) (support : Support E V) :
    2305843009213693952*stepBudget action E V order source≤6917529027641081856*PaperTimeClausesModel.measure action E V order source ∧
      2305843009213693952*stepBudget action E V order source≤13835058055282163712*globalMeasure action E V := by
  have localSize:=step_bound action E r V order source model root unique support
  have globalSize:=global_bound action E r V order source model root unique support
  constructor <;> omega

end DynamicLexBFS.PaperTimeClausesBounds
