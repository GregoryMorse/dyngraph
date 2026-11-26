module
public import PaperGlobalDomainModel

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Necessary D4 dependency of LEX:thm:complexity and mixed_sequences.
Derive semantic domains from the maintained mathematical model and finite
input. Row scans are not treated as constant-time operations. -/
namespace DynamicLexBFS.PaperFiniteDomainSource
open History Completion IndexedCost PaperGrowingStored PaperGraphSupport PaperGlobalDomainModel

theorem rows (E : Nat → Nat → Bool) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (model : PaperGraphIndex.Model E graph) (support : Support E V) (v : Nat) :
    (PaperFirstHitPass.neighbors graph.outgoing v).length≤V.length ∧
      (PaperFirstHitPass.neighbors graph.incoming v).length≤V.length := by
  obtain ⟨outRows,outModel,outLaw⟩ := model.1
  obtain ⟨inRows,inModel,inLaw⟩ := model.2
  constructor
  · change (PaperGraphRead.row graph.outgoing v).value.length≤V.length
    rw [(PaperGraphRead.row_correct_bound graph.outgoing outRows outModel v).1]
    apply (CircularIndexValues.values_nodup graph.outgoing outRows outModel v).length_le_of_subset
    intro w member
    exact (support v w ((outLaw v w).mp member)).2
  · change (PaperGraphRead.row graph.incoming v).value.length≤V.length
    rw [(PaperGraphRead.row_correct_bound graph.incoming inRows inModel v).1]
    apply (CircularIndexValues.values_nodup graph.incoming inRows inModel v).length_le_of_subset
    intro w member
    exact (support w v ((inLaw v w).mp member)).1

theorem mass_bound (weight : Nat → Nat) (xs : List Nat) (bound : Nat)
    (bounded : ∀ v,v∈xs → weight v≤bound) : mass weight xs≤bound*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons v rest ih =>
    have first:=bounded v List.mem_cons_self
    have tail:=ih (fun w hw => bounded w (List.mem_cons_of_mem v hw))
    simp only [mass,List.length_cons,Nat.mul_succ]
    omega

theorem order_length (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source) (root : r∈V)
    (support : Support E V) : order.length≤V.length := by
  have core:=model.2.1.core.core.core.core
  apply core.rooted.2.1.length_le_of_subset
  intro v member
  exact reachable_in E r V (support_closed E V support) root v ((core.rooted.2.2.1 v).mpr member)

theorem positions (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source) (root : r∈V)
    (support : Support E V) (v : Nat) :
    (source.bfs.base.base.base.core.globalOrder.position v).getD 0≤V.length := by
  have core:=model.2.1.core.core.core.core
  have size:=order_length E r V order source model root support
  have positioned : PrefixVisited.Positions source.bfs.base.base.base.core.globalOrder.position order := core.globalOrder.2.1
  rw [positioned v]
  by_cases member : v∈order
  · rw [ite_eq_left member]
    have index:=List.idxOf_lt_length_of_mem member
    change order.idxOf v+1≤V.length
    omega
  · rw [ite_eq_right member]
    exact Nat.zero_le _

theorem levels (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source) (root : r∈V)
    (unique : V.Nodup) (support : Support E V) (v : Nat) :
    (source.bfs.base.base.tree.level v).getD 0+1≤V.length+1 := by
  have aux:=model.2.1.core.core
  obtain ⟨distance,shortest,fields⟩:=aux.values
  have size:=order_length E r V order source model root support
  have field : source.bfs.base.base.tree.level v=
      if v∈order then some (distance v) else none := fields.2 v
  rw [field]
  by_cases member : v∈order
  · rw [ite_eq_left member]
    have bounded:=PaperActiveSuffixEntry.shortest_bound E r V order distance root unique aux.core.core.rooted shortest v member
    change distance v+1≤V.length+1
    omega
  · rw [ite_eq_right member]
    change 1≤V.length+1
    omega

theorem next_length (V : List Nat) (action : Action Nat) :
    (nextUniverse V action).length≤V.length+2 := by
  cases action with
  | register v =>
    have bounded:=PaperRawEntryLimits.include_length V v
    change (includeVertex V v).length≤V.length+2
    omega
  | arc ins x y =>
    have bounded:=PaperRawEntryLimits.universe_length V (if ins then [x,y] else [])
    rw [PaperRawEntryFacts.prepared_universe ins V x y] at bounded
    have count : (if ins then [x,y] else []).length≤2 := by cases ins <;> simp
    exact Nat.le_trans bounded (by omega)

theorem degree_mono (left right : Nat) (le : left≤right) : degreeBudget left≤degreeBudget right := by
  have product:=Nat.mul_le_mul le le
  unfold degreeBudget
  omega

theorem budget (action : Action Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : State Nat) (model : Model E r V order source) (root : r∈V)
    (unique : V.Nodup) (support : Support E V) :
    PaperRawEntryModel.budget action V order source≤degreeBudget (V.length+2) := by
  cases action with
  | register v =>
    change 1≤degreeBudget (V.length+2)
    unfold degreeBudget
    omega
  | arc ins x y =>
    let W:=PaperEndpointRegistration.preparedVertices ins V x y
    let U:=remaining W (order.take ((source.bfs.base.base.base.core.globalOrder.position x).getD 0))
    let graph:=(PaperGraphIndex.edit ins source.graph x y).value
    have prepared:=PaperEndpointRegistration.prepare_correct ins E r x y V order source.bfs model.2 root unique support
    have supported : Support (Dynamic.update ins E x y) W :=
      support_after ins E x y W W prepared.2.2.2.1 (fun _ h => h) prepared.2.2.2.2.1
    have edited:=PaperGraphIndex.edit_correct_bound ins source.graph E x y model.1
    have sized : W.length≤V.length+2 := next_length V (.arc ins x y)
    have selected : U.length≤W.length := List.length_filter_le _ W
    have out:=mass_bound (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) U W.length
      (fun v _ => (rows (Dynamic.update ins E x y) W graph edited.1 supported v).1)
    have inc:=mass_bound (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) U W.length
      (fun v _ => (rows (Dynamic.update ins E x y) W graph edited.1 supported v).2)
    have product:=Nat.mul_le_mul sized (Nat.le_trans selected sized)
    change U.length+mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) U+
      mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) U+1≤degreeBudget (V.length+2)
    unfold degreeBudget
    omega

theorem history_universe (V : List Nat) (actions : List (Action Nat)) :
    (PaperStoredHistory.finalUniverse V actions).length≤V.length+2*actions.length := by
  induction actions generalizing V with
  | nil => exact Nat.le_refl _
  | cons action rest ih =>
    have one:=next_length V action
    have tail:=ih (nextUniverse V action)
    change (PaperStoredHistory.finalUniverse (nextUniverse V action) rest).length≤V.length+2*(rest.length+1)
    omega

end DynamicLexBFS.PaperFiniteDomainSource
