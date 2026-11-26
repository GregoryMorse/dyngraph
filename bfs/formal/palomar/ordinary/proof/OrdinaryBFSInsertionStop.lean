module
public import OrdinaryBFSInsertionBounds
public import OrdinaryBFSRepeatSweep

@[expose] public section

set_option autoImplicit false

/-! BFS:25. The appendix's outer test is sound on a completed layer.
Its continuing branch strictly increases the number of written vertices.
The next table includes the occupied empty rows used for monitoring. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionStop
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues
open OrdinaryBFSFirstLayerMetric OrdinaryBFSLayerPredecessors OrdinaryBFSFrontierPriority
open OrdinaryBFSSecondWindow OrdinaryBFSInsertionCardinality OrdinaryBFSInsertionBounds OrdinaryBFSRepeatSweep
open OrdinaryBFSFirstLayerParents Completion
open OrdinaryBFSNextScanMetric
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem shortest_from_reachable (G : α → α → Bool) (r v : α) (reached : Reachable G r v) :
    ∃ d, AtDistance G r v d := by
  classical
  suffices lengthWitness : ∃ n, Metric.Walk G r v n from by
    obtain ⟨n,walk⟩ := lengthWitness
    obtain ⟨d,_,least⟩ := shortest_within_walk G r v n walk
    exact ⟨d,least⟩
  induction reached with
  | root => exact ⟨0,.root⟩
  | step _ arc ih =>
    obtain ⟨n,walk⟩ := ih
    exact ⟨n+1,.step walk arc⟩

omit [DecidableEq α] in
theorem shortest_prefix (G : α → α → Bool) (r : α) (k d : Nat) (v : α)
    (distance : AtDistance G r v d) (within : k ≤ d) : ∃ q, AtDistance G r q k := by
  induction d generalizing v with
  | zero =>
    have eq : k = 0 := by omega
    exact ⟨v,eq.symm ▸ distance⟩
  | succ d ih =>
    by_cases exactDepth : k = d+1
    · exact ⟨v,exactDepth.symm ▸ distance⟩
    · obtain ⟨walk,least⟩ := distance
      cases walk with
      | @step p _ _ prior edge =>
        have prefixLeast : AtDistance G r p d := ⟨prior,fun n path => by
          have bound := least (n+1) (.step path edge)
          omega⟩
        exact ih p prefixLeast (by omega)

theorem known_head_reach (E : α → α → Bool) (r x y v : α) (head : Reachable E r y)
    (reached : Reachable (Dynamic.update true E x y) r v) : Reachable E r v := by
  induction reached with
  | root => exact .root
  | @step p q _ edge ih =>
    by_cases tail : p = x
    · by_cases target : q = y
      · exact target.symm ▸ head
      · have same : Dynamic.update true E x y p q = E p q := by
          subst p
          simp [Dynamic.update,Dynamic.changed,target]
        exact .step ih (same ▸ edge)
    · exact .step ih (ArxivBFSUnreachableInsertion.edge_same E x y p q tail ▸ edge)

theorem idle_next_known (G : α → α → Bool) (r : α) (old : State α) (depth : Nat)
    (done written seen : List α) (t : OrdinaryBFSParentBody.State α)
    (entry : SweepEntry G r old depth (done ++ written) written seen (rotateState t))
    (idle : ∀ p, t.queues.later p = none) (v : α) (layer : AtDistance G r v (depth+1)) :
    v ∈ old.order := by
  obtain ⟨p,_,mode⟩ := entry.route v layer
  cases mode with
  | promote _ queued _ => simp [rotateState,rotate,bucket,idle p] at queued
  | monitor _ _ active _ => exact False.elim (active (idle p))
  | retain _ _ _ known _ _ _ => exact known

theorem write_reachable_end (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (newNode : Bool) (newFlag : newNode = true ↔ y ∉ old.order)
    (ends : Array Nat) (d last : Nat) (previous : d < ends.size)
    (capacity : ∀ v ∈ old.order, old.level v < ends.size)
    (emitted : ∃ v, AtDistance (Dynamic.update true E x y) r v (d+1)) :
    (writeEnd ends newNode (d+1) last)[d+1]? = some last := by
  apply write_current ends newNode d last previous
  by_cases new : newNode = true
  · exact Or.inr new
  · left
    have known : y ∈ old.order := by
      by_cases seen : y ∈ old.order
      · exact seen
      · exact False.elim (new (newFlag.mpr seen))
    have head := (valid.view.bfs.2.2.1 y).mpr known
    obtain ⟨v,metric⟩ := emitted
    have reached := Metric.walk_reachable (Dynamic.update true E x y) r metric.1
    have original := (valid.view.bfs.2.2.1 v).mp (known_head_reach E r x y v head reached)
    exact Nat.lt_of_le_of_lt (old_lower E r old valid x y v (d+1) metric original) (capacity v original)

theorem stop_on_split (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (baseWrite depth : Nat) (newNode : Bool) (done written : List α)
    (t : OrdinaryBFSParentBody.State α)
    (newFlag : newNode = true ↔ y ∉ old.order)
    (writtenState : Prefix (fromState old baseWrite) t.numbering (done ++ written))
    (through : ∀ v, v ∈ done ++ written ↔ ∃ d ≤ depth, AtDistance (Dynamic.update true E x y) r v d)
    (layer : ∀ v, v ∈ written ↔ AtDistance (Dynamic.update true E x y) r v depth)
    (idleKnown : (∀ p, t.queues.later p = none) → ∀ v,
      AtDistance (Dynamic.update true E x y) r v (depth+1) → v ∈ old.order)
    (marked : Marked t.queues) (later : ∀ p, t.queues.later p ≠ none → p ∈ written) :
    let action := decideExit newNode t.queues.laterPending (done ++ written).length t.numbering.indexSize
      t.numbering.readSize done.length
    (action ≠ .keepGoing → ∀ v, Reachable (Dynamic.update true E x y) r v ↔ v ∈ done ++ written) ∧
    (action = .keepGoing → written ≠ []) := by
  let G := Dynamic.update true E x y
  let all := done ++ written
  let indexSize := t.numbering.indexSize
  let readSize := t.numbering.readSize
  let action := decideExit newNode t.queues.laterPending all.length indexSize readSize done.length
  have reach (v : α) (mem : v ∈ all) : Reachable G r v := by
    obtain ⟨_,_,distance⟩ := (through v).mp mem
    exact Metric.walk_reachable G r distance.1
  have completeEmpty (empty : written = []) (v : α) (reached : Reachable G r v) : v ∈ all := by
    obtain ⟨d,dist⟩ := shortest_from_reachable G r v reached
    by_cases bounded : d ≤ depth
    · exact (through v).mpr ⟨d,bounded,dist⟩
    · obtain ⟨q,metric⟩ := shortest_prefix G r depth d v dist (by omega)
      have mem := (layer q).mpr metric
      rw [empty] at mem
      cases mem
  have forward := forward_size_complete E r old valid baseWrite t.numbering all writtenState
  have reverse : readSize = max old.order.length all.length := writtenState.readSize
  have allKnown (covered : old.order ⊆ all) (idle : ∀ p, t.queues.later p = none)
      (v : α) (reached : Reachable G r v) : v ∈ all := by
    obtain ⟨d,dist⟩ := shortest_from_reachable G r v reached
    by_cases bounded : d ≤ depth
    · exact (through v).mpr ⟨d,bounded,dist⟩
    · obtain ⟨q,metric⟩ := shortest_prefix G r (depth+1) d v dist (by omega)
      have found := covered (idleKnown idle q metric)
      obtain ⟨k,early,other⟩ := (through q).mp found
      have same := distance_determined G r q (depth+1) k metric other
      omega
  change (action ≠ .keepGoing → _) ∧ (action = .keepGoing → _)
  constructor
  · intro stops
    intro v
    constructor
    · intro reached
      have permitted : ¬ (t.queues.laterPending = true ∨ (newNode = true ∧ all.length ≠ indexSize)) :=
        fun obstruction => stops (by simp [action,decideExit,obstruction])
      have idle (p : α) : t.queues.later p = none := by
        by_cases hit : t.queues.later p = none
        · exact hit
        · exact False.elim (permitted (Or.inl (marked.laterExact.mpr ⟨p,hit⟩)))
      by_cases full : all.length = readSize
      · by_cases new : newNode = true
        · have size : all.length = indexSize := by
            by_cases equal : all.length = indexSize
            · exact equal
            · exact False.elim (permitted (Or.inr ⟨new,equal⟩))
          exact allKnown (forward.2.mp size) idle v reached
        · have known : y ∈ old.order := by
            by_cases oldHead : y ∈ old.order
            · exact oldHead
            · exact False.elim (new (newFlag.mpr oldHead))
          have head := (valid.view.bfs.2.2.1 y).mpr known
          have subset : all ⊆ old.order := fun v mem =>
            (valid.view.bfs.2.2.1 v).mp (known_head_reach E r x y v head (reach v mem))
          have covered : old.order ⊆ all := by
            intro u oldMem
            by_cases mem : u ∈ all
            · exact mem
            · have plus : u::all ⊆ old.order := fun w use => (List.mem_cons.mp use).elim
                (fun same => same.symm ▸ oldMem) (fun member => subset member)
              have noRoom := (List.nodup_cons.mpr ⟨mem,writtenState.unique⟩).length_le_of_subset plus
              have enough := Nat.le_max_left old.order.length all.length
              rw [←reverse,←full] at enough
              simp only [List.length_cons] at noRoom
              omega
          exact covered ((valid.view.bfs.2.2.1 v).mp (known_head_reach E r x y v head reached))
      · have equal : all.length = done.length := by
          by_cases same : all.length = done.length
          · exact same
          · exact False.elim (stops (by simp [action,decideExit,permitted,full,same]))
        have empty : written = [] := by
          apply List.length_eq_zero_iff.mp
          simpa [all] using equal
        exact completeEmpty empty v reached
    · exact reach v
  · intro continues empty
    have idle : t.queues.laterPending ≠ true := fun tag => by
      obtain ⟨p,active⟩ := marked.laterExact.mp tag
      have member := later p active
      rw [empty] at member
      cases member
    have covered : old.order ⊆ all := fun v mem =>
      completeEmpty empty v (ArxivBFSMonotonic.insertion_reach E r x y v ((valid.view.bfs.2.2.1 v).mpr mem))
    have equal := forward.2.mpr covered
    have previous : all.length = done.length := by simp [all,empty]
    have permitted : ¬ (t.queues.laterPending = true ∨ (newNode = true ∧ all.length ≠ indexSize)) :=
      fun hit => hit.elim idle (fun new => new.2 equal)
    change decideExit newNode t.queues.laterPending all.length indexSize readSize done.length = .keepGoing at continues
    rw [decideExit,ite_eq_right permitted] at continues
    by_cases full : all.length = readSize
    · rw [ite_eq_left full] at continues
      cases continues
    · rw [ite_eq_right full,ite_eq_left previous] at continues
      cases continues

theorem stop_on_layer (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (baseWrite depth : Nat) (newNode : Bool) (done written seen : List α)
    (t : OrdinaryBFSParentBody.State α)
    (newFlag : newNode = true ↔ y ∉ old.order)
    (writtenState : Prefix (fromState old baseWrite) t.numbering (done ++ written))
    (entry : SweepEntry (Dynamic.update true E x y) r old depth (done ++ written) written seen (rotateState t))
    (marked : Marked t.queues) (later : ∀ p, t.queues.later p ≠ none → p ∈ written) :
    let action := decideExit newNode t.queues.laterPending (done ++ written).length t.numbering.indexSize
      t.numbering.readSize done.length
    (action ≠ .keepGoing → ∀ v, Reachable (Dynamic.update true E x y) r v ↔ v ∈ done ++ written) ∧
    (action = .keepGoing → written ≠ []) :=
  stop_on_split E r old valid x y baseWrite depth newNode done written t newFlag writtenState entry.through entry.owners
    (idle_next_known _ r old depth done written seen t entry) marked later

end DynamicLexBFS.OrdinaryBFSInsertionStop
