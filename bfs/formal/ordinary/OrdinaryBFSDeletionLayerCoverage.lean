module
public import OrdinaryBFSDeletionFirstLayer
public import OrdinaryBFSDeletionWindowRows
public import OrdinaryBFSLayerPredecessors

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The membership argument after the first sweep uses only the
completed metric prefix, the exact current owner interval and the frame
on unwritten parents. It covers the retained outside-subtree children
and the candidate arcs into the old subtree. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionLayerCoverage
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionCandidateEdges OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionFirstLayer OrdinaryBFSDeletionWindowRows
open OrdinaryBFSDeletionWindowCoverage OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionRepairState
open OrdinaryBFSLayerPredecessors ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

structure LayerFacts (G : α → α → Bool) (r y : α) (old : State α) (s : Body α)
    (done : List α) (i fuel depth : Nat) : Prop where
  covered : ∀ v, v ∈ done ↔ ∃ k, k ≤ depth ∧ AtDistance G r v k
  owners : ∀ p, OwnerInWindow s i fuel p ↔ AtDistance G r p depth
  frozen : ∀ v ∈ done, ∀ p, OwnerInWindow s i fuel p → VirtualTree.parent r s.tree v ≠ some p
  unwritten : ∀ v, v ∉ done → VirtualTree.parent r s.tree v = if v = y then none else old.parent v
  excluded : ∀ v, s.excluded v = true ↔ v ∈ done ∧ Below old.parent y v

theorem next_layer_hits (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (s : Body α) (done : List α) (i fuel depth : Nat)
    (facts : LayerFacts (Dynamic.update false E x y) r y old s done i fuel depth) (v : α) :
    Hit r scan s i fuel v ↔ AtDistance (Dynamic.update false E x y) r v (depth+1) := by
  constructor
  · rintro ⟨j,p,lo,hi,record,eligible⟩
    have owner : OwnerInWindow s i fuel p := ⟨j,lo,hi,record⟩
    have metric := (facts.owners p).1 owner
    have table := reached_owner_candidates E r x y old valid tree linked sizes counts edge pred rows scan scanned
      p v (Metric.walk_reachable _ r metric.1)
    have fresh : v ∉ done := by
      intro written
      rcases eligible with kept | ⟨hit,free⟩
      · exact facts.frozen v written p owner kept
      · have blocked := (facts.excluded v).2 ⟨written,(table.1 hit).1⟩
        rw [free] at blocked
        cases blocked
    have arc : Dynamic.update false E x y p v = true := by
      rcases eligible with carried | ⟨inRow,_⟩
      · rw [facts.unwritten v fresh] at carried
        by_cases head : v = y
        · simp [head] at carried
        · rw [ite_eq_right head] at carried
          exact (ArxivBFSNonTreeDeletion.delete_edge_preserved E x y p v (fun removed => head removed.2)).trans
            (edge_of_parent E r old valid v p carried)
      · exact (table.1 inRow).2.2
    refine ⟨.step metric.1 arc,?_⟩
    intro k walk
    apply Nat.le_of_not_gt
    intro tooLate
    obtain ⟨least,bound,shortest⟩ := shortest_within_walk _ r v k walk
    exact fresh ((facts.covered v).2 ⟨least,by omega,shortest⟩)
  · intro metric
    have fresh : v ∉ done := by
      intro written
      obtain ⟨k,bound,path⟩ := (facts.covered v).1 written
      have less := metric.2 _ path.1
      omega
    by_cases affected : Below old.parent y v
    · obtain ⟨p,near,arc⟩ := shortest_predecessor _ r v depth metric
      obtain ⟨j,lo,hi,record⟩ := (facts.owners p).2 near
      have separate : p ≠ v := by
        intro same
        have less := metric.2 _ (same ▸ near.1)
        omega
      have candidate := (reached_owner_candidates E r x y old valid tree linked sizes counts edge pred rows scan
        scanned p v (Metric.walk_reachable _ r near.1)).2 ⟨affected,separate,arc⟩
      have unblocked : s.excluded v = false := by
        cases flag : s.excluded v with
        | false => rfl
        | true => exact (fresh ((facts.excluded v).1 flag).1).elim
      exact ⟨j,p,lo,hi,record,.inr ⟨candidate,unblocked⟩⟩
    · have inOld := old_member_from_walk E r x y v old valid _ metric.1
      have unchanged := outside_shortest E r x y v old valid inOld affected
      have level : old.level v = depth+1 :=
        Nat.le_antisymm (unchanged.2 _ metric.1) (metric.2 _ unchanged.1)
      have notRoot : v ≠ r := by
        intro same
        rw [same,valid.view.root_level] at level
        omega
      obtain ⟨p,oldOwner,_,parent,tight⟩ := valid.view.parents v inOld notRoot
      have avoids : ¬ Below old.parent y p := fun inside => affected (.child inside parent)
      have ownerLevel : old.level p = depth := by omega
      have metricOwner : AtDistance (Dynamic.update false E x y) r p depth := by
        rw [←ownerLevel]
        exact outside_shortest E r x y p old valid oldOwner avoids
      obtain ⟨j,lo,hi,record⟩ := (facts.owners p).2 metricOwner
      have notHead : v ≠ y := fun same => affected (same.symm ▸ Below.start)
      exact ⟨j,p,lo,hi,record,.inl ((facts.unwritten v fresh).trans ((ite_eq_right notHead).trans parent))⟩

theorem later_window_complete (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (s : Body α) (done : List α) (i fuel depth : Nat)
    (facts : LayerFacts (Dynamic.update false E x y) r y old s done i fuel depth)
    (scope : ∀ v, Below old.parent y v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ owner v, v ∈ scan.candidates owner → Below old.parent y v)
    (ready : TreeReady r s) (pending : Pending scan s)
    (offered : ∀ owner v, v ∈ scan.candidates owner → v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (owners : ∀ j, i ≤ j → j < i+fuel → ∃ owner, s.numbering.read j = some owner ∧ s.tree.present owner = true)
    (beforeWrite : i+fuel ≤ s.numbering.next)
    (out : Result α) (returned : runWindow r (depth+1) scan fuel i s = some out) :
    (∀ v, v ∈ out.written ↔ AtDistance (Dynamic.update false E x y) r v (depth+1)) ∧
    (∀ v, v ∈ done ++ out.written ↔ ∃ k, k ≤ depth+1 ∧ AtDistance (Dynamic.update false E x y) r v k) := by
  have layer (v : α) : v ∈ out.written ↔ AtDistance (Dynamic.update false E x y) r v (depth+1) :=
    (run_window_members r (depth+1) scan (Below old.parent y) scope targets fuel i s ready pending
      offered owners beforeWrite out returned v).trans
      (next_layer_hits E r x y old valid tree linked sizes counts pred rows edge scan scanned s done i fuel depth facts v)
  refine ⟨layer,?_⟩
  intro v
  rw [List.mem_append,facts.covered v,layer v]
  constructor
  · rintro (⟨k,early,metric⟩ | now)
    · exact ⟨k,by omega,metric⟩
    · exact ⟨depth+1,Nat.le_refl _,now⟩
  · rintro ⟨k,lower,metric⟩
    by_cases here : k = depth+1
    · exact .inr (here ▸ metric)
    · exact .inl ⟨k,by omega,metric⟩

end DynamicLexBFS.OrdinaryBFSDeletionLayerCoverage
