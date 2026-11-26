module
public import OrdinaryBFSNextScanMetric

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. These are the distance facts used when rotating work at
an arbitrary layer of the active insertion, including after the second
sweep. They concern the updated graph and the original tree. -/
namespace DynamicLexBFS.OrdinaryBFSLayerPredecessors
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSNextScanMetric Completion
variable {α : Type} [DecidableEq α]

theorem shortest_within_walk (G : α → α → Bool) (r v : α) (bound : Nat)
    (walk : Metric.Walk G r v bound) :
    ∃ d, d ≤ bound ∧ AtDistance G r v d := by
  classical
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
    by_cases shorter : ∃ d, d < bound ∧ Metric.Walk G r v d
    · obtain ⟨d,inside,path⟩ := shorter
      obtain ⟨k,short,proof⟩ := ih d inside path
      exact ⟨k,Nat.le_trans short (Nat.le_of_lt inside),proof⟩
    · exact ⟨bound,Nat.le_refl _,walk,fun d path => Nat.le_of_not_gt (fun less => shorter ⟨d,less,path⟩)⟩

theorem retaining_original_depth (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v : α) (depth : Nat) (distance : AtDistance (Dynamic.update true E x y) r v depth) :
    Improved old depth v ∨ (v ∈ old.order ∧ old.level v = depth) := by
  by_cases known : v ∈ old.order
  · by_cases shorter : depth < old.level v
    · exact Or.inl fun _ => shorter
    · exact Or.inr ⟨known,Nat.le_antisymm (Nat.le_of_not_gt shorter) (old_lower E r old h x y v depth distance known)⟩
  · exact Or.inl fun mem => False.elim (known mem)

theorem edge_into_later_layer (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y q v : α) (target depth : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (later : target < depth) (distance : AtDistance (Dynamic.update true E x y) r v depth) :
    Dynamic.update true E x y q v = E q v := by
  have away : v ≠ y := by
    intro equal
    obtain ⟨headPath,_⟩ :=
      (first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr (Or.inl ⟨rfl,rfl⟩)
    exact (Nat.not_le_of_gt later) (distance.2 target (equal.symm ▸ headPath))
  by_cases tail : q = x
  · subst q
    simp [Dynamic.update,Dynamic.changed,away]
  · exact ArxivBFSUnreachableInsertion.edge_same E x y q v tail

theorem all_improved_predecessors (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y q v : α) (target layer : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (later : target ≤ layer) (distance : AtDistance (Dynamic.update true E x y) r v (layer+1))
    (changed : Improved old (layer+1) v) (edge : Dynamic.update true E x y q v = true) :
    Improved old layer q := by
  rw [edge_into_later_layer E r old h x y q v target (layer+1) begins (by omega) distance] at edge
  exact improved_along_old_edge E r old h q v layer edge changed

theorem some_improved_predecessor (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v : α) (target layer : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (later : target ≤ layer) (distance : AtDistance (Dynamic.update true E x y) r v (layer+1))
    (changed : Improved old (layer+1) v) :
    ∃ q, AtDistance (Dynamic.update true E x y) r q layer ∧ Improved old layer q ∧
      Dynamic.update true E x y q v = true := by
  obtain ⟨walk,minimum⟩ := distance
  cases walk with
  | @step q _ _ previous edge =>
    refine ⟨q,⟨previous,?_⟩,all_improved_predecessors E r old h x y q v target layer begins later
      ⟨.step previous edge,minimum⟩ changed edge,edge⟩
    intro n path
    have next := minimum (n+1) (.step path edge)
    omega

theorem original_parent_at_equal_depth (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y q v : α) (layer : Nat) (distance : AtDistance (Dynamic.update true E x y) r v (layer+1))
    (originalLevel : old.level v = layer+1) (parent : old.parent v = some q) :
    q ∈ old.order ∧ old.level q = layer ∧ AtDistance (Dynamic.update true E x y) r q layer ∧
      Dynamic.update true E x y q v = true := by
  obtain ⟨_,known,level⟩ := old_child_depth E r old h q v parent
  have depth : old.level q = layer := by omega
  have prior : ParentState.first E r old.order v = some q := h.earliest ▸ parent
  have edge := ArxivBFSMonotonic.insert_includes E x y q v (ArxivBFSBridge.first_edges E r v q old.order prior).2
  have originalWalk := depth ▸ (h.view.shortest q known).1
  refine ⟨known,depth,⟨ArxivBFSMonotonic.walk_mono E _ (ArxivBFSMonotonic.insert_includes E x y)
    r q layer originalWalk,?_⟩,edge⟩
  intro n path
  have bound := distance.2 (n+1) (.step path edge)
  omega

theorem next_distance_of_unmarked (E : α → α → Bool) (r : α) (old : State α)
    (x y q v : α) (layer : Nat) (excluded : α → Bool)
    (registered : ∀ u d, d ≤ layer → AtDistance (Dynamic.update true E x y) r u d →
      Improved old d u → excluded u = true)
    (scanner : AtDistance (Dynamic.update true E x y) r q layer)
    (edge : Dynamic.update true E x y q v = true)
    (fresh : excluded v = false) (lower : ∀ _ : v ∈ old.order, layer+1 ≤ old.level v) :
    AtDistance (Dynamic.update true E x y) r v (layer+1) := by
  refine ⟨.step scanner.1 edge,?_⟩
  intro bound walk
  by_cases short : bound ≤ layer
  · obtain ⟨d,atMost,distance⟩ := shortest_within_walk _ r v bound walk
    have changed : Improved old d v := fun known => Nat.lt_of_le_of_lt (Nat.le_trans atMost short)
      (Nat.lt_of_succ_le (lower known))
    have marked := registered v d (Nat.le_trans atMost short) distance changed
    simp [fresh] at marked
  · omega

end DynamicLexBFS.OrdinaryBFSLayerPredecessors
