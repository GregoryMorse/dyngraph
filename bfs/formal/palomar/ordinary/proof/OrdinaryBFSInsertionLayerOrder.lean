module
public import OrdinaryBFSInsertionLabels

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Extending a correctly ordered prefix by one scanned
layer preserves BFS parent ranks across the boundary. An old child's
shortest predecessor precedes the entire last owner layer. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionLayerOrder
open OrdinaryBFSInsertionLabels OrdinaryBFSFirstLayerParents OrdinaryBFSFirstLayerMetric
open OrdinaryBFSSecondWindow OrdinaryBFSState ActualDistances Completion
variable {α : Type} [DecidableEq α]

theorem stored_level_mono (G : α → α → Bool) (r : α) (order : List α) (tree : VirtualTree.State α)
    (labels : Labels G r order tree) (a b : α) (am : a ∈ order) (bm : b ∈ order)
    (before : order.idxOf a ≤ order.idxOf b) : storedLevel tree a ≤ storedLevel tree b := by
  rcases Nat.lt_or_eq_of_le before with earlier | same
  · have le := List.pairwise_iff_getElem.mp labels.sorted (order.idxOf a) (order.idxOf b)
      (List.idxOf_lt_length_of_mem am) (List.idxOf_lt_length_of_mem bm) earlier
    simpa only [List.getElem_idxOf] using le
  · have eq := congrArg (Relabel.position order r) same
    rw [at_index order r a am,at_index order r b bm] at eq
    subst b
    exact Nat.le_refl _

omit [DecidableEq α] in
theorem last_shortest_step (G : α → α → Bool) (r v : α) (d : Nat) (away : v ≠ r)
    (metric : AtDistance G r v d) :
    ∃ p k, AtDistance G r p k ∧ G p v = true ∧ d = k+1 := by
  obtain ⟨walk,least⟩ := metric
  cases walk with
  | root => exact False.elim (away rfl)
  | @step p _ k prior edge =>
    refine ⟨p,k,⟨prior,?_⟩,edge,rfl⟩
    intro n path
    have minimal := least (n+1) (.step path edge)
    omega

theorem lift_layer_order (r : α) (t : VirtualTree.State α) (lower layer written : List α)
    (unique : (lower ++ layer).Nodup)
    (owners : ∀ v ∈ written, ∃ p ∈ layer, VirtualTree.parent r t v = some p)
    (ordered : written.Pairwise (ParentOrder r t layer)) :
    written.Pairwise (ParentOrder r t (lower ++ layer)) := by
  have inLayer (v p : α) (mem : v ∈ written) (parent : VirtualTree.parent r t v = some p) : p ∈ layer := by
    obtain ⟨q,there,found⟩ := owners v mem
    exact Option.some.inj (found.symm.trans parent) ▸ there
  have outside (p : α) (mem : p ∈ layer) : p ∉ lower :=
    fun prior => (List.nodup_append.mp unique).2.2 p prior p mem rfl
  apply List.Pairwise.imp_of_mem _ ordered
  intro a b am bm before p q ap bq
  have pOutside := outside p (inLayer a p am ap)
  have qOutside := outside q (inLayer b q bm bq)
  simpa only [List.idxOf_append,ite_eq_right pOutside,ite_eq_right qOutside]
    using Nat.add_le_add_right (before p q ap bq) lower.length

theorem append_parent_order (G : α → α → Bool) (r : α) (before written : List α)
    (s t : VirtualTree.State α) (lvl : Nat)
    (labels : Labels G r before s) (rootParent : VirtualTree.parent r s r = none)
    (through : ∀ v, v ∈ before ↔ ∃ d ≤ lvl, AtDistance G r v d)
    (preserve : ∀ v ∈ before, VirtualTree.parent r t v = VirtualTree.parent r s v)
    (oldOrder : before.Pairwise (ParentOrder r s before))
    (newOrder : written.Pairwise (ParentOrder r t before))
    (owners : ∀ v ∈ written, ∃ p, Earliest G before p v ∧ VirtualTree.parent r t v = some p)
    (distance : ∀ v ∈ written, AtDistance G r v (lvl+1)) :
    (before ++ written).Pairwise (ParentOrder r t (before ++ written)) := by
  have oldParent (v p : α) (mem : v ∈ before) (parent : VirtualTree.parent r t v = some p) :
      v ≠ r ∧ Earliest G before p v := by
    rw [preserve v mem] at parent
    have away : v ≠ r := by intro eq; rw [eq,rootParent] at parent; cases parent
    obtain ⟨q,first,stored⟩ := labels.parent v mem away
    exact ⟨away,Option.some.inj (stored.symm.trans parent) ▸ first⟩
  have newParent (v p : α) (mem : v ∈ written) (parent : VirtualTree.parent r t v = some p) :
      Earliest G before p v := by
    obtain ⟨q,first,stored⟩ := owners v mem
    exact Option.some.inj (stored.symm.trans parent) ▸ first
  have rank (p : α) (mem : p ∈ before) : (before ++ written).idxOf p = before.idxOf p := by
    simp only [List.idxOf_append,ite_eq_left mem]
  refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ oldOrder
    intro a b am bm earlier p q ap bq
    rw [rank p (oldParent a p am ap).2.1,rank q (oldParent b q bm bq).2.1]
    exact earlier p q ((preserve a am).symm.trans ap) ((preserve b bm).symm.trans bq)
  · apply List.Pairwise.imp_of_mem _ newOrder
    intro a b am bm earlier p q ap bq
    rw [rank p (newParent a p am ap).1,rank q (newParent b q bm bq).1]
    exact earlier p q ap bq
  · intro a am b bm p q ap bq
    obtain ⟨away,firstP⟩ := oldParent a p am ap
    have firstQ := newParent b q bm bq
    obtain ⟨ad,upper,aMetric⟩ := (through a).mp am
    obtain ⟨w,k,wMetric,edge,step⟩ := last_shortest_step G r a ad away aMetric
    have wm := (through w).mpr ⟨k,by omega,wMetric⟩
    obtain ⟨qd,qUpper,qMetric⟩ := (through q).mp firstQ.1
    have qLower := (distance b bm).2 (qd+1) (.step qMetric.1 firstQ.2.1)
    obtain ⟨wl,wField,wStored⟩ := labels.shortest w wm
    obtain ⟨ql,qField,qStored⟩ := labels.shortest q firstQ.1
    have wDepth := distance_determined G r w wl k wStored wMetric
    have qDepth := distance_determined G r q ql qd qStored qMetric
    have separates : before.idxOf w < before.idxOf q := by
      apply Nat.lt_of_not_ge
      intro contrary
      have nondecreasing := stored_level_mono G r before s labels q w firstQ.1 wm contrary
      simp only [storedLevel,wField,qField,Option.getD_some] at nondecreasing
      omega
    rw [rank p firstP.1,rank q firstQ.1]
    exact Nat.le_trans (firstP.2.2 w wm edge) (Nat.le_of_lt separates)

end DynamicLexBFS.OrdinaryBFSInsertionLayerOrder

