module
public import OrdinaryBFSInsertionFinishNumbering

@[expose] public section

set_option autoImplicit false

/-! BFS:14,18–25. The guarded active return stores exact shortest
levels and first predecessors in its actual emitted order. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionFinishLabels
open OrdinaryBFSState OrdinaryBFSInsertionEntry OrdinaryBFSInsertionLabels
open OrdinaryBFSInsertionFinishNumbering OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents
open OrdinaryBFSLiveSweepRows ActualDistances Completion
open OrdinaryBFSSecondWindow
variable {α : Type} [DecidableEq α]

theorem first_of_earliest (G : α → α → Bool) (r : α) (order : List α) (p v : α)
    (unique : order.Nodup) (away : v ≠ r) (chosen : Earliest G order p v) :
    ParentState.first G r order v = some p := by
  cases found : ParentState.first G r order v with
  | none =>
    have missing : order.find? (fun u => G u v) = none := by simpa [ParentState.first,away] using found
    exact False.elim ((List.find?_eq_none.mp missing p chosen.1) chosen.2.1)
  | some q =>
    have ⟨member,edge⟩ := ArxivBFSBridge.first_edges G r v q order found
    have qp := earliest_le G r order v q p unique away found chosen.1 chosen.2.1
    have pq := chosen.2.2 q member edge
    exact congrArg some (equal_rank r order q p member chosen.1 (Nat.le_antisymm qp pq))

theorem stored_level_mono (G : α → α → Bool) (r : α) (order : List α) (tree : VirtualTree.State α)
    (labels : Labels G r order tree) (a b : α) (am : a ∈ order) (bm : b ∈ order)
    (before : order.idxOf a ≤ order.idxOf b) : storedLevel tree a ≤ storedLevel tree b :=
  OrdinaryBFSInsertionLayerOrder.stored_level_mono G r order tree labels a b am bm before

omit [DecidableEq α] in
theorem last_shortest_step (G : α → α → Bool) (r v : α) (d : Nat) (away : v ≠ r)
    (metric : AtDistance G r v d) :
    ∃ p k, AtDistance G r p k ∧ G p v = true ∧ d = k+1 :=
  OrdinaryBFSInsertionLayerOrder.last_shortest_step G r v d away metric

theorem returned_shortest_parents (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (write : Nat) (out : ActiveReturn α) (order : List α)
    (returned : Returned (Dynamic.update true E x y) r old write out order) :
    let G := Dynamic.update true E x y
    let tree := out.body.tree
    ShortestOn G r order (storedLevel tree) ∧
      VirtualTree.parent r tree = ParentState.first G r order ∧
      order.Pairwise (fun a b => storedLevel tree a ≤ storedLevel tree b) ∧
      (∀ v ∈ order, v ≠ r → ∃ p ∈ order, G p v = true ∧
        VirtualTree.parent r tree v = some p ∧ storedLevel tree v = storedLevel tree p+1) := by
  let G := Dynamic.update true E x y
  let t := out.body.tree
  let labels := returned.labels
  refine ⟨?_,?_,labels.sorted,?_⟩
  · intro v member
    obtain ⟨d,stored,metric⟩ := labels.shortest v member
    simpa only [storedLevel,stored,Option.getD_some,AtDistance] using metric
  · funext v
    by_cases root : v = r
    · subst v
      simp [VirtualTree.parent,returned.ready.tree.root_parent,ParentState.first]
    · by_cases known : v ∈ order
      · obtain ⟨p,earliest,stored⟩ := labels.parent v known root
        exact stored.trans (first_of_earliest G r order p v returned.ready.written.unique root earliest).symm
      · have unreachable : ¬Reachable G r v := fun hit => known ((returned.coverage v).mp hit)
        have absent := ((returned_tree_domain E r old valid x y write out order returned).2 v unreachable).1
        rw [absent]
        cases first : ParentState.first G r order v with
        | none => rfl
        | some p =>
          obtain ⟨member,arc⟩ := ArxivBFSBridge.first_edges G r v p order first
          exact False.elim (unreachable (.step ((returned.coverage p).mpr member) arc))
  · intro v member away
    obtain ⟨p,earliest,owner⟩ := labels.parent v member away
    obtain ⟨d,vLevel,vMetric⟩ := labels.shortest v member
    obtain ⟨q,k,qMetric,edge,tight⟩ := last_shortest_step G r v d away vMetric
    have qMember := (returned.coverage q).mp (Metric.walk_reachable G r qMetric.1)
    obtain ⟨d₁,pLevel,pMetric⟩ := labels.shortest p earliest.1
    obtain ⟨d₂,qStored,qProof⟩ := labels.shortest q qMember
    change t.level p = some d₁ at pLevel
    change t.level q = some d₂ at qStored
    change t.level v = some d at vLevel
    have known := distance_determined G r q d₂ k qProof qMetric
    have first := earliest.2.2 q qMember edge
    have before := stored_level_mono G r order t labels p q earliest.1 qMember first
    simp only [storedLevel,pLevel,qStored,Option.getD_some] at before
    have bounded := vMetric.2 (d₁+1) (.step pMetric.1 earliest.2.1)
    refine ⟨p,earliest.1,earliest.2.1,owner,?_⟩
    change storedLevel t v = storedLevel t p+1
    simp only [storedLevel,vLevel,pLevel,Option.getD_some]
    omega

theorem three_point_of_parent_order (G : α → α → Bool) (r : α) (order : List α)
    (t : VirtualTree.State α) (labels : Labels G r order t) (unique : order.Nodup)
    (ordered : order.Pairwise (ParentOrder r t order)) : ArxivBFSBridge.ThreePoint G r order := by
  let atPos := Relabel.position order r
  have rootAt : atPos 0 = r := by
    simp only [atPos,Relabel.position,List.getD_eq_getElem?_getD,←List.head?_eq_getElem?,labels.root,Option.getD_some]
  intro i j k ij jk hk edge missing
  have hi : i < order.length := by omega
  have hj : j < order.length := by omega
  have rootRank : order.idxOf r = 0 := by
    have first := ActualDistances.position_index order r unique 0 (by omega)
    exact rootAt ▸ first
  have away (n : Nat) (pos : 0 < n) (bound : n < order.length) : atPos n ≠ r := by
    have rank := ActualDistances.position_index order r unique n bound
    intro eq
    change Relabel.position order r n = r at eq
    rw [eq,rootRank] at rank
    omega
  have im := Relabel.position_mem order r i hi
  obtain ⟨p,firstP,ownsP⟩ := labels.parent (atPos j) (Relabel.position_mem order r j hj) (away j (by omega) hj)
  obtain ⟨q,firstQ,ownsQ⟩ := labels.parent (atPos k) (Relabel.position_mem order r k hk) (away k (by omega) hk)
  have bound := firstQ.2.2 (atPos i) im edge
  have parentRanks := List.pairwise_iff_getElem.mp ordered j k hj hk jk
  rw [←Relabel.position_eq order r j hj,←Relabel.position_eq order r k hk] at parentRanks
  have comparison := parentRanks p q ownsP ownsQ
  have sameIndex := ActualDistances.position_index order r unique i hi
  change order.idxOf (atPos i) = i at sameIndex
  have prior : order.idxOf p < i := by
    have weak : order.idxOf p ≤ i := by omega
    by_cases equality : order.idxOf p = i
    · have same := equal_rank r order p (atPos i) firstP.1 im (equality.trans sameIndex.symm)
      have arc := same ▸ firstP.2.1
      rw [missing] at arc
      cases arc
    · omega
  exact ⟨order.idxOf p,prior,by simpa only [at_index order r p firstP.1] using firstP.2.1⟩

theorem returned_bfs_order (G : α → α → Bool) (r : α) (old : State α) (write : Nat)
    (out : ActiveReturn α) (order : List α) (returned : Returned G r old write out order) :
    ArxivBFSBridge.BFSOrder G r order :=
  ⟨returned.labels.root,returned.ready.written.unique,returned.coverage,
    three_point_of_parent_order G r order out.body.tree returned.labels returned.ready.written.unique returned.parentOrder⟩

theorem returned_valid_view (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (write : Nat) (out : ActiveReturn α) (order : List α)
    (returned : Returned (Dynamic.update true E x y) r old write out order) :
    ArxivBFSBridge.ValidView (Dynamic.update true E x y) r order
      (VirtualTree.parent r out.body.tree) (storedLevel out.body.tree) := by
  let G := Dynamic.update true E x y
  let tree := out.body.tree
  obtain ⟨shortest,_,_,tight⟩ := returned_shortest_parents E r old valid x y write out order returned
  refine ⟨returned_bfs_order G r old write out order returned,
    VirtualTree.root_normalized r tree returned.ready.tree,shortest,?_,?_,?_,tight⟩
  · simp only [storedLevel,returned.ready.tree.root_level,Option.getD_some]
  · intro i j before hj
    have hi : i < order.length := by omega
    have unique := returned.ready.written.unique
    apply stored_level_mono G r order tree returned.labels _ _
      (Relabel.position_mem order r i hi) (Relabel.position_mem order r j hj)
    rwa [ActualDistances.position_index order r unique i hi,ActualDistances.position_index order r unique j hj]
  · intro v absent
    exact ((returned_tree_domain E r old valid x y write out order returned).2 v
      (fun reachable => absent ((returned.coverage v).mp reachable))).1

end DynamicLexBFS.OrdinaryBFSInsertionFinishLabels
