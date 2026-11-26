module
public import OrdinaryBFSDeletionFirstInputs
public import OrdinaryBFSFirstLayerMetric

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The first deletion sweep writes precisely the first repaired
shortest layer. The unaffected prefix supplies its owners. A retained
child has its surviving old edge, while an affected target is found in
the verified candidate row of a shortest predecessor. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFirstLayer
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstWindow OrdinaryBFSDeletionFirstInputs
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionTraversal OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionCandidateEdges OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionWindowUnique
open OrdinaryBFSDeletionWindowCoverage OrdinaryBFSNumberingSweep ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

theorem old_member_from_walk (E : α → α → Bool) (r x y v : α) (old : State α)
    (valid : Valid E r old) (d : Nat) (path : Metric.Walk (Dynamic.update false E x y) r v d) :
    v ∈ old.order :=
  (valid.view.bfs.2.2.1 v).1 (ArxivBFSMonotonic.deletion_reach E r x y v
    (Metric.walk_reachable _ r path))

theorem old_distance_bound (E : α → α → Bool) (r x y v : α) (old : State α)
    (valid : Valid E r old) (d : Nat) (path : Metric.Walk (Dynamic.update false E x y) r v d) :
    old.level v ≤ d :=
  (valid.view.shortest v (old_member_from_walk E r x y v old valid d path)).2 d
    (ArxivBFSMonotonic.walk_mono _ E (ArxivBFSMonotonic.delete_included E x y) r v d path)

theorem early_distances (E : α → α → Bool) (r x y v : α) (old : State α)
    (valid : Valid E r old) (edge : old.parent y = some x) (d : Nat) (early : d ≤ old.level x) :
    AtDistance (Dynamic.update false E x y) r v d ↔ v ∈ old.order ∧ old.level v = d := by
  constructor
  · intro metric
    have mem := old_member_from_walk E r x y v old valid d metric.1
    have before := old_distance_bound E r x y v old valid d metric.1
    have outside : ¬ Below old.parent y v := fun inside => by
      have deeper := subtree_depth E r x y v old valid edge inside
      omega
    have surviving := (outside_shortest E r x y v old valid mem outside).1
    exact ⟨mem,Nat.le_antisymm before (metric.2 _ surviving)⟩
  · rintro ⟨mem,level⟩
    have outside : ¬ Below old.parent y v := fun inside => by
      have deeper := subtree_depth E r x y v old valid edge inside
      omega
    rw [←level]
    exact outside_shortest E r x y v old valid mem outside

omit [DecidableEq α] in
theorem shortest_predecessor (G : α → α → Bool) (r v : α) (d : Nat)
    (metric : AtDistance G r v (d+1)) : ∃ p, AtDistance G r p d ∧ G p v = true := by
  obtain ⟨path,least⟩ := metric
  cases path with
  | @step p _ _ before edge =>
    exact ⟨p,⟨before,fun n walk => by have h := least (n+1) (.step walk edge); omega⟩,edge⟩

theorem first_hits_layer (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree) (sizes : α → Nat)
    (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) (start : Active α)
    (facts : FirstFacts r x y old pred start)
    (scanned : linkedScan old r tree sizes x y pred = some start.scan) (v : α) :
    Hit r start.scan (initialBody start) start.window.first (start.window.last+1-start.window.first) v ↔
      AtDistance (Dynamic.update false E x y) r v start.depth := by
  rw [facts.depth]
  constructor
  · rintro ⟨j,p,lo,hi,read,hit⟩
    have owner := (owner_window E r x y old valid pred start facts p).1 ⟨j,lo,hi,read⟩
    have pMetric := (early_distances E r x y p old valid edge _ (Nat.le_refl _)).2 owner
    have extend (arc : Dynamic.update false E x y p v = true) (before : old.level x+1 ≤ old.level v) :
        AtDistance (Dynamic.update false E x y) r v (old.level x+1) :=
      ⟨.step pMetric.1 arc,fun n path => Nat.le_trans before (old_distance_bound E r x y v old valid n path)⟩
    rcases hit with carried | ⟨inTable,_⟩
    · change VirtualTree.parent r start.tree v = some p at carried
      rw [facts.parents v] at carried
      by_cases removed : v = y
      · simp [removed] at carried
      · simp only [ite_eq_right removed] at carried
        have oldArc := edge_of_parent E r old valid v p carried
        have arc := (ArxivBFSNonTreeDeletion.delete_edge_preserved E x y p v
          (fun gone => removed gone.2)).trans oldArc
        have child := (OrdinaryBFSInitialParent.child_depth E r old valid p v
          ((children_exact E r old valid p v).2 carried)).2.2
        exact extend arc (by rw [child,owner.2]; exact Nat.le_refl _)
    · obtain ⟨inside,incoming,_,_⟩ := (facts.listed p v).1 inTable
      exact extend ((rows v p).1 incoming) (subtree_depth E r x y v old valid edge inside)
  · intro metric
    by_cases inside : Below old.parent y v
    · obtain ⟨p,pMetric,arc⟩ := shortest_predecessor _ r v _ metric
      have inWindow := (owner_window E r x y old valid pred start facts p).2
        ((early_distances E r x y p old valid edge _ (Nat.le_refl _)).1 pMetric)
      obtain ⟨j,lo,hi,read⟩ := inWindow
      have separate : p ≠ v := by
        intro same
        have lower := metric.2 _ (same ▸ pMetric.1)
        omega
      have target := (reached_owner_candidates E r x y old valid tree linked sizes counts edge pred rows
        start.scan scanned p v (Metric.walk_reachable _ r pMetric.1)).2 ⟨inside,separate,arc⟩
      exact ⟨j,p,lo,hi,read,.inr ⟨target,rfl⟩⟩
    · have mem := old_member_from_walk E r x y v old valid _ metric.1
      have before := old_distance_bound E r x y v old valid _ metric.1
      have survives := (outside_shortest E r x y v old valid mem inside).1
      have depth : old.level v = old.level x+1 := Nat.le_antisymm before (metric.2 _ survives)
      have nonroot : v ≠ r := by
        intro same
        rw [same,valid.view.root_level] at depth
        omega
      obtain ⟨p,inOld,_,parent,child⟩ := valid.view.parents v mem nonroot
      have owner : old.level p = old.level x := by omega
      obtain ⟨j,lo,hi,read⟩ := (owner_window E r x y old valid pred start facts p).2 ⟨inOld,owner⟩
      refine ⟨j,p,lo,hi,read,.inl ?_⟩
      have notCut : v ≠ y := fun same => inside (same.symm ▸ Below.start)
      change VirtualTree.parent r start.tree v = some p
      simpa [facts.parents v,notCut] using parent

theorem first_layer_exact (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) :
    ∃ start out, firstRepair old r tree sizes x y pred = some (.running start out) ∧
      FirstFacts r x y old pred start ∧ TreeReady r out.body ∧ Pending start.scan out.body ∧
      Prefix start.numbering out.body.numbering (old.order.take start.window.last ++ out.written) ∧
      (∀ v, v ∈ out.written ↔ AtDistance (Dynamic.update false E x y) r v start.depth) ∧
      (∀ v, v ∈ old.order.take start.window.last ++ out.written ↔
        ∃ d, d ≤ start.depth ∧ AtDistance (Dynamic.update false E x y) r v d) := by
  obtain ⟨start,entered,scanned,facts⟩ :=
    first_guard_facts E r x y old valid tree linked sizes counts pred rows edge
  obtain ⟨pending,offered,owners,before,distinct⟩ := first_parameters E r x y old valid pred start facts edge
  have targets (p v : α) (mem : v ∈ start.scan.candidates p) : Below old.parent y v :=
    ((facts.listed p v).1 mem).1
  let i := start.window.first
  let fuel := start.window.last+1-i
  let body := initialBody start
  let retained := old.order.take start.window.last
  obtain ⟨out,returned,ready,_,numbered,pendingAfter,_⟩ :=
    run_window r start.depth start.scan (Below old.parent y) facts.partition targets
      fuel i body facts.ready pending offered owners before
  have unique := run_window_unique r start.depth start.scan (Below old.parent y) facts.partition targets
    fuel i body facts.ready pending offered owners before distinct retained valid.view.bfs.2.1.take
    (first_frozen E r x y old valid pred start facts edge) out returned
  have initial : Prefix start.numbering start.numbering retained := by
    rw [facts.numbering,facts.write]
    exact begin_prefix E r old valid _ facts.bounded
  have numbering : Prefix start.numbering out.body.numbering (retained ++ out.written) := by
    rw [numbered]
    exact emit_prefix start.numbering body.numbering retained out.written initial unique
  have layer (v : α) : v ∈ out.written ↔ AtDistance (Dynamic.update false E x y) r v start.depth :=
    (run_window_members r start.depth start.scan (Below old.parent y) facts.partition targets
      fuel i body facts.ready pending offered owners before out returned v).trans
      (first_hits_layer E r x y old valid tree linked sizes counts pred rows edge start facts scanned v)
  refine ⟨start,out,?_,facts,ready,pendingAfter,numbering,layer,?_⟩
  · simp [firstRepair,entered,show runWindow r start.depth start.scan
      (start.window.last+1-start.window.first) start.window.first (initialBody start) = some out from returned]
  · intro v
    rw [List.mem_append,layer v,prefix_window E r x y old valid pred start facts v,facts.depth]
    constructor
    · rintro (⟨oldMem,lower⟩ | now)
      · exact ⟨old.level v,by omega,(early_distances E r x y v old valid edge _ lower).2 ⟨oldMem,rfl⟩⟩
      · exact ⟨_,Nat.le_refl _,now⟩
    · rintro ⟨d,upper,distance⟩
      by_cases here : d = old.level x+1
      · exact .inr (here ▸ distance)
      · have earlier : d ≤ old.level x := by omega
        obtain ⟨mem,level⟩ := (early_distances E r x y v old valid edge d earlier).1 distance
        exact .inl ⟨mem,by omega⟩

end DynamicLexBFS.OrdinaryBFSDeletionFirstLayer
