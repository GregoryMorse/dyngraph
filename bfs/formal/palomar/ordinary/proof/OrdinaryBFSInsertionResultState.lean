module
public import OrdinaryBFSInsertionFinishLabels

@[expose] public section

set_option autoImplicit false

/-! S05.insertion and BFS:21–25. The guarded ordinary insertion
preserves the full logical BFS state. The final state reads the actual
positions and level endpoints, and its ordered child lists agree with
the actual linked tree and stored row sizes. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionResultState
open OrdinaryBFSState OrdinaryBFSInsertionEntry OrdinaryBFSInsertionFinishLabels OrdinaryBFSInsertionFinishNumbering
open OrdinaryBFSInsertionLabels OrdinaryBFSInsertionOwnerRows OrdinaryBFSFirstLayerTree OrdinaryBFSInsertionWindow
open OrdinaryBFSRowCounts OrdinaryBFSParentLoop Completion
variable {α : Type} [DecidableEq α]

theorem returned_rows (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (write : Nat) (out : ActiveReturn α) (done : List α)
    (returned : Returned (Dynamic.update true E x y) r old write out done) :
    ∀ p, PrefixRow r out.body.tree done p := by
  let tree := out.body.tree
  have model : VirtualTree.Model r tree := returned.ready.tree
  obtain ⟨ends,size,_⟩ := returned_level_ends _ r old write out done returned
  have bounded (v : α) (mem : v ∈ done) : storedLevel tree v ≤ out.exit.depth := by
    apply Nat.le_of_not_gt
    intro beyond
    have missing : out.exit.ends[storedLevel tree v]? = none :=
      Array.getElem?_eq_none_iff.mpr (by omega)
    have appears : storedLevel tree v ∈ done.map (storedLevel tree) :=
      List.mem_map.mpr ⟨v,mem,rfl⟩
    rw [ends] at missing
    change LevelEnds.endpoint (done.map (storedLevel tree)) (storedLevel tree v) = none at missing
    rw [LevelEnds.endpoint,ite_eq_left appears] at missing
    cases missing
  have domain := (returned_tree_domain E r old valid x y write out done returned).1
  obtain ⟨_,_,_,tight⟩ := returned_shortest_parents E r old valid x y write out done returned
  intro p
  by_cases processed : p ∈ done ∧ storedLevel tree p < out.exit.depth
  · exact returned.rows p processed.1 processed.2
  · have noChild (v : α) : VirtualTree.parent r tree v ≠ some p := by
      intro stored
      have nonroot : v ≠ r := by
        intro same
        subst v
        rw [VirtualTree.root_normalized r tree model] at stored
        cases stored
      have raw := (VirtualTree.parent_some_raw r tree v p stored).1
      have vMem := (returned.coverage v).mp ((domain v).mp (model.parent_present v p raw).1)
      obtain ⟨q,qMem,_,parent,depth⟩ := tight v vMem nonroot
      have same : q = p := Option.some.inj (parent.symm.trans stored)
      subst q
      change storedLevel tree v = storedLevel tree p+1 at depth
      have limit := bounded v vMem
      exact processed ⟨qMem,by omega⟩
    obtain ⟨row,physical⟩ := exists_row r tree model p
    have empty : row = [] := by
      cases row with
      | nil => rfl
      | cons v vs =>
        have parent := ((row_spec r tree model p _ physical).2 v).mp (by simp)
        exact False.elim (noChild v parent)
    have filtered : done.filter (fun v => decide (VirtualTree.parent r tree v = some p)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v _
      simp [noChild v]
    change ChildRow r tree p (done.filter (fun v => decide (VirtualTree.parent r tree v = some p)))
    rwa [filtered,←empty]

def returnedState (r : α) (out : ActiveReturn α) (done : List α) : State α :=
  { order := done
    parent := VirtualTree.parent r out.body.tree
    level := storedLevel out.body.tree
    children := fun p => done.filter (fun v => decide (VirtualTree.parent r out.body.tree v = some p))
    index := out.body.numbering.index
    ends := fun k => out.exit.ends[k]? }

theorem returned_joint_state (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (write : Nat) (out : ActiveReturn α) (done : List α)
    (returned : Returned (Dynamic.update true E x y) r old write out done) :
    let state := returnedState r out done
    Valid (Dynamic.update true E x y) r state ∧ Linked r state out.body.tree ∧
      (∀ p, out.sizes p = (state.children p).length) ∧
      (∀ i, 0 < i → out.body.numbering.read i = done[i-1]?) := by
  let state := returnedState r out done
  have rows := returned_rows E r old valid x y write out done returned
  have numbers := returned_numbering E r old valid x y write out done returned
  have ends := (returned_level_ends _ r old write out done returned).1
  have first := (returned_shortest_parents E r old valid x y write out done returned).2.1
  have view := returned_valid_view E r old valid x y write out done returned
  refine ⟨⟨view,first,fun _ => rfl,numbers.1,ends⟩,?_,?_,numbers.2.1⟩
  · refine ⟨returned.ready.tree,?_,rows⟩
    funext v
    by_cases member : v ∈ done
    · obtain ⟨d,level,_⟩ := returned.labels.shortest v member
      simp [guardState,returnedState,storedLevel,member,level]
    · have unreachable : ¬Reachable (Dynamic.update true E x y) r v :=
        fun reach => member ((returned.coverage v).mp reach)
      have absent := ((returned_tree_domain E r old valid x y write out done returned).2 v unreachable).2
      simp [guardState,returnedState,member,absent]
  · intro p
    exact correct_read r out.body.tree out.sizes p _ returned.ready.tree returned.sizes (rows p)

theorem insert_preserves_joint_state (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (stored : ∀ k, ends[k]? = old.ends k) (x y : α) (fuel : Nat) (V : List α)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (inUniverse : ∀ v, Reachable (Dynamic.update true E x y) r v → v ∈ V) (room : V.length+1 ≤ fuel) :
    let G := Dynamic.update true E x y
    (insert succ r old tree sizes ends x y fuel = some .unchanged ∧ Valid G r old ∧ Linked r old tree) ∨
      (∃ out done, insert succ r old tree sizes ends x y fuel = some (.repaired out) ∧
        let state := returnedState r out done
        Valid G r state ∧ Linked r state out.body.tree ∧
        (∀ p, out.sizes p = (state.children p).length) ∧
        (∀ i, 0 < i → out.body.numbering.read i = done[i-1]?)) := by
  rcases insert_terminates E succ r old valid tree linked sizes counts ends stored x y fuel V
      successors inUniverse room with ⟨same,correct⟩ | ⟨out,_,w,done,exec,_,returned⟩
  · exact Or.inl ⟨same,correct,linked⟩
  · exact Or.inr ⟨out,done,exec,returned_joint_state E r old valid x y w.write out done returned⟩

end DynamicLexBFS.OrdinaryBFSInsertionResultState
