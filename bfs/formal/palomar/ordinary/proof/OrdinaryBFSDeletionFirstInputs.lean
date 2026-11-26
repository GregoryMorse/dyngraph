module
public import OrdinaryBFSDeletionFirstWindow
public import OrdinaryBFSDeletionWindowUnique
public import OrdinaryBFSDeletionCandidateEdges
public import OrdinaryBFSDeletionWindowCoverage

@[expose] public section

set_option autoImplicit false

/-! BFS:26–28. The actual repair entry reads precisely the owner layer.
The retained prefix lies outside the deleted subtree, and its stored
parents cannot be among the pending owners. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFirstInputs
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSInsertionWindow
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstWindow
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionTraversal OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionVisitOrder OrdinaryBFSDeletionFlagPartition
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionRepairState OrdinaryBFSNumberingSweep
open OrdinaryBFSRowCounts
open OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionWindowUnique OrdinaryBFSDeletionWindowCoverage
open ArxivBFSBridge Relabel
variable {α : Type} [DecidableEq α]

structure FirstFacts (r x y : α) (old : State α) (pred : α → List α) (start : Active α) : Prop where
  ready : TreeReady r (initialBody start)
  domain : ∀ v, start.tree.present v = true ↔ v ∈ old.order
  parents : ∀ v, VirtualTree.parent r start.tree v = if v = y then none else old.parent v
  depth : start.depth = old.level x + 1
  positive : 0 < start.window.first
  within : start.window.first ≤ start.window.last
  bounded : start.window.last ≤ old.order.length
  write : start.window.write = start.window.last + 1
  numbering : start.numbering = fromState old start.window.write
  span : ∀ j, j < old.order.length →
    (start.window.first ≤ j+1 ∧ j+1 ≤ start.window.last ↔
      old.level (position old.order r j) = old.level x)
  endpoint : old.ends (old.level x) = some start.window.last
  partition : ∀ v, Below old.parent y v ↔ start.scan.monitor v = true ∨ start.scan.unreachable v = true
  listed : ∀ p v, v ∈ start.scan.candidates p ↔ Below old.parent y v ∧ p ∈ pred v ∧ p ≠ v ∧
    old.parent p ≠ none

theorem window_endpoint (old : State α) (r x : α) (w : Window)
    (entered : window old r x (old.level x+1) = some w) : old.ends (old.level x) = some w.last := by
  cases last : old.ends (old.level x) with
  | none => simp [window,last] at entered
  | some stop =>
    by_cases root : x = r
    · subst x
      have eq : (⟨1,stop,stop+1⟩ : Window) = w := by simpa [window,last] using entered
      subst w
      rfl
    · cases first : old.ends (old.level x-1) with
      | none => simp [window,last,root,first] at entered
      | some beginAt =>
        have eq : (⟨beginAt+1,stop,stop+1⟩ : Window) = w := by simpa [window,last,root,first] using entered
        subst w
        rfl

theorem read_owner_index (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (next i : Nat) (p : α) (record : (fromState old next).read i = some p) :
    p ∈ old.order ∧ i = old.order.idxOf p + 1 := by
  have positive : 0 < i := by
    cases i with
    | zero => simp [fromState] at record
    | succ i => omega
  have picked : old.order[i-1]? = some p := by simpa [fromState,Nat.ne_of_gt positive] using record
  have present := List.mem_of_getElem? picked
  have written := (base_inverse E r old valid next).2 (i-1) p picked
  change old.index p = some (i-1+1) at written
  rw [valid.index p,ite_eq_left present] at written
  have eq := Option.some.inj written
  exact ⟨present,by omega⟩

theorem read_at_rank (old : State α) (next : Nat) (p : α) (mem : p ∈ old.order) :
    (fromState old next).read (old.order.idxOf p + 1) = some p := by
  have within := List.idxOf_lt_length_of_mem mem
  simp [fromState,List.getElem?_eq_getElem within,List.getElem_idxOf]

theorem owner_window (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (pred : α → List α) (start : Active α) (facts : FirstFacts r x y old pred start) (p : α) :
    (∃ j, start.window.first ≤ j ∧ j < start.window.first+(start.window.last+1-start.window.first) ∧
      start.numbering.read j = some p) ↔ p ∈ old.order ∧ old.level p = old.level x := by
  have bounds := facts.within
  constructor
  · rintro ⟨j,lower,upper,read⟩
    rw [facts.numbering] at read
    obtain ⟨member,jEq⟩ := read_owner_index E r old valid _ _ _ read
    have span := facts.span (old.order.idxOf p) (List.idxOf_lt_length_of_mem member)
    rw [at_index old.order r p member] at span
    exact ⟨member,span.1 ⟨by omega,by omega⟩⟩
  · rintro ⟨member,depth⟩
    have span := facts.span (old.order.idxOf p) (List.idxOf_lt_length_of_mem member)
    rw [at_index old.order r p member] at span
    obtain ⟨lo,hi⟩ := span.2 depth
    exact ⟨old.order.idxOf p+1,lo,by omega,by rw [facts.numbering]; exact read_at_rank old _ p member⟩

theorem prefix_window (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (pred : α → List α) (start : Active α) (facts : FirstFacts r x y old pred start) (v : α) :
    v ∈ old.order.take start.window.last ↔ v ∈ old.order ∧ old.level v ≤ old.level x := by
  have exactEnd := (level_end E r old valid (old.level x) start.window.last facts.endpoint).2.2.2
  constructor
  · intro mem
    obtain ⟨j,index,read⟩ := List.mem_take_iff_getElem.mp mem
    have bound : j < old.order.length := by
      have := facts.bounded
      omega
    have depth := (exactEnd j bound).2 (by omega)
    rw [position_eq old.order r j bound,read] at depth
    exact ⟨List.mem_of_mem_take mem,depth⟩
  · rintro ⟨mem,depth⟩
    have j := List.idxOf_lt_length_of_mem mem
    have cut := exactEnd (old.order.idxOf v) j
    rw [at_index old.order r v mem] at cut
    have before := cut.1 depth
    exact List.mem_take_iff_getElem.mpr ⟨_,by omega,List.getElem_idxOf _⟩

theorem first_guard_facts (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) :
    ∃ start, prepare old r tree sizes x y pred = some (.repair start) ∧
      linkedScan old r tree sizes x y pred = some start.scan ∧ FirstFacts r x y old pred start := by
  obtain ⟨start,entered,scanned,model,correct,parents,_,present,depth,positive,ordered,bounded,write,numbering⟩ :=
    active_guard E r x y old valid tree linked sizes counts pred rows edge
  have yin := parent_member E r old valid x y edge
  have notRoot : y ≠ r := by
    intro same
    rw [same,valid.view.root_parent] at edge
    cases edge
  have xin := (earlier_parent E r old valid y x yin notRoot edge).1
  obtain ⟨w,windowRead,_,_,_,_,span⟩ := parent_window E r old valid x xin
  have depthX : tree.level x = some (old.level x) := by simp [linked.levels,guardState,xin]
  have depthY : tree.level y = some (old.level y) := by simp [linked.levels,guardState,yin]
  have parentView : VirtualTree.parent r tree = old.parent :=
    congrArg AuxFields.State.parent (linked_fields E r old tree valid linked)
  have canonical : prepare old r tree sizes x y pred = some (.repair
      ⟨start.scan,(VirtualEdges.removeEdge r tree x y).1,moveCounts sizes (some x) none,
        w,fromState old w.write,old.level x+1⟩) := by
    simp [prepare,depthX,depthY,parentView,edge,scanned,windowRead]
  have chosen := Entry.repair.inj (Option.some.inj (entered.symm.trans canonical))
  have adopts : start.window = w := congrArg Active.window chosen
  obtain ⟨actual,finished,listed,_,_,_⟩ := linked_scan_correct E r x y old valid tree linked sizes counts edge pred rows
  have scanEq : actual = start.scan := Option.some.inj (finished.symm.trans scanned)
  subst actual
  refine ⟨start,entered,scanned,⟨⟨model,correct⟩,?_,?_,depth,positive,ordered,bounded,write,
    numbering,?_,?_,(linked_scan_partition E r x y old valid tree linked sizes counts edge pred rows start.scan scanned).1,
    listed⟩⟩
  · intro v
    rw [present]
    exact linked_presence r old tree linked v
  · intro v
    rw [parents,parentView]
    rfl
  · rwa [adopts]
  · rw [adopts]
    exact window_endpoint old r x w windowRead

theorem first_parameters (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (pred : α → List α) (start : Active α) (facts : FirstFacts r x y old pred start)
    (edge : old.parent y = some x) :
    let i := start.window.first
    let fuel := start.window.last+1-i
    let s := initialBody start
    Pending start.scan s ∧
      (∀ owner v, v ∈ start.scan.candidates owner → v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true) ∧
      (∀ j, i ≤ j → j < i+fuel → ∃ owner, s.numbering.read j = some owner ∧ s.tree.present owner = true) ∧
      i+fuel ≤ s.numbering.next ∧
      (∀ a b p, i ≤ a → a < b → b < i+fuel →
        s.numbering.read a = some p → s.numbering.read b ≠ some p) := by
  dsimp only
  have lo := facts.positive
  have hi := facts.within
  have within := facts.bounded
  refine ⟨by intro v; simp [initialBody],?_,?_,?_,?_⟩
  · intro owner v listed
    obtain ⟨inside,_,validPair,_⟩ := (facts.listed owner v).1 listed
    have yNotRoot : y ≠ r := by
      intro same
      rw [same,valid.view.root_parent] at edge
      cases edge
    exact ⟨fun same => root_outside E r y old valid yNotRoot (same ▸ inside),validPair,
      (facts.domain v).2 (subtree_present E r x y v old valid edge inside)⟩
  · intro j lower upper
    have bound : j-1 < old.order.length := by omega
    let owner := old.order[j-1]
    refine ⟨owner,?_,(facts.domain owner).2 (List.getElem_mem bound)⟩
    change start.numbering.read j = some owner
    rw [facts.numbering]
    simp [fromState,show j ≠ 0 by omega,List.getElem?_eq_getElem bound,owner]
  · change _ ≤ start.numbering.next
    rw [facts.numbering]
    change _ ≤ start.window.write
    rw [facts.write]
    omega
  · intro a b p _ earlier _ left right
    change start.numbering.read a = some p at left
    change start.numbering.read b = some p at right
    rw [facts.numbering] at left right
    have ra := (read_owner_index E r old valid _ _ _ left).2
    have rb := (read_owner_index E r old valid _ _ _ right).2
    omega

theorem subtree_depth (E : α → α → Bool) (r x y v : α) (old : State α)
    (valid : Valid E r old) (edge : old.parent y = some x) (inside : Below old.parent y v) :
    old.level x + 1 ≤ old.level v := by
  have depth := (OrdinaryBFSInitialParent.child_depth E r old valid x y
    ((children_exact E r old valid x y).2 edge)).2.2
  rw [←depth]
  exact level_below E r old valid y v inside

theorem first_frozen (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (pred : α → List α) (start : Active α) (facts : FirstFacts r x y old pred start)
    (edge : old.parent y = some x) (v : α) (retained : v ∈ old.order.take start.window.last) :
    (Below old.parent y v → (initialBody start).excluded v = true) ∧
      ∀ j p, start.window.first ≤ j → j < start.window.first+(start.window.last+1-start.window.first) →
        (initialBody start).numbering.read j = some p →
        VirtualTree.parent r (initialBody start).tree v ≠ some p := by
  have belowCut := ((prefix_window E r x y old valid pred start facts v).1 retained).2
  have outside : ¬ Below old.parent y v := fun inside => by
    have deeper := subtree_depth E r x y v old valid edge inside
    omega
  refine ⟨fun inside => (outside inside).elim,?_⟩
  intro j p lower upper read found
  obtain ⟨_,ownerDepth⟩ := (owner_window E r x y old valid pred start facts p).1 ⟨j,lower,upper,read⟩
  have away : v ≠ y := fun same => outside (same.symm ▸ Below.start)
  change VirtualTree.parent r start.tree v = some p at found
  rw [facts.parents v,ite_eq_right away] at found
  have childDepth := (OrdinaryBFSInitialParent.child_depth E r old valid p v
    ((children_exact E r old valid p v).2 found)).2.2
  omega

end DynamicLexBFS.OrdinaryBFSDeletionFirstInputs
