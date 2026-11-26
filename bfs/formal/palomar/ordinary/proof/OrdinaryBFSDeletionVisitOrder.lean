module
public import OrdinaryBFSDeletionLinkedScan
public import OrdinaryBFSInitialParent

@[expose] public section

set_option autoImplicit false

/-! BFS:27–28. Each vertex has one visit in the streamed prescan.
Distinct owners have disjoint child rows, and successive layers have
strictly increasing old depths. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionVisitOrder
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSInitialParent
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionTraversal OrdinaryBFSDeletionLinkedScan
variable {α : Type}

theorem next_vertices (children : α → List α) (layer : List (α × α)) :
    (next children layer).map Prod.snd = layer.flatMap (fun w => children w.2) := by
  induction layer with
  | nil => rfl
  | cons w rest ih =>
    simp only [next,List.flatMap_cons,List.map_append,List.map_map] at ih ⊢
    have mapId : (Prod.snd ∘ fun child : α => (w.2,child)) = id := rfl
    rw [mapId,List.map_id,ih]

variable [DecidableEq α]

theorem next_unique (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (layer : List (α × α)) (unique : (layer.map Prod.snd).Nodup) :
    ((next old.children layer).map Prod.snd).Nodup := by
  rw [next_vertices]
  induction layer with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨fresh,tailUnique⟩ := List.nodup_cons.mp unique
    simp only [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_,ih tailUnique,?_⟩
    · rw [valid.childLists]
      exact valid.view.bfs.2.1.filter _
    · intro v here w later equal
      subst w
      obtain ⟨owner,seen,child⟩ := List.mem_flatMap.mp later
      have ownership := Option.some.inj
        (((children_exact E r old valid pair.2 v).mp here).symm.trans
          ((children_exact E r old valid owner.2 v).mp child))
      exact fresh (List.mem_map.mpr ⟨owner,seen,ownership.symm⟩)

theorem level_below (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (y v : α) (path : Below old.parent y v) : old.level y ≤ old.level v := by
  induction path with
  | start => exact Nat.le_refl _
  | @child p v _ edge ih =>
    have depth := (child_depth E r old valid p v ((children_exact E r old valid p v).mpr edge)).2.2
    omega

theorem walk_unique (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (fuel d : Nat) (layer out : List (α × α)) (returned : walk old.children fuel layer = some out)
    (depth : ∀ p v, (p,v) ∈ layer → old.level v = d)
    (unique : (layer.map Prod.snd).Nodup) : (out.map Prod.snd).Nodup := by
  induction fuel generalizing d layer out with
  | zero =>
    cases layer with
    | nil => simp_all [walk]
    | cons a as => simp [walk] at returned
  | succ fuel ih =>
    cases layer with
    | nil => simp_all [walk]
    | cons a as =>
      let frontier := next old.children (a::as)
      have tailReturned : (walk old.children fuel frontier).map ((a::as) ++ ·) = some out := returned
      cases exec : walk old.children fuel frontier with
      | none => simp [exec] at tailReturned
      | some rest =>
        have same : (a::as) ++ rest = out := by simpa [exec] using tailReturned
        subst out
        have nextDepth (p v : α) (seen : (p,v) ∈ frontier) : old.level v = d + 1 := by
          obtain ⟨⟨owner,earlier⟩,child⟩ := (next_mem old.children (a::as) p v).mp seen
          rw [(child_depth E r old valid p v child).2.2,depth owner p earlier]
        rw [List.map_append]
        refine List.nodup_append.mpr ⟨unique,ih (d+1) frontier rest exec nextDepth
          (next_unique E r old valid (a::as) unique),?_⟩
        intro v current w later equal
        subst w
        obtain ⟨⟨p,u⟩,inside,here⟩ := List.mem_map.mp current
        obtain ⟨⟨q,z⟩,after,there⟩ := List.mem_map.mp later
        change u = v at here
        change z = v at there
        subst u
        subst z
        obtain ⟨a',b,source,path⟩ :=
          (walk_mem old.children old.parent (children_exact E r old valid) fuel frontier rest exec v).mp ⟨q,after⟩
        have lower := level_below E r old valid b v path
        have start := nextDepth a' b source
        have present := depth p v inside
        omega

theorem linked_visits_unique (E : α → α → Bool) (r : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (x y : α) (visits : List (α × α))
    (returned : linkedWalk r tree sizes x y old.order.length = some visits) :
    (visits.map Prod.snd).Nodup := by
  rw [linked_walk_eq r old tree linked sizes counts] at returned
  apply walk_unique E r old valid _ (old.level y) _ _ returned
  · intro p v mem
    have same := congrArg Prod.snd (List.mem_singleton.mp mem)
    exact congrArg old.level same
  · simp

end DynamicLexBFS.OrdinaryBFSDeletionVisitOrder
