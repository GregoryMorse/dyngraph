module
public import OrdinaryBFSDeletionPrescan
public import OrdinaryBFSDeletionCandidateTable

@[expose] public section

set_option autoImplicit false

/-! BFS:27 and S06.deletion. Traverse the old subtree in successive child
layers, retaining the owner of each visit. Empty buckets have no visits. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionTraversal
open OrdinaryBFSState OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionCandidateTable
open ArxivBFSBridge Completion
variable {α : Type}

/-- Visit pairs store the owner followed by the vertex being scanned. -/
def next (children : α → List α) (layer : List (α × α)) : List (α × α) :=
  layer.flatMap (fun visit => (children visit.2).map (fun child => (visit.2, child)))

def walk (children : α → List α) : Nat → List (α × α) → Option (List (α × α))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel+1, v :: vs => (walk children fuel (next children (v::vs))).map ((v::vs) ++ ·)

theorem next_mem (children : α → List α) (layer : List (α × α)) (p v : α) :
    (p,v) ∈ next children layer ↔ (∃ a, (a,p) ∈ layer) ∧ v ∈ children p := by
  simp only [next,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,seen,c,hc,eq⟩
    cases eq
    exact ⟨⟨a,seen⟩,hc⟩
  · rintro ⟨⟨a,seen⟩,hc⟩
    exact ⟨(a,p),seen,v,hc,rfl⟩

theorem below_trans (parent : α → Option α) (a b v : α)
    (lead : Below parent a b) (tail : Below parent b v) : Below parent a v := by
  induction tail with
  | start => exact lead
  | child _ edge ih => exact .child ih edge

theorem below_first (parent : α → Option α) (p v : α) (path : Below parent p v) :
    v = p ∨ ∃ u, parent u = some p ∧ Below parent u v := by
  induction path with
  | start => exact Or.inl rfl
  | @child w v _ edge ih =>
    rcases ih with rfl | ⟨u,head,rest⟩
    · exact Or.inr ⟨v,edge,.start⟩
    · exact Or.inr ⟨u,head,.child rest edge⟩

theorem walk_mem (children : α → List α) (parent : α → Option α)
    (rows : ∀ p v, v ∈ children p ↔ parent v = some p)
    (fuel : Nat) (layer out : List (α × α)) (returned : walk children fuel layer = some out) (v : α) :
    (∃ p, (p,v) ∈ out) ↔ ∃ p u, (p,u) ∈ layer ∧ Below parent u v := by
  induction fuel generalizing layer out with
  | zero =>
    cases layer with
    | nil => simp_all [walk]
    | cons a as => simp [walk] at returned
  | succ fuel ih =>
    cases layer with
    | nil => simp_all [walk]
    | cons a as =>
      cases exec : walk children fuel (next children (a::as)) with
      | none => simp [walk,exec] at returned
      | some rest =>
        have same : a::as ++ rest = out := by simpa [walk,exec] using returned
        subst out
        have deeper := ih (next children (a::as)) rest exec
        constructor
        · rintro ⟨p,inOutput⟩
          rcases List.mem_append.mp inOutput with seen | later
          · exact ⟨p,v,seen,.start⟩
          · obtain ⟨owner,u,present,tail⟩ := deeper.mp ⟨p,later⟩
            obtain ⟨⟨previous,source⟩,child⟩ := (next_mem children (a::as) owner u).mp present
            exact ⟨previous,owner,source,below_trans parent owner u v
              (.child .start ((rows owner u).mp child)) tail⟩
        · rintro ⟨p,u,seen,path⟩
          rcases below_first parent u v path with rfl | ⟨w,edge,tail⟩
          · exact ⟨p,List.mem_append_left rest seen⟩
          · have present := (next_mem children (a::as) u w).mpr ⟨⟨p,seen⟩,(rows u w).mpr edge⟩
            obtain ⟨owner,later⟩ := deeper.mpr ⟨u,w,present,tail⟩
            exact ⟨owner,List.mem_append_right (a::as) later⟩

theorem walk_visit_parent (children : α → List α) (parent : α → Option α)
    (rows : ∀ p v, v ∈ children p ↔ parent v = some p)
    (fuel : Nat) (layer out : List (α × α)) (returned : walk children fuel layer = some out)
    (edges : ∀ p v, (p,v) ∈ layer → parent v = some p) :
    ∀ p v, (p,v) ∈ out → parent v = some p := by
  induction fuel generalizing layer out with
  | zero =>
    cases layer with
    | nil => simp_all [walk]
    | cons a as => simp [walk] at returned
  | succ fuel ih =>
    cases layer with
    | nil => simp_all [walk]
    | cons a as =>
      cases exec : walk children fuel (next children (a::as)) with
      | none => simp [walk,exec] at returned
      | some rest =>
        have same : a::as ++ rest = out := by simpa [walk,exec] using returned
        subst out
        intro p v seen
        rcases List.mem_append.mp seen with current | later
        · exact edges p v current
        · refine ih _ _ exec (fun b w inNext => ?_) p v later
          exact (rows b w).mp ((next_mem children (a::as) b w).mp inNext).2

variable [DecidableEq α]

theorem parent_member (E : α → α → Bool) (r : α) (old : State α)
    (valid : Valid E r old) (p v : α) (parent : old.parent v = some p) :
    v ∈ old.order := by
  by_cases seen : v ∈ old.order
  · exact seen
  · rw [valid.view.outside v seen] at parent
    cases parent

theorem children_exact (E : α → α → Bool) (r : α) (old : State α)
    (valid : Valid E r old) (p v : α) :
    v ∈ old.children p ↔ old.parent v = some p := by
  rw [valid.childLists p]
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right, fun hp => ⟨parent_member E r old valid p v hp,hp⟩⟩

theorem below_index (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (y v : α) (descendant : Below old.parent y v) : old.order.idxOf y ≤ old.order.idxOf v := by
  induction descendant with
  | start => exact Nat.le_refl _
  | @child p v _ edge ih =>
    have notRoot : v ≠ r := by
      intro eq
      rw [eq,valid.view.root_parent] at edge
      cases edge
    exact Nat.le_trans ih (Nat.le_of_lt
      (earlier_parent E r old valid v p (parent_member E r old valid p v edge) notRoot edge).2)

theorem deleted_parent_outside (E : α → α → Bool) (r : α) (old : State α)
    (valid : Valid E r old) (x y : α) (treeEdge : old.parent y = some x) :
    ¬ Below old.parent y x := by
  intro inside
  have notRoot : y ≠ r := by
    intro eq
    rw [eq,valid.view.root_parent] at treeEdge
    cases treeEdge
  have h := (earlier_parent E r old valid y x (parent_member E r old valid x y treeEdge) notRoot treeEdge).2
  have h' := below_index E r old valid y x inside
  omega

theorem walk_stops (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (fuel : Nat) (layer : List (α × α))
    (room : ∀ p v, (p,v) ∈ layer → v ∈ old.order ∧ old.order.length ≤ old.order.idxOf v + fuel) :
    ∃ visits, walk old.children fuel layer = some visits := by
  induction fuel generalizing layer with
  | zero =>
    cases layer with
    | nil => exact ⟨[],rfl⟩
    | cons a as =>
      obtain ⟨seen,limit⟩ := room a.1 a.2 (by cases a; simp)
      have strict := List.idxOf_lt_length_of_mem seen
      omega
  | succ fuel ih =>
    cases layer with
    | nil => exact ⟨[],rfl⟩
    | cons a as =>
      have enough (p v : α) (member : (p,v) ∈ next old.children (a::as)) :
          v ∈ old.order ∧ old.order.length ≤ old.order.idxOf v + fuel := by
        obtain ⟨⟨owner,prev⟩,child⟩ := (next_mem old.children (a::as) p v).mp member
        have chosen := (children_exact E r old valid p v).mp child
        have notRoot : v ≠ r := by
          intro eq
          rw [eq,valid.view.root_parent] at chosen
          cases chosen
        have seen := parent_member E r old valid p v chosen
        have after := (earlier_parent E r old valid v p seen notRoot chosen).2
        have bound := (room owner p prev).2
        exact ⟨seen,by omega⟩
      obtain ⟨rest,done⟩ := ih _ enough
      exact ⟨(a::as) ++ rest,by simp [walk,done]⟩

theorem subtree_walk (E : α → α → Bool) (r : α) (old : State α)
    (valid : Valid E r old) (x y : α) (treeEdge : old.parent y = some x) :
    ∃ visits, walk old.children old.order.length [(x,y)] = some visits ∧
      ∀ v, (∃ p, (p,v) ∈ visits) ↔ Below old.parent y v := by
  obtain ⟨visits,returned⟩ := walk_stops E r old valid old.order.length [(x,y)] (by
    intro a b member
    have same := List.mem_singleton.mp member
    have eq : b = y := congrArg Prod.snd same
    subst b
    exact ⟨parent_member E r old valid x y treeEdge,Nat.le_add_left _ _⟩)
  refine ⟨visits,returned,fun v => ?_⟩
  rw [walk_mem old.children old.parent (children_exact E r old valid) _ _ _ returned]
  constructor
  · rintro ⟨a,b,seen,path⟩
    have eq : b = y := congrArg Prod.snd (List.mem_singleton.mp seen)
    exact eq ▸ path
  · intro path
    exact ⟨x,y,by simp,path⟩

theorem candidate_of_reached (E : α → α → Bool) (r x y v : α) (old : State α)
    (valid : Valid E r old) (treeEdge : old.parent y = some x) (pred : α → List α)
    (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (visited : List (α × α)) (returned : walk old.children old.order.length [(x,y)] = some visited)
    (inside : Below old.parent y v) (reachable : Reachable (Dynamic.update false E x y) r v) :
    ∃ a b, ¬ Below old.parent y a ∧
      b ∈ collectCandidates old pred (fun _ => []) (visited.map Prod.snd) a ∧
      InsidePath (Dynamic.update false E x y) (Below old.parent y) b v := by
  obtain ⟨a,b,p,chosen,apart,outside,entry,edge,path⟩ :=
    admitted_candidate E r x y v old valid treeEdge pred rows inside reachable
  have reached := (walk_mem old.children old.parent (children_exact E r old valid) _ _ _ returned b).mpr
    ⟨x,y,by simp,entry⟩
  obtain ⟨owner,occurs⟩ := reached
  have scanned : b ∈ visited.map Prod.snd := List.mem_map.mpr ⟨(owner,b),occurs,rfl⟩
  exact ⟨a,b,outside,(collectCandidates_mem old pred (fun _ => []) _ a b).mpr
    (Or.inr ⟨scanned,edge,apart,by simp [chosen]⟩),path⟩

end DynamicLexBFS.OrdinaryBFSDeletionTraversal
