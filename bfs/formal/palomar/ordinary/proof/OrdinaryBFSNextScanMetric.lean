module
public import OrdinaryBFSNextFrontier

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. A newly reachable or shortened vertex in the layer
after these scans has a shortest predecessor among the scanners.
Every accepted neighbor belongs to that same next layer. -/
namespace DynamicLexBFS.OrdinaryBFSNextScanMetric
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSNextFrontier
open Completion
variable {α : Type} [DecidableEq α]

def Improved (old : State α) (depth : Nat) (v : α) : Prop :=
  ∀ _ : v ∈ old.order, depth < old.level v

theorem old_lower (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v : α) (d : Nat) (metric : AtDistance (Dynamic.update true E x y) r v d)
    (member : v ∈ old.order) : d ≤ old.level v :=
  metric.2 _ (ArxivBFSMonotonic.walk_mono E _ (ArxivBFSMonotonic.insert_includes E x y)
    r v _ (h.view.shortest v member).1)

theorem old_child_depth (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (p v : α) (edge : old.parent v = some p) :
    v ∈ old.order ∧ p ∈ old.order ∧ old.level v = old.level p+1 := by
  have seen : v ∈ old.order := by
    by_cases mem : v ∈ old.order
    · exact mem
    · rw [h.view.outside v mem] at edge
      cases edge
  have away : v ≠ r := by intro same; rw [same,h.view.root_parent] at edge; cases edge
  obtain ⟨q,known,_,parent,level⟩ := h.view.parents v seen away
  have same := Option.some.inj (parent.symm.trans edge)
  exact ⟨seen,same ▸ known,same ▸ level⟩

theorem improved_along_old_edge (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (p v : α) (n : Nat) (edge : E p v = true) (changed : Improved old (n+1) v) : Improved old n p := by
  intro seen
  apply Nat.lt_of_not_ge
  intro shallow
  have path : Metric.Walk E r v (old.level p+1) := .step (h.view.shortest p seen).1 edge
  have vOld := (h.view.bfs.2.2.1 v).mp (Metric.walk_reachable E r path)
  have earliest := (h.view.shortest v vOld).2 _ path
  have later := changed vOld
  omega

theorem improved_predecessor (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v : α) (target n : Nat) (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (atNext : n = target+2) (depth : AtDistance (Dynamic.update true E x y) r v n)
    (changed : Improved old n v) :
    ∃ p, AtDistance (Dynamic.update true E x y) r p (target+1) ∧
      Improved old (target+1) p ∧ Dynamic.update true E x y p v = true := by
  let G := Dynamic.update true E x y
  obtain ⟨walk,minimal⟩ := depth
  have yDepth := (first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr (Or.inl ⟨rfl,rfl⟩)
  have away : v ≠ y := by
    intro eq
    subst v
    have impossible := minimal _ yDepth.1
    omega
  cases walk with
  | root => omega
  | @step p _ m previous edge =>
    have pLength : m = target+1 := by omega
    have shortest : AtDistance G r p m := ⟨previous,by
      intro k seen
      have bound := minimal (k+1) (.step seen edge)
      omega⟩
    have edgeOld : E p v = true := by
      by_cases tail : p = x
      · subst p
        simpa [G,Dynamic.update,Dynamic.changed,away] using edge
      · simpa [G,Dynamic.update,tail] using edge
    exact ⟨p,pLength ▸ shortest,improved_along_old_edge E r old h p v (target+1) edgeOld
      (by simpa only [atNext] using changed),edge⟩

theorem eligible_distance (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y q v : α) (target : Nat) (all : List α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (scannedShorter : ∀ u, AtDistance (Dynamic.update true E x y) r u (target+1) →
      Improved old (target+1) u → u ∈ all)
    (qDistance : AtDistance (Dynamic.update true E x y) r q (target+1))
    (edge : Dynamic.update true E x y q v = true) (away : v ≠ y) (outside : v ∉ all)
    (lower : ∀ _ : v ∈ old.order, target+2 ≤ old.level v) :
    AtDistance (Dynamic.update true E x y) r v (target+2) := by
  let G := Dynamic.update true E x y
  obtain ⟨xMem,tailLevel,_⟩ := active_bounds old x y target begins
  have classify (m : Nat) (oldWalk : Metric.Walk E r v m) : target+2 ≤ m := by
    have seen := (h.view.bfs.2.2.1 v).mp (Metric.walk_reachable E r oldWalk)
    exact Nat.le_trans (lower seen) ((h.view.shortest v seen).2 _ oldWalk)
  refine ⟨.step qDistance.1 edge,?_⟩
  intro m walk
  by_cases veryEarly : m ≤ target
  · rcases short_walk E r x y (old.level x) (h.view.shortest x xMem).2 v m walk (by omega) with old | head
    · exact classify m old
    · exact False.elim (away head.1)
  · by_cases same : m = target+1
    · rcases next_walk E r x y (old.level x) (h.view.shortest x xMem).2 v m (by omega) away walk with old | fromHead
      · exact classify m old
      · have earlier : AtDistance G r v (target+1) :=
          (next_distance E r old h x y v target begins).mpr ⟨away,fun seen => by have bd := lower seen; omega,Or.inr fromHead⟩
        have improved : Improved old (target+1) v := fun seen => by have bd := lower seen; omega
        exact False.elim (outside (scannedShorter v earlier improved))
    · omega

end DynamicLexBFS.OrdinaryBFSNextScanMetric
