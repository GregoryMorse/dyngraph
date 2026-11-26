module
public import OrdinaryBFSFirstLayerMetric

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. One layer beyond the insertion head, an updated shortest
walk either already existed or reaches the head at its new distance and
uses one more arc. Vertices reached earlier are excluded in either case. -/
namespace DynamicLexBFS.OrdinaryBFSNextFrontier
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric Completion
variable {α : Type} [DecidableEq α]

theorem next_walk (E : α → α → Bool) (r x y : α) (d : Nat)
    (tailLower : ∀ m, Metric.Walk E r x m → d ≤ m)
    (v : α) (n : Nat) (length : n = d+2) (away : v ≠ y)
    (walk : Metric.Walk (Dynamic.update true E x y) r v n) :
    Metric.Walk E r v n ∨ Dynamic.update true E x y y v = true := by
  cases walk with
  | root => omega
  | @step p z m previous arc =>
    rcases short_walk E r x y d tailLower p m previous (by omega) with old | ⟨head,_⟩
    · have earlier : E p v = true := by
        by_cases tail : p = x
        · subst p
          simpa [Dynamic.update,Dynamic.changed,away] using arc
        · simpa [Dynamic.update,tail] using arc
      exact Or.inl (.step old earlier)
    · exact Or.inr (head ▸ arc)

theorem next_distance (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target) :
    AtDistance (Dynamic.update true E x y) r v (target+1) ↔
      v ≠ y ∧ (∀ _ : v ∈ old.order, target < old.level v) ∧
      ((v ∈ old.order ∧ old.level v = target+1) ∨ Dynamic.update true E x y y v = true) := by
  obtain ⟨xMem,depth,_⟩ := active_bounds old x y target begins
  let G := Dynamic.update true E x y
  have headDist := (first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr (Or.inl ⟨rfl,rfl⟩)
  have lift (w : α) (m : Nat) (walk : Metric.Walk E r w m) : Metric.Walk G r w m :=
    ArxivBFSMonotonic.walk_mono E G (ArxivBFSMonotonic.insert_includes E x y) r w m walk
  have seen (w : α) (m : Nat) (walk : Metric.Walk E r w m) : w ∈ old.order :=
    (h.view.bfs.2.2.1 w).mp (Metric.walk_reachable E r walk)
  constructor
  · rintro ⟨walk,lower⟩
    have away : v ≠ y := by
      intro eq
      subst v
      have impossible := lower target headDist.1
      omega
    have after (mem : v ∈ old.order) : target+1 ≤ old.level v :=
      lower _ (lift v _ (h.view.shortest v mem).1)
    refine ⟨away,fun mem => after mem,?_⟩
    rcases next_walk E r x y (old.level x) (h.view.shortest x xMem).2 v (target+1) (by omega) away walk with oldWalk | via
    · have mem := seen v _ oldWalk
      have before := (h.view.shortest v mem).2 _ oldWalk
      have bound := after mem
      exact Or.inl ⟨mem,by omega⟩
    · exact Or.inr via
  · rintro ⟨away,after,via⟩
    have walk : Metric.Walk G r v (target+1) := by
      rcases via with ⟨mem,level⟩ | edge
      · rw [←level]
        exact lift v _ (h.view.shortest v mem).1
      · exact .step headDist.1 edge
    refine ⟨walk,?_⟩
    intro m previous
    by_cases early : m ≤ target
    · rcases short_walk E r x y (old.level x) (h.view.shortest x xMem).2 v m previous (by omega) with oldWalk | atHead
      · have bound := after (seen v m oldWalk)
        have earlier := (h.view.shortest v (seen v m oldWalk)).2 _ oldWalk
        omega
      · exact False.elim (away atHead.1)
    · omega

end DynamicLexBFS.OrdinaryBFSNextFrontier
