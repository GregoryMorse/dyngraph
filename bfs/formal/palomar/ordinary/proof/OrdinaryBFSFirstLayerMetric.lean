module
public import OrdinaryBFSInitialTailRun

@[expose] public section

set_option autoImplicit false

/-! BFS:21–24. At the first affected distance the inserted arc can only
introduce or shorten its head. Every shorter walk and every other walk
at that distance already exists in the old graph. -/
namespace DynamicLexBFS.OrdinaryBFSFirstLayerMetric
open OrdinaryBFSState Completion
variable {α : Type} [DecidableEq α]

def AtDistance (E : α → α → Bool) (r v : α) (d : Nat) : Prop :=
  Metric.Walk E r v d ∧ ∀ m, Metric.Walk E r v m → d ≤ m

theorem active_bounds (old : State α) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target) :
    x ∈ old.order ∧ target = old.level x+1 ∧ ∀ _ : y ∈ old.order, target ≤ old.level y := by
  obtain ⟨lx,tail,eq,head⟩ := ArxivBFSInsertionGuard.started_level (guardState old) x y target begins
  have seen : x ∈ old.order := by by_cases mem : x ∈ old.order <;> simp [guardState,mem] at tail ⊢
  have depth : old.level x = lx := by simpa [guardState,seen] using tail
  refine ⟨seen,by omega,?_⟩
  intro mem
  rcases head with missing | ⟨d,known,bound⟩
  · simp [guardState,mem] at missing
  · have levelY : old.level y = d := by simpa [guardState,mem] using known
    omega

theorem short_walk (E : α → α → Bool) (r x y : α) (d : Nat)
    (tailLower : ∀ m, Metric.Walk E r x m → d ≤ m)
    (v : α) (n : Nat) (walk : Metric.Walk (Dynamic.update true E x y) r v n) :
    n ≤ d+1 → Metric.Walk E r v n ∨ (v = y ∧ n = d+1) := by
  induction walk with
  | root => intro _; exact Or.inl .root
  | @step u z m _ step ih =>
    intro limited
    have prior : Metric.Walk E r u m := by
      rcases ih (by omega) with old | ⟨_,length⟩
      · exact old
      · omega
    by_cases tail : u = x
    · subst u
      by_cases head : z = y
      · have lower := tailLower m prior
        exact Or.inr ⟨head,by omega⟩
      · exact Or.inl (.step prior (by simpa [Dynamic.update,Dynamic.changed,head] using step))
    · exact Or.inl (.step prior (by simpa [Dynamic.update,tail] using step))

theorem first_distances (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (v : α) (n : Nat) (bounded : n ≤ target) :
    AtDistance (Dynamic.update true E x y) r v n ↔
      (v = y ∧ n = target) ∨ (v ≠ y ∧ v ∈ old.order ∧ old.level v = n) := by
  obtain ⟨xMem,size,yLower⟩ := active_bounds old x y target begins
  let G := Dynamic.update true E x y
  have back (w : α) (k : Nat) (walk : Metric.Walk G r w k) (atMost : k ≤ target) :
      Metric.Walk E r w k ∨ (w = y ∧ k = target) := by
    rw [size] at atMost ⊢
    exact short_walk E r x y (old.level x) (h.view.shortest x xMem).2 w k walk atMost
  have lift (w : α) (m : Nat) (walk : Metric.Walk E r w m) : Metric.Walk G r w m :=
    ArxivBFSMonotonic.walk_mono E G (ArxivBFSMonotonic.insert_includes E x y) r w m walk
  have member (w : α) (m : Nat) (walk : Metric.Walk E r w m) : w ∈ old.order :=
    (h.view.bfs.2.2.1 w).mp (Metric.walk_reachable E r walk)
  have headWalk : Metric.Walk G r y target := by
    rw [size]
    exact .step (lift x _ (h.view.shortest x xMem).1) (by simp [G,Dynamic.update,Dynamic.changed])
  constructor
  · rintro ⟨walk,lower⟩
    by_cases head : v = y
    · subst v
      refine Or.inl ⟨rfl,?_⟩
      rcases back y n walk bounded with oldWalk | ⟨_,exactLength⟩
      · have seen := member y n oldWalk
        have oldLower := (h.view.shortest y seen).2 n oldWalk
        have targetLower := yLower seen
        omega
      · exact exactLength
    · have oldWalk := (back v n walk bounded).resolve_right (fun eq => head eq.1)
      have seen := member v n oldWalk
      have oldLower := (h.view.shortest v seen).2 n oldWalk
      have newLower := lower _ (lift v _ (h.view.shortest v seen).1)
      exact Or.inr ⟨head,seen,by omega⟩
  · rintro (⟨same,length⟩ | ⟨different,seen,level⟩)
    · subst v
      subst n
      refine ⟨headWalk,?_⟩
      intro m walk
      by_cases limited : m < target
      · have oldWalk := (back y m walk (by omega)).resolve_right (by omega)
        have oldMem := member y m oldWalk
        have lower := (h.view.shortest y oldMem).2 m oldWalk
        have active := yLower oldMem
        omega
      · omega
    · refine ⟨by rw [←level]; exact lift v _ (h.view.shortest v seen).1,?_⟩
      intro m walk
      by_cases limited : m < n
      · have oldWalk := (back v m walk (by omega)).resolve_right (fun eq => different eq.1)
        have lower := (h.view.shortest v seen).2 m oldWalk
        omega
      · omega

end DynamicLexBFS.OrdinaryBFSFirstLayerMetric
