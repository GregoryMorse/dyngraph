module
public import OrdinaryBFSPostTail

@[expose] public section

set_option autoImplicit false

/-! BFS:23–24. The produced prefix through the tail is complete for all
lower distances and for vertices at the first affected distance whose
first parent is at or before the tail. -/
namespace DynamicLexBFS.OrdinaryBFSFirstLayerCut
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents OrdinaryBFSPreTail OrdinaryBFSPostTail
variable {α : Type} [DecidableEq α]

theorem through_tail_membership (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v : α) (target : Nat) (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (done : List α) (before : CoveredAt old (old.level x) (old.order.idxOf x) done) :
    v ∈ done ++ (old.children x ++ [y]) ↔
      v = y ∨ (v ∈ old.order ∧ (old.level v ≤ old.level x ∨
        ∃ p, old.parent v = some p ∧ old.level v = target ∧ old.order.idxOf p ≤ old.order.idxOf x)) := by
  obtain ⟨tail,level,_⟩ := active_bounds old x y target begins
  have cut := (cut_step E r old h (old.level x) x done tail rfl before).2
  rw [←List.append_assoc,List.mem_append,cut v,List.mem_singleton]
  simp [level,Nat.lt_succ_iff,or_comm]

theorem post_tail_exact (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v : α) (target write : Nat) (done : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (post : AfterTail E r old x y target write done s) :
    v ∈ done ++ (old.children x ++ [y]) ↔
      ∃ k, k ≤ target ∧ AtDistance (Dynamic.update true E x y) r v k ∧
        (k < target ∨ ∃ p, Earliest (Dynamic.update true E x y) old.order p v ∧ old.order.idxOf p ≤ old.order.idxOf x) := by
  obtain ⟨_,size,_⟩ := active_bounds old x y target begins
  have range := through_tail_membership E r old h x y v target begins done post.before
  constructor
  · intro member
    have shortest := (post.shortest v member).2
    by_cases same : v = y
    · subst v
      exact ⟨target,Nat.le_refl _,by simpa [movedLevel] using shortest,
        Or.inr ⟨x,first_parent_head E r old h x y target begins,Nat.le_refl _⟩⟩
    · obtain ⟨known,low | ⟨p,chosen,depth,earlier⟩⟩ := (range.mp member).resolve_left same
      · exact ⟨old.level v,by omega,by simpa [movedLevel,same] using shortest,Or.inl (by omega)⟩
      · have nonroot : v ≠ r := by intro eq; rw [eq,h.view.root_level] at depth; omega
        exact ⟨target,Nat.le_refl _,by simpa [movedLevel,same,depth] using shortest,
          Or.inr ⟨p,earlier_parent_preserved E r old h x y v p same known nonroot chosen,earlier⟩⟩
  · rintro ⟨k,limited,shortest,early⟩
    apply range.mpr
    rcases (first_distances E r old h x y target begins v k limited).mp shortest with ⟨head,_⟩ | ⟨other,seen,depth⟩
    · exact Or.inl head
    · refine Or.inr ⟨seen,?_⟩
      by_cases low : k < target
      · exact Or.inl (by omega)
      · have eq : old.level v = target := by omega
        have root : v ≠ r := by intro same; rw [same,h.view.root_level] at eq; omega
        obtain ⟨p,_,_,chosen,_⟩ := h.view.parents v seen root
        have oldFirst := earlier_parent_preserved E r old h x y v p other seen root chosen
        obtain ⟨q,first,early⟩ := early.resolve_left low
        exact Or.inr ⟨p,chosen,eq,Nat.le_trans (oldFirst.2.2 q first.1 first.2.1) early⟩

end DynamicLexBFS.OrdinaryBFSFirstLayerCut
