module
public import OrdinaryBFSState

@[expose] public section

set_option autoImplicit false

/-! BFS:21 and BFS:revised:level_access. The first sweep reads the
endpoints of the tail's parent layer. All reads are defined on the
maintained state, including an insertion whose head is undiscovered. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionWindow
open OrdinaryBFSState ArxivBFSBridge Relabel
variable {α : Type} [DecidableEq α]

structure Window where
  first : Nat
  last : Nat
  write : Nat
  deriving DecidableEq

def window (s : State α) (r x : α) (target : Nat) : Option Window := do
  let last ← s.ends (target - 1)
  let first ← if x = r then some 1 else (s.ends (target - 2)).map (· + 1)
  return ⟨first,last,last+1⟩

theorem end_exists (E : α → α → Bool) (r : α) (s : State α)
    (h : Valid E r s) (v : α) (hv : v ∈ s.order) :
    ∃ i, s.ends (s.level v) = some i := by
  rw [h.ends]
  have member : s.level v ∈ s.order.map s.level := List.mem_map_of_mem hv
  simp [LevelEnds.endpoint,member]

theorem parent_window (E : α → α → Bool) (r : α) (s : State α) (h : Valid E r s)
    (x : α) (hx : x ∈ s.order) :
    ∃ w, window s r x (s.level x+1) = some w ∧
      0 < w.first ∧ w.first ≤ w.last ∧ w.last ≤ s.order.length ∧ w.write = w.last+1 ∧
      (∀ j, j < s.order.length →
        (w.first ≤ j+1 ∧ j+1 ≤ w.last ↔ s.level (position s.order r j) = s.level x)) := by
  obtain ⟨last,readLast⟩ := end_exists E r s h x hx
  obtain ⟨positive,length,_,endSpec⟩ := level_end E r s h (s.level x) last readLast
  have xLen := List.idxOf_lt_length_of_mem hx
  have xPos := at_index s.order r x hx
  have inEnd : s.order.idxOf x < last := (endSpec _ xLen).1 (by rw [xPos]; exact Nat.le_refl _)
  by_cases root : x = r
  · have depth : s.level x = 0 := root.symm ▸ h.view.root_level
    have lower : 1 ≤ last := by omega
    refine ⟨⟨1,last,last+1⟩,?_,by simp,lower,length,rfl,?_⟩
    · subst x
      simp [window,readLast]
    · intro j hj
      have endpoint := endSpec j hj
      rw [depth] at endpoint ⊢
      simp only
      omega
  · obtain ⟨p,hp,_,_,parentDepth⟩ := h.view.parents x hx root
    obtain ⟨prior,readPrior⟩ := end_exists E r s h p hp
    obtain ⟨_,_,_,before⟩ := level_end E r s h (s.level p) prior readPrior
    have notBefore : ¬ s.order.idxOf x < prior := by
      intro earlier
      have bound := (before _ xLen).2 earlier
      rw [xPos] at bound
      omega
    refine ⟨⟨prior+1,last,last+1⟩,?_,by simp,by simp; omega,length,rfl,?_⟩
    · have earlier : s.level x + 1 - 2 = s.level p := by omega
      simp [window,root,earlier,readLast,readPrior]
    · intro j hj
      have lower := before j hj
      have upper := endSpec j hj
      simp only
      omega

theorem active_window (E : α → α → Bool) (r : α) (s : State α) (h : Valid E r s)
    (x y : α) (target : Nat) (begins : ArxivBFSInsertionGuard.start (guardState s) x y = .sweep target) :
    ∃ w, window s r x target = some w ∧
      target = s.level x+1 ∧
      0 < w.first ∧ w.first ≤ s.order.idxOf x+1 ∧ s.order.idxOf x+1 ≤ w.last ∧
      w.last ≤ s.order.length ∧ w.write = w.last+1 ∧
      (∀ j, j < s.order.length →
        (w.first ≤ j+1 ∧ j+1 ≤ w.last ↔ s.level (position s.order r j) = s.level x)) := by
  obtain ⟨d, read, targetEq,_⟩ := ArxivBFSInsertionGuard.started_level (guardState s) x y target begins
  have hx : x ∈ s.order := by
    by_cases mem : x ∈ s.order
    · exact mem
    · simp [guardState,mem] at read
  have depth : s.level x = d := by simpa [guardState,hx] using read
  rw [←depth] at targetEq
  obtain ⟨w,found,positive,_,within,write,span⟩ := parent_window E r s h x hx
  have inSpan := (span _ (List.idxOf_lt_length_of_mem hx)).2 (by rw [at_index s.order r x hx])
  exact ⟨w,targetEq.symm ▸ found,targetEq,positive,inSpan.1,inSpan.2,within,write,span⟩

theorem guard_defined (E : α → α → Bool) (r : α) (s : State α) (h : Valid E r s) (x y : α) :
    ArxivBFSInsertionGuard.start (guardState s) x y ≠ .missing := by
  apply ArxivBFSInsertionGuard.no_missing E r x y s.order s.parent s.level h.view (guardState s)
  · intro v
    rfl
  · rfl
  · intro v hv
    exact ⟨s.order.idxOf v, by simp [guardState,h.index v,hv]⟩

end DynamicLexBFS.OrdinaryBFSInsertionWindow
