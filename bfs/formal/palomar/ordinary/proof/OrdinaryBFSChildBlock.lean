module
public import OrdinaryBFSState

@[expose] public section

set_option autoImplicit false

/-! BFS:22 and BFS:28. In a complete BFS numbering the children of a
parent occupy one interval. This is the initial block invariant for the
appendix's fast-forward branch and is shared by insertion and deletion. -/
namespace DynamicLexBFS.OrdinaryBFSChildBlock
open OrdinaryBFSState Relabel
variable {α : Type} [DecidableEq α]

theorem parent_between (E : α → α → Bool) (r : α) (s : State α) (h : Valid E r s)
    (p : α) (i j k : Nat) (left : i < j) (right : j < k) (last : k < s.order.length)
    (hp : s.parent (position s.order r i) = some p)
    (hq : s.parent (position s.order r k) = some p) :
    s.parent (position s.order r j) = some p := by
  have first : i < s.order.length := by omega
  have middle : j < s.order.length := by omega
  have zero : position s.order r 0 = r := by
    cases order : s.order with
    | nil => simp [position,order]
    | cons head tail =>
      have head_eq : head = r := by simpa [order] using h.view.bfs.1
      simp [position,order,head_eq]
  have index := ActualDistances.position_index s.order r h.view.bfs.2.1
  have rIndex : s.order.idxOf r = 0 := by
    simpa only [zero] using index 0 (by omega)
  have jNotRoot : position s.order r j ≠ r := by
    intro eq
    have atJ := index j middle
    rw [eq,rIndex] at atJ
    omega
  have iNotRoot : position s.order r i ≠ r := by
    intro eq
    rw [eq,h.view.root_parent] at hp
    cases hp
  have kNotRoot : position s.order r k ≠ r := by
    intro eq
    rw [eq,h.view.root_parent] at hq
    cases hq
  have im := position_mem s.order r i first
  have jm := position_mem s.order r j middle
  have km := position_mem s.order r k last
  obtain ⟨q,qMem,_,qParent,_⟩ := h.view.parents _ jm jNotRoot
  have pMem := (earlier_parent E r s h _ p im iNotRoot hp).1
  have l := parent_order E r s h _ _ p q im jm iNotRoot jNotRoot hp qParent (by
    simpa only [index i first,index j middle] using left)
  have u := parent_order E r s h _ _ q p jm km jNotRoot kNotRoot qParent hq (by
    simpa only [index j middle,index k last] using right)
  have eq := congrArg (position s.order r) (Nat.le_antisymm u l)
  rw [at_index s.order r q qMem,at_index s.order r p pMem] at eq
  exact eq ▸ qParent

theorem child_interval (E : α → α → Bool) (r : α) (s : State α) (h : Valid E r s)
    (p : α) (i j k : Nat) (left : i ≤ j) (right : j ≤ k) (last : k < s.order.length)
    (hp : position s.order r i ∈ s.children p)
    (hq : position s.order r k ∈ s.children p) : position s.order r j ∈ s.children p := by
  by_cases same : i = j
  · exact same ▸ hp
  by_cases same : j = k
  · exact same.symm ▸ hq
  rw [h.childLists p] at hp hq ⊢
  simp only [List.mem_filter,decide_eq_true_eq] at hp hq ⊢
  exact ⟨position_mem s.order r j (by omega),
    parent_between E r s h p i j k (by omega) (by omega) last hp.2 hq.2⟩

end DynamicLexBFS.OrdinaryBFSChildBlock
