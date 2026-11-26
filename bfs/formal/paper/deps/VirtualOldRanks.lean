module
public import VirtualCleanupRun

@[expose] public section

/-! The rank inequalities needed for leaf-safe cleanup come from the
actual rooted order. The rank function below is a specification of the
old order, not a copied index read by the executable cleanup. -/
namespace DynamicLexBFS.VirtualOldRanks
variable {α : Type} [DecidableEq α]

theorem first_before (E : α → α → Bool) (r : α) (V order : List α)
    (ho : Completion.RootedOrder E r V order) (v p : α) (hv : v ∈ order)
    (hp : ParentState.first E r order v = some p) :
    p ∈ order ∧ order.idxOf p < order.idxOf v := by
  have hvr : v ≠ r := by
    intro he
    subst v
    simp [ParentState.first] at hp
  obtain ⟨pre,post,horder⟩ := List.mem_iff_append.mp hv
  have ho' : Completion.RootedOrder E r V (pre ++ v :: post) := by
    rw [← horder]
    exact ho
  obtain ⟨q,hpre,hfirst⟩ := AuxStep.parent_in_prefix E r v V pre post ho' hvr
  have hfirst' : ParentState.first E r (pre ++ v :: post) v = some p := by
    rw [← horder]
    exact hp
  have hqp : q = p := Option.some.inj (hfirst.symm.trans hfirst')
  subst q
  have hnot : v ∉ pre := by
    intro hmem
    exact (List.nodup_append.mp ho'.2.1).2.2 v hmem v (by simp) rfl
  constructor
  · rw [horder]
    exact List.mem_append_left _ hpre
  · rw [horder]
    simp only [List.idxOf_append,ite_eq_left hpre,ite_eq_right hnot,List.idxOf_cons_self,Nat.zero_add]
    exact List.idxOf_lt_length_of_mem hpre

theorem ordered (order : List α) (hn : order.Nodup) :
    order.Pairwise (fun a b => order.idxOf a < order.idxOf b) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa only [hn.idxOf_getElem i hi,hn.idxOf_getElem j hj] using hij

theorem reverse_suffix (pre suffix : List α) (hn : (pre ++ suffix).Nodup) :
    suffix.reverse.Pairwise (fun a b => (pre ++ suffix).idxOf b < (pre ++ suffix).idxOf a) := by
  apply List.pairwise_reverse.mpr
  exact (List.pairwise_append.mp (ordered (pre ++ suffix) hn)).2.1

end DynamicLexBFS.VirtualOldRanks
