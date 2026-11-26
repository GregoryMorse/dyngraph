module
public import CircularOwnership

@[expose] public section

/-! Creating an empty owner record writes its head, empty value index and
cached count. Record-creation requests and those writes receive five
selected units; physical allocation costs remain part of the RAM model. -/
namespace DynamicLexBFS.CircularIndexInit
open CircularIndex
variable {α : Type} [DecidableEq α]

def initOwner (state : State α α) (p : α) : State α α × Nat :=
  ({state with
    nodes := ⟨state.nodes.heap,put state.nodes.heads p none⟩
    index := put state.index p (fun _ => none)
    counts := put state.counts p 0},5)

omit [DecidableEq α] in
theorem empty_row (state : State α α) (rows : α → List Nat) (hm : Model state rows) (p : α)
    (hi : ∀ v, state.index p v = none) : rows p = [] := by
  cases hr : rows p with
  | nil => rfl
  | cons h tail =>
    have hh : h ∈ rows p := by rw [hr]; simp
    obtain ⟨v,hv⟩ := hm.live_data p h hh
    have hx := (hm.coherent p v h).mpr ⟨hh,hv⟩
    rw [hi v] at hx
    cases hx

theorem init_identity (state : State α α) (rows : α → List Nat) (hm : Model state rows) (p : α)
    (hr : rows p = []) : (initOwner state p).1 = state := by
  have hh : state.nodes.heads p = none := by
    have hx := CircularStore.model_head _ _ (hm.family.lists p)
    simpa only [CircularFamily.view,hr,List.head?_nil] using hx
  have hi : state.index p = fun _ => none := by
    funext v
    apply (CircularIndex.lookup_none state rows hm p v).mpr
    simp only [hr,List.not_mem_nil,false_implies,implies_true]
  have hc : state.counts p = 0 := by simpa only [hr,List.length_nil] using hm.sizes p
  have hheads : put state.nodes.heads p none = state.nodes.heads := by
    funext q
    by_cases hq : q = p <;> simp [put,hq,hh]
  have hindex : put state.index p (fun _ => none) = state.index := by
    funext q
    by_cases hq : q = p <;> simp [put,hq,hi]
  have hcounts : put state.counts p 0 = state.counts := by
    funext q
    by_cases hq : q = p <;> simp [put,hq,hc]
  simp only [initOwner,hheads,hindex,hcounts]

theorem init_refines (state : State α α) (heap : OwnedChildLists.Heap α) (parents : α → Option α)
    (hr : CircularRelation.Related state heap) (ho : CircularOwnership.Owns state.index parents)
    (p : α) (hp : ∀ v, parents v ≠ some p) :
    CircularRelation.Related (initOwner state p).1 (OwnedChildFamily.initNode heap p).1 ∧
      CircularOwnership.Owns (initOwner state p).1.index parents ∧
      (initOwner state p).2 ≤ 4*(OwnedChildFamily.initNode heap p).2 := by
  obtain ⟨rows,hm,hrep⟩ := hr
  have hi : ∀ v, state.index p v = none := fun v => CircularOwnership.none_at state.index parents ho p v (hp v)
  have hrow := empty_row state rows hm p hi
  have hout := init_identity state rows hm p hrow
  have hvalues : CircularIndexValues.values state rows p = [] := by simp [CircularIndexValues.values,hrow]
  have hnew : OwnedChildLists.Model (OwnedChildFamily.initNode heap p).1 (CircularIndexValues.values state rows) := by
    intro q
    by_cases hq : q = p
    · subst q
      simpa only [OwnedChildFamily.initNode,hvalues,List.map_nil] using
        (IndexedLinks.initialize_correct_cost heap (OwnedChildLists.sentinel p)).1
    · have hf : OwnedChildLists.sentinel p ∉ OwnedChildLists.sentinel q ::
          (CircularIndexValues.values state rows q).map (OwnedChildLists.member q) := by
        intro hmem
        have hx := OwnedChildLists.address_owner q (CircularIndexValues.values state rows q)
          (OwnedChildLists.sentinel p) hmem
        exact hq hx.symm
      exact IndexedLinks.initialize_frame heap (OwnedChildLists.sentinel p) (OwnedChildLists.sentinel q)
        ((CircularIndexValues.values state rows q).map (OwnedChildLists.member q)) (hrep q) hf
  refine ⟨?_,?_,?_⟩
  · rw [hout]
    exact ⟨rows,hm,hnew⟩
  · rw [hout]
    exact ho
  · change 5 ≤ 4*(IndexedLinks.run (IndexedLinks.initList (OwnedChildLists.sentinel p)) heap).2.2
    rw [(IndexedLinks.initialize_correct_cost heap (OwnedChildLists.sentinel p)).2]
    decide

end DynamicLexBFS.CircularIndexInit
