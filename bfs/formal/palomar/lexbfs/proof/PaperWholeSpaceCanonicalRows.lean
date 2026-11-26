module
public import PaperWholeSpaceGraphInventory

@[expose] public section

/-! LEX:complexity:certificate_space. A row lookup representation may
have entries outside its observable keys. Project to the graph ADT's
owned keys and prove that every graph lookup still has the same meaning.
The projection is for the mathematical representation, with no extra
assumption about the caller's unused entries. -/
namespace DynamicLexBFS.PaperWholeSpaceGraphInventory
open PaperHashBuckets PaperHashChain PaperWordKeys PaperGraphSupport

noncomputable def canonical (bits : Nat) (V : List Nat) (records : List Entry) : List Entry :=
  records.filter (fun entry => @decide (RowKey bits V entry.1) (Classical.propDecidable _))

theorem canonical_domain (bits : Nat) (V : List Nat) (records : List Entry) :
    OnlyRows bits V (canonical bits V records) := by
  intro key member
  obtain ⟨entry,present,rfl⟩ := List.mem_map.mp member
  exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp present).2

theorem canonical_words (width bits : Nat) (V : List Nat) (records : List Entry)
    (wf : PaperHashHistory.WellFormed width records) : PaperHashHistory.WellFormed width (canonical bits V records) := by
  exact ⟨PaperRowLookup.filter_unique records _ wf.1, fun entry present => wf.2 entry (List.mem_filter.mp present).1⟩

private theorem canonical_none (bits : Nat) (V : List Nat) (records : List Entry) (key : Nat)
    (missing : lookup records key = none) : lookup (canonical bits V records) key = none := by
  apply (PaperRowLookup.none_iff _ _).mpr
  intro present
  obtain ⟨entry,retained,eq⟩ := List.mem_map.mp present
  exact (PaperRowLookup.none_iff records key).mp missing (List.mem_map.mpr ⟨entry,(List.mem_filter.mp retained).1,eq⟩)

theorem canonical_lookup (bits : Nat) (V : List Nat) (records : List Entry) (key : Nat)
    (unique : (records.map Prod.fst).Nodup) (allowed : RowKey bits V key) :
    lookup (canonical bits V records) key = lookup records key := by
  cases reply : lookup records key with
  | none => exact canonical_none bits V records key reply
  | some value =>
    have present := PaperRowLookup.some_mem records key value reply
    apply PaperRowLookup.of_mem _ _ _ (PaperRowLookup.filter_unique records _ unique)
    exact List.mem_filter.mpr ⟨present,@decide_eq_true _ (Classical.propDecidable _) allowed⟩

private theorem empty_row (E : Nat → Nat → Bool) (V : List Nat) (state : CircularIndex.State Nat Nat)
    (support : Support E V) (rows : Nat → List Nat) (model : CircularIndex.Model state rows)
    (edges : ∀ p v, v ∈ CircularIndexValues.values state rows p ↔ E p v = true)
    (p : Nat) (missing : p ∉ V) : rows p = [] := by
  cases row : rows p with
  | nil => rfl
  | cons handle rest =>
    have member : handle ∈ rows p := by rw [row]; exact List.mem_cons_self
    obtain ⟨v,payload⟩ := model.live_data p handle member
    have present : v ∈ CircularIndexValues.values state rows p := by
      exact List.mem_filterMap.mpr ⟨handle,member,payload⟩
    exact False.elim (missing (support p v ((edges p v).mp present)).1)

theorem canonical_rep (bits : Nat) (V : List Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (E : Nat → Nat → Bool) (support : Support E V)
    (word : PaperRowWordModel.Rep bits records state) (rows : PaperGraphIndex.Rows state E)
    (unique : (records.map Prod.fst).Nodup) : PaperRowWordModel.Rep bits (canonical bits V records) state := by
  obtain ⟨owned,model,edges⟩ := rows
  refine ⟨?_,?_,?_⟩
  · intro p v hp hv
    rw [canonical_lookup bits V records _ unique (Or.inl ⟨p,v,hp,hv,rfl⟩)]
    exact word.index p v hp hv
  · intro p hp
    by_cases member : p ∈ V
    · rw [canonical_lookup bits V records _ unique (Or.inr ⟨p,member,hp,Or.inl rfl⟩)]
      exact word.head p hp
    · have noRow := empty_row E V state support owned model edges p member
      have head : state.nodes.heads p = none := by
        have h := model.family.lists p
        rw [noRow] at h
        exact h
      rw [head]
      exact canonical_none bits V records _ ((word.head p hp).trans head)
  · intro p hp
    by_cases member : p ∈ V
    · rw [canonical_lookup bits V records _ unique (Or.inr ⟨p,member,hp,Or.inr rfl⟩)]
      exact word.count p hp
    · have noRow := empty_row E V state support owned model edges p member
      have count : state.counts p = 0 := by rw [model.sizes p,noRow]; rfl
      have original := (word.count p hp).trans count
      rw [count]
      cases reply : lookup (canonical bits V records) (pack bits 2 p 0) with
      | none => rfl
      | some q =>
        have kept := PaperRowLookup.some_mem (canonical bits V records) _ q reply
        have originalReply := PaperRowLookup.of_mem records _ q unique (List.mem_filter.mp kept).1
        rw [originalReply] at original
        exact original

end DynamicLexBFS.PaperWholeSpaceGraphInventory
