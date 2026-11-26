module
public import AuxUpdate

@[expose] public section

/-! Child lists use stable vertex-labelled sentinels and one member address
per child. The filtered order is a specification, never a runtime scan. -/
namespace DynamicLexBFS.ChildrenLists
variable {α : Type} [DecidableEq α]

abbrev Address (α : Type) := Sum α α
abbrev Store (α : Type) := IndexedLinks.Heap (Address α)
def sentinel (p : α) : Address α := .inl p
def member (v : α) : Address α := .inr v

def cells (parents : α → Option α) (active : List α) (p : α) : List α :=
  active.filter (fun v => parents v == some p)

def Model (heap : Store α) (parents : α → Option α) (active : List α) : Prop :=
  active.Nodup ∧ ∀ p, IndexedLinks.Rep heap (sentinel p) ((cells parents active p).map member)

def empty : Store α := ⟨id,id⟩

theorem cells_member (parents : α → Option α) (active : List α) (p v : α) :
    v ∈ cells parents active p ↔ v ∈ active ∧ parents v = some p := by
  simp [cells]

theorem cells_append (parents : α → Option α) (pre : List α) (v p : α) :
    cells parents (pre ++ [v]) p = cells parents pre p ++ if parents v = some p then [v] else [] := by
  by_cases he : parents v = some p <;> simp [cells,he]

theorem empty_model (parents : α → Option α) : Model empty parents [] := by
  constructor
  · simp
  · intro p
    simp [empty,cells,IndexedLinks.Rep,IndexedLinks.Path]

theorem address_disjoint (parents : α → Option α) (active : List α) (p q : α) (hpq : p ≠ q) :
    ∀ a ∈ sentinel p :: (cells parents active p).map member,
      a ∉ sentinel q :: (cells parents active q).map member := by
  intro a ha hb
  cases a with
  | inl k =>
    have hk : k = p := by simpa [sentinel,member] using ha
    have hl : k = q := by simpa [sentinel,member] using hb
    exact hpq (hk.symm.trans hl)
  | inr v =>
    have hvp : v ∈ cells parents active p := by simpa [sentinel,member] using ha
    have hvq : v ∈ cells parents active q := by simpa [sentinel,member] using hb
    have he := (cells_member parents active p v).mp hvp
    have hf := (cells_member parents active q v).mp hvq
    exact hpq (Option.some.inj (he.2.symm.trans hf.2))

theorem fresh_member (parents : α → Option α) (active : List α) (v : α) (hv : v ∉ active) :
    ∀ p, member v ∉ sentinel p :: (cells parents active p).map member := by
  intro p
  have hh : v ∉ cells parents active p := fun hm => hv ((cells_member parents active p v).mp hm).1
  simpa [sentinel,member] using hh

theorem transport (heap : Store α) (parents parents' : α → Option α) (active : List α)
    (hm : Model heap parents active) (he : ∀ v ∈ active, parents v = parents' v) :
    Model heap parents' active := by
  refine ⟨hm.1,?_⟩
  intro p
  have hc : cells parents active p = cells parents' active p := by
    apply List.filter_congr
    intro v hv
    rw [he v hv]
  rw [← hc]
  exact hm.2 p

end DynamicLexBFS.ChildrenLists
