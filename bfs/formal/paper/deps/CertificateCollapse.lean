module
public import StoredCutForest

@[expose] public section

/-! Replace a cut subtree by a cell at the SAME root handle. The header is
saved before clearing, so parent and birth fields survive actual deletion.
The fresh partition slot is supplied by the caller's maintained counter. -/
namespace DynamicLexBFS.CertificateCollapse
open CertificateHeap CertificateReclaim
variable {α : Type} [DecidableEq α]

def collapse (fuel target fresh : Nat) (state : Stores α) : Stores α × Nat :=
  match state.heap target with
  | none => (state,1)
  | some node =>
    let cleared := clear fuel target state
    (⟨write cleared.1.heap target (some ⟨node.parent,node.born,.cell fresh⟩),
      CertificateCellMap.put cleared.1.cell fresh (some target),cleared.1.done⟩,cleared.2+4)

theorem collapse_correct_cost (state : Stores α) (shape : Shape α) (parent born fuel fresh : Nat)
    (hr : CertificateHeap.Rep state.heap parent born shape) (hn : (handles shape).Nodup)
    (hf : depth shape ≤ fuel) :
    let out := collapse fuel (root shape) fresh state
    (∀ i, out.1.heap i = if i = root shape then some ⟨parent,born,.cell fresh⟩
      else if i ∈ handles shape then none else state.heap i) ∧
    (∀ c, out.1.cell c = if c = fresh then some (root shape)
      else if c ∈ slots shape then none else state.cell c) ∧
    (∀ v, out.1.done v = if v ∈ doneVertices shape then none else state.done v) ∧
    out.2 ≤ 4 * (handles shape).length + 4 := by
  obtain ⟨data,hread⟩ := root_read state.heap parent born shape hr
  have hclear := clear_correct_cost state shape parent born fuel hr hn hf
  simp only [collapse,hread]
  refine ⟨?_,?_,hclear.1.2.2,by omega⟩
  · intro i
    simp only [write]
    rw [hclear.1.1]
  · intro c
    simp only [CertificateCellMap.put]
    rw [hclear.1.2.1]

/-- Local replacement and outside frame are conclusions of the concrete
clear-and-restore procedure, not assumptions about its new store. -/
theorem collapse_rep_frame (state : Stores α) (shape : Shape α) (parent born fuel fresh : Nat)
    (hr : CertificateHeap.Rep state.heap parent born shape) (hn : (handles shape).Nodup)
    (hf : depth shape ≤ fuel) :
    CertificateHeap.Rep (collapse fuel (root shape) fresh state).1.heap parent born (.cell (root shape) fresh) ∧
    (∀ i, i ∉ handles shape → (collapse fuel (root shape) fresh state).1.heap i = state.heap i) := by
  have h := collapse_correct_cost state shape parent born fuel fresh hr hn hf
  refine ⟨?_,?_⟩
  · change (collapse fuel (root shape) fresh state).1.heap (root shape) = _
    rw [h.1,ite_eq_left rfl]
  · intro i hi
    have hnroot : i ≠ root shape := fun he => hi (he ▸ root_member shape)
    rw [h.1,ite_eq_right hnroot,ite_eq_right hi]

end DynamicLexBFS.CertificateCollapse
