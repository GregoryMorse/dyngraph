module
public import BoundaryRowContext

@[expose] public section

/-! Read the old affected cell slots before node surgery. The program
reads one node or a branch and its two cell children; it does not enumerate
the certificate's ghost shape. -/
namespace DynamicLexBFS.BoundarySlots
open History CertificateHeap CertificateContext
variable {α : Type}

def read (state : CollapseView.State α) (handle : Nat) : List Nat × Nat :=
  match state.stores.heap handle with
  | none => ([],1)
  | some node => match node.data with
    | .done _ _ => ([],2)
    | .cell c => ([c],2)
    | .branch _ _ left right =>
      match state.stores.heap left, state.stores.heap right with
      | some ⟨_,_,.cell c⟩, some ⟨_,_,.cell d⟩ => ([c,d],6)
      | _, _ => ([],4)

theorem read_correct_cost (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (pivot : α) (time : Nat)
    (event : MemberLists.CellEvent α) (hm : CollapseView.Model state cells (plug ctx shape))
    (he : interpret cells shape = embed pivot time event) :
    (read state (root shape)).1 = slots shape ∧ (read state (root shape)).2 ≤ 6 ∧
      (read state (root shape)).1.length ≤ 2 := by
  cases event with
  | unsplit C =>
    obtain ⟨i,c,hshape,_⟩ := BoundaryParent.cell_shape cells shape C he
    subst shape
    have hr := rep_at state.stores.heap 0 0 ctx (.cell i c) hm.stored.stored
    simp only [Rep] at hr
    simp [read,root,hr,slots]
  | split H M =>
    obtain ⟨i,l,lc,r,rc,hshape,_,_⟩ := BoundaryParent.split_shape cells shape pivot time H M he
    subst shape
    have hr := rep_at state.stores.heap 0 0 ctx
      (.branch i (.hit pivot) time (.cell l lc) (.cell r rc)) hm.stored.stored
    simp only [Rep,root] at hr
    simp [read,root,hr.1,hr.2.1,hr.2.2,slots]

end DynamicLexBFS.BoundarySlots
