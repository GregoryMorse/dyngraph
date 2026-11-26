module
public import PaperRegistrationPartition

@[expose] public section

/-! S02.correct / LEX:extra:registration. Connect a cached end-cell
handle to the local payload edit, without traversing a ghost shape at runtime. -/
namespace DynamicLexBFS.PaperRegistrationTail
open History CertificateHeap PaperRegistrationHistory
variable {α : Type} [DecidableEq α]

inductive CellEnd : Shape α → Nat → Nat → Prop where
  | cell (id slot : Nat) : CellEnd (.cell id slot) id slot
  | right (id : Nat) (kind : Kind α) (time : Nat) (left right : Shape α)
      {target slot : Nat} (tail : CellEnd right target slot) :
      CellEnd (.branch id kind time left right) target slot

omit [DecidableEq α] in
theorem slot_member {shape : Shape α} {target slot : Nat} (he : CellEnd shape target slot) :
    slot ∈ slots shape := by
  induction he with
  | cell _ _ => exact List.mem_singleton_self _
  | right _ _ _ _ _ _ ih => exact List.mem_append_right _ ih

omit [DecidableEq α] in
theorem read_cell (heap : Heap α) (shape : Shape α) (parent born target slot : Nat)
    (hr : Rep heap parent born shape) (he : CellEnd shape target slot) :
    ∃ p b, heap target = some ⟨p,b,.cell slot⟩ := by
  induction he generalizing parent born with
  | cell _ _ => exact ⟨parent,born,hr⟩
  | right _ _ _ _ _ _ ih => exact ih _ _ hr.2.2

omit [DecidableEq α] in
theorem end_cell (cells : Nat → List α) (shape : Shape α) (target slot : Nat)
    (he : CellEnd shape target slot) : endCell (interpret cells shape) = some (cells slot) := by
  induction he with
  | cell _ _ => rfl
  | right _ _ _ _ _ _ ih => exact ih

omit [DecidableEq α] in
theorem append_interpret (cells : Nat → List α) (shape : Shape α) (target slot : Nat) (v : α)
    (he : CellEnd shape target slot) (hn : (slots shape).Nodup) :
    interpret (IndexedOwners.appendMembers cells slot v) shape = appendRight v (interpret cells shape) := by
  induction he with
  | cell _ _ => simp only [interpret,IndexedOwners.appendMembers,ite_true,appendRight]
  | @right id kind time left right target slot tail ih =>
    have hleft : slot ∉ slots left := by
      intro hs
      exact (List.nodup_append.mp hn).2.2 slot hs slot (slot_member tail) rfl
    have hf : interpret (IndexedOwners.appendMembers cells slot v) left = interpret cells left := by
      apply interpret_frame cells _ left
      intro c hc
      have hne : c ≠ slot := by intro hz; exact hleft (hz ▸ hc)
      simp only [IndexedOwners.appendMembers,ite_eq_right hne]
    simp only [interpret,appendRight,hf,ih (List.nodup_append.mp hn).2.1]

omit [DecidableEq α] in
theorem fringe_append_empty (h : Tree α) (v : α) (he : endCell h = some []) :
    fringe (appendRight v h) = fringe h ++ [[v]] := by
  induction h with
  | cell C =>
    have hc : C = [] := Option.some.inj he
    simp [hc,appendRight,fringe]
  | done _ _ => cases he
  | branch _ _ _ _ _ _ ihr =>
    simp only [appendRight,fringe,ihr he,List.append_assoc]

omit [DecidableEq α] in
theorem empty_fringe (state : IndexedRefinement.State α) (cells : Nat → List α) (order : List Nat)
    (shape : Shape α) (target slot : Nat) (v : α)
    (hm : IndexedRefinement.Valid state cells order) (he : CellEnd shape target slot)
    (hn : (slots shape).Nodup) (hc : cells slot = [])
    (hQ : order.map cells = fringe (interpret cells shape)) :
    (order ++ [slot]).map (IndexedOwners.appendMembers cells slot v) =
      fringe (interpret (IndexedOwners.appendMembers cells slot v) shape) := by
  have hnot : slot ∉ order := by intro hs; exact ((hm.live slot).mpr hs) hc
  have hmap : order.map (IndexedOwners.appendMembers cells slot v) = order.map cells := by
    apply List.map_congr_left
    intro c hmem
    have hd : c ≠ slot := by intro hz; exact hnot (hz ▸ hmem)
    simp only [IndexedOwners.appendMembers,ite_eq_right hd]
  rw [List.map_append,hmap,append_interpret cells shape target slot v he hn,
    fringe_append_empty _ v (by simpa only [hc] using end_cell cells shape target slot he),← hQ]
  simp only [List.map_cons,List.map_nil,IndexedOwners.appendMembers,ite_true,hc,List.nil_append]

omit [DecidableEq α] in
theorem register_equiv (v : α) {left right : Tree α} (he : Equiv left right) :
    Equiv (register v left) (register v right) := by
  have happend : ∀ {a b : Tree α}, Equiv a b → Equiv (appendRight v a) (appendRight v b) := by
    intro a b hab
    induction hab with
    | cell hp => exact .cell (hp.append_right [v])
    | done w t => exact .done w t
    | branch hl _ _ ihr => exact .branch hl ihr
  cases he with
  | cell hp => exact .cell (hp.append_right [v])
  | done w t => exact .branch (.done w t) (.cell (.refl [v]))
  | branch hl hr => exact .branch hl (happend hr)

end DynamicLexBFS.PaperRegistrationTail
