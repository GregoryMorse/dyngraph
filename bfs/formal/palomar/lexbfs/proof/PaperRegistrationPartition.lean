module
public import PaperRegisterMembers

@[expose] public section

/-! S02.correct / LEX:extra:registration. Registration appends a member
through indexed links and inserts an empty end cell into the outer list.
Positive cell handles are an old cached-representation condition; deriving
that cache from initialization and active repair is a separate obligation. -/
namespace DynamicLexBFS.PaperRegistrationPartition
open IndexedCells
variable {α : Type} [DecidableEq α]

def orderAfter (order : List Nat) (slot : Nat) (C : List α) :=
  if C = [] then order ++ [slot] else order

def append (state : IndexedRefinement.State α) (slot : Nat) (v : α) : IndexedRefinement.State α × Nat :=
  let wasEmpty := IndexedCells.emptyCell state.members slot
  let grown := PaperRegisterMembers.append state.members slot v
  if wasEmpty then
    let linked := IndexedLinks.run (IndexedLinks.insertBefore 0 slot) state.outer
    (⟨grown.1,linked.2.1⟩,grown.2+linked.2.2+3)
  else (⟨grown.1,state.outer⟩,grown.2+3)

theorem append_correct (state : IndexedRefinement.State α) (cells : Nat → List α)
    (order : List Nat) (slot : Nat) (v : α)
    (hm : IndexedRefinement.Valid state cells order) (hf : state.members.owner v = none)
    (hp : 0 < slot) :
    IndexedRefinement.Valid (append state slot v).1 (IndexedOwners.appendMembers cells slot v)
      (orderAfter order slot (cells slot)) ∧ (append state slot v).2 ≤ 15 := by
  have hmem := PaperRegisterMembers.append_correct state.members cells slot v hm.members hf
  have hempty := IndexedCells.empty_cell_iff state.members cells hm.members slot
  by_cases he : cells slot = []
  · have hb : IndexedCells.emptyCell state.members slot = true := hempty.mpr he
    have hs : slot ∉ order := by intro hs; exact ((hm.live slot).mpr hs) he
    have hfresh : slot ∉ 0 :: (order ++ []) := by simp [hs,Nat.ne_of_gt hp]
    have hout := IndexedLinks.insert_rep state.outer 0 slot order []
      (by simpa only [List.append_nil] using hm.outer) hfresh
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · simpa only [append,hb,ite_true] using hmem.1
    · simpa only [append,hb,ite_true,IndexedLinks.insert_run,List.headD_nil,
        List.append_nil,orderAfter,he,ite_true] using hout
    · intro c
      by_cases hc : c = slot
      · subst c
        simp [IndexedOwners.appendMembers,orderAfter,he]
      · simpa only [IndexedOwners.appendMembers,ite_eq_right hc,orderAfter,he,ite_true,
          List.mem_append,List.mem_singleton,or_iff_left hc] using hm.live c
    · simp only [append,hb,ite_true,IndexedLinks.insert_run,hmem.2]
      decide
  · have hb : IndexedCells.emptyCell state.members slot = false := by
      cases hb : IndexedCells.emptyCell state.members slot with
      | false => rfl
      | true => exact False.elim (he (hempty.mp hb))
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · simpa only [append,hb,Bool.false_eq_true,ite_false] using hmem.1
    · simpa only [append,hb,Bool.false_eq_true,ite_false,orderAfter,ite_eq_right he] using hm.outer
    · intro c
      by_cases hc : c = slot
      · subst c
        have hs := (hm.live slot).mp he
        simp [IndexedOwners.appendMembers,orderAfter,he,hs]
      · simpa only [IndexedOwners.appendMembers,ite_eq_right hc,orderAfter,ite_eq_right he] using hm.live c
    · simp only [append,hb,Bool.false_eq_true,ite_false,hmem.2]
      decide

def grow (a v : α) (C : List α) : List α := if a ∈ C then C ++ [v] else C

theorem append_as_grow (state : IndexedCells.State α) (cells : Nat → List α) (slot : Nat)
    (a v : α) (hm : IndexedCells.Rep state cells) (ha : a ∈ cells slot) :
    ∀ c, IndexedOwners.appendMembers cells slot v c = grow a v (cells c) := by
  intro c
  by_cases hc : c = slot
  · subst c
    simp only [IndexedOwners.appendMembers,ite_true,grow,ite_eq_left ha]
  · have hnot := IndexedOwners.distinct_cells state.owner cells hm.1 slot c (Ne.symm hc) a ha
    simp only [IndexedOwners.appendMembers,ite_eq_right hc,grow,ite_eq_right hnot]

theorem fringe_grow (cells newCells : Nat → List α) (a v : α) (shape : CertificateHeap.Shape α)
    (he : ∀ c, newCells c = grow a v (cells c)) :
    History.fringe (CertificateHeap.interpret newCells shape) =
      (History.fringe (CertificateHeap.interpret cells shape)).map (grow a v) := by
  induction shape with
  | cell id c =>
    rw [CertificateHeap.interpret,he]
    by_cases ha : a ∈ cells c
    · have hn : cells c ≠ [] := by intro hz; rw [hz] at ha; cases ha
      simp [grow,ha,History.fringe,hn,CertificateHeap.interpret]
    · simp only [grow,ite_eq_right ha,CertificateHeap.interpret,History.fringe]
      split <;> simp [grow,ha]
  | done _ _ _ => rfl
  | branch _ _ _ _ _ ihl ihr =>
    simp only [CertificateHeap.interpret,History.fringe,List.map_append,ihl,ihr]

theorem nonempty_fringe (state : IndexedCells.State α) (cells : Nat → List α) (order : List Nat)
    (shape : CertificateHeap.Shape α) (slot : Nat) (v : α)
    (hm : IndexedCells.Rep state cells) (hne : cells slot ≠ [])
    (hQ : order.map cells = History.fringe (CertificateHeap.interpret cells shape)) :
    order.map (IndexedOwners.appendMembers cells slot v) =
      History.fringe (CertificateHeap.interpret (IndexedOwners.appendMembers cells slot v) shape) := by
  have hex : ∃ a, a ∈ cells slot := by
    cases hc : cells slot with
    | nil => exact False.elim (hne hc)
    | cons a rest => exact ⟨a,by simp only [List.mem_cons_self]⟩
  obtain ⟨a,ha⟩ := hex
  have hg := append_as_grow state cells slot a v hm ha
  have hf := fringe_grow cells (IndexedOwners.appendMembers cells slot v) a v shape hg
  rw [hf,← hQ,List.map_map]
  apply List.map_congr_left
  intro c _
  exact hg c

end DynamicLexBFS.PaperRegistrationPartition
