module
public import PaperRegistrationHistory
public import PaperPointerOps

@[expose] public section

/-! S02.correct / LEX:extra:registration. The actual constant-length member
link splice and one owner assignment used at a cached all-miss cell.
The old cache's validity and full outer/certificate registration are not
postulated as conclusions here. The selected field charge is separate from
the dictionary expectation and the full graph cost theorem. -/
namespace DynamicLexBFS.PaperRegisterMembers
open IndexedCells
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem slot_vertex (cells : Nat → List α) (shape : CertificateHeap.Shape α) (slot : Nat) (v : α)
    (hs : slot ∈ CertificateHeap.slots shape) (hv : v ∈ cells slot) :
    v ∈ History.vertices (CertificateHeap.interpret cells shape) := by
  induction shape with
  | cell id c =>
    have he : slot = c := List.mem_singleton.mp hs
    simpa only [he,CertificateHeap.interpret,History.vertices] using hv
  | done _ _ _ => cases hs
  | branch id k t left right ihl ihr =>
    rcases List.mem_append.mp hs with hl | hr
    · exact List.mem_append_left _ (ihl hl)
    · exact List.mem_append_right _ (ihr hr)

theorem model_owner_absent (E : α → α → Bool) (r v : α) (V order : List α)
    (state : PaperLexCore.State α) (hm : PaperLexCore.Model E r V order state)
    (hr : r ∈ V) (hfresh : v ∉ V) : state.base.base.core.machine.base.partition.members.owner v = none := by
  obtain ⟨cells,live,shape,hcert,he,_⟩ := hm.core.core.core.core.machine.2
  apply (IndexedOwners.absent_iff _ _ hcert.partition.members.1 v).mpr
  intro c hc
  have hne : cells c ≠ [] := by intro hz; rw [hz] at hc; cases hc
  have hslot := hcert.active c ((hcert.partition.live c).mp hne)
  have hvertex := slot_vertex cells shape c v hslot hc
  have hold := he.vertices.mem_iff.mp hvertex
  have hinit := (History.run_vertices E 1 order (Size.initial r V)).mem_iff.mp hold
  exact hfresh ((Size.initial_vertices r V hr).mem_iff.mp hinit)

def append (state : IndexedCells.State α) (slot : Nat) (v : α) : IndexedCells.State α × Nat :=
  let linked := IndexedLinks.run (IndexedLinks.insertBefore (sentinel slot) (member v)) state.links
  (⟨linked.2.1,IndexedOwners.put state.owner v (some slot)⟩,linked.2.2+2)

theorem append_correct (state : IndexedCells.State α) (cells : Nat → List α) (slot : Nat) (v : α)
    (hr : IndexedCells.Rep state cells) (hf : state.owner v = none) :
    IndexedCells.Rep (append state slot v).1 (IndexedOwners.appendMembers cells slot v) ∧
      (append state slot v).2 = 7 := by
  have habsent := (IndexedOwners.absent_iff state.owner cells hr.1 v).mp hf
  have howner := IndexedOwners.append_rep state.owner cells slot v hr.1 hf
  refine ⟨⟨howner,?_⟩,rfl⟩
  intro c
  rw [show (append state slot v).1.links = IndexedLinks.insertBeforeState state.links
    (sentinel slot) (member v) from rfl]
  by_cases hc : c = slot
  · subst c
    have htarget : IndexedLinks.Rep state.links (sentinel slot) ((cells slot).map member ++ []) := by
      simpa only [List.append_nil] using hr.2 slot
    have hfresh : member v ∉ sentinel slot :: ((cells slot).map member ++ []) := by
      simpa only [List.append_nil,sentinel,member,List.mem_cons,List.mem_map,Sum.inr.injEq,
        exists_eq_right,reduceCtorEq,false_or] using habsent slot
    have hins := IndexedLinks.insert_rep state.links (sentinel slot) (member v)
      ((cells slot).map member) [] htarget hfresh
    simpa only [IndexedOwners.appendMembers,ite_true,List.map_append,List.map_cons,List.map_nil,
      List.headD_nil,List.append_nil] using hins
  · have hdis := IndexedCells.address_disjoint state cells hr slot c (Ne.symm hc)
    have hprev : state.links.prev (sentinel slot) = IndexedLinks.last (sentinel slot) ((cells slot).map member) := by
      simpa only [List.append_nil,List.headD_nil] using
        (IndexedLinks.links_gap state.links (sentinel slot) ((cells slot).map member) []
          (by simpa only [List.append_nil] using hr.2 slot)).1
    have hp : state.links.prev (sentinel slot) ∉ sentinel c :: (cells c).map member := by
      rw [hprev]
      exact hdis _ (IndexedLinks.last_member _ _)
    have hq : sentinel slot ∉ sentinel c :: (cells c).map member := hdis _ (by simp)
    have hv : member v ∉ sentinel c :: (cells c).map member := by
      simpa only [sentinel,member,List.mem_cons,List.mem_map,Sum.inr.injEq,
        exists_eq_right,reduceCtorEq,false_or] using habsent c
    have hframe := IndexedLinks.insert_frame state.links (sentinel slot) (member v)
      (sentinel c) ((cells c).map member) (hr.2 c) hp hq hv
    simpa only [IndexedOwners.appendMembers,ite_eq_right hc] using hframe

theorem append_owner_frame (state : IndexedCells.State α) (slot : Nat) (v w : α) (hw : w ≠ v) :
    (append state slot v).1.owner w = state.owner w := by
  simp only [append,IndexedOwners.put,ite_eq_right hw]

end DynamicLexBFS.PaperRegisterMembers
