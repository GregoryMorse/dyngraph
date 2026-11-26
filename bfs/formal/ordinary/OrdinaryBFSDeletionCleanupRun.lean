module
public import OrdinaryBFSDeletionCleanupNumbers
public import OrdinaryBFSDeletionCleanupRows

@[expose] public section

set_option autoImplicit false

/-! BFS:29. Traverse the actual reverse log. A remaining dead vertex
is a nonroot leaf at its visit. Each erasure updates linked incidence,
cached child count, the forward index and one trailing inverse slot. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionCleanupRun
open OrdinaryBFSState OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionRepairState
open OrdinaryBFSDeletionCleanupNumbers OrdinaryBFSDeletionCleanupRows OrdinaryBFSRowCounts
open OrdinaryBFSParentLoop
variable {α : Type} [DecidableEq α]

def erase (r : α) (s : Body α) (v : α) : Body α :=
  {s with
    tree := (VirtualCleanupStep.erase r s.tree v).1
    sizes := moveCounts s.sizes (VirtualTree.parent r s.tree v) none
    numbering := popNumber s.numbering v}

def cleanup (r : α) : List α → Body α → Body α
  | [], s => s
  | v::rest, s => cleanup r rest (if s.unreachable v then erase r s v else s)

structure Residue (r : α) (old : State α) (done dead : List α) (s : Body α) : Prop where
  ready : TreeReady r s
  domain : ∀ v, s.tree.present v = true ↔ v ∈ done ∨ v ∈ dead
  liveParent : ∀ v p, v ∈ done → s.tree.parent v = some p → p ∈ done
  deadDepth : ∀ v p, v ∉ done → p ≠ r → s.tree.parent v = some p → old.level p < old.level v
  numbering : TailNumbering old done dead s.numbering

theorem prepare_leaf (r v : α) (old : State α) (done dead : List α) (s : Body α)
    (h : Residue r old done (v::dead) s) (root : r ∈ done) (lost : v ∉ done)
    (order : ∀ w ∈ dead, old.level w ≤ old.level v) : ∀ w, s.tree.parent w ≠ some v := by
  intro w edge
  have missing : w ∉ done := fun mem => lost (h.liveParent w v mem edge)
  have present := (h.ready.model.parent_present w v edge).1
  have active := ((h.domain w).1 present).resolve_left missing
  have lower := h.deadDepth w v missing (fun eq => lost (eq ▸ root)) edge
  rcases List.mem_cons.mp active with same | later
  · rw [same] at lower
    omega
  · have upper := order w later
    omega

theorem erase_preserves (r v : α) (old : State α) (done dead : List α) (s : Body α)
    (h : Residue r old done (v::dead) s) (root : r ∈ done) (lost : v ∉ done)
    (order : ∀ w ∈ dead, old.level w ≤ old.level v) (unique : (v::dead).Nodup) :
    Residue r old done dead (erase r s v) ∧
    (∀ w ∈ done, VirtualTree.parent r (erase r s v).tree w = VirtualTree.parent r s.tree w ∧
      (erase r s v).tree.level w = s.tree.level w) ∧
    (∀ p row, ChildRow r s.tree p row → (∀ w ∈ row, w ∈ done) → ChildRow r (erase r s v).tree p row) := by
  have present := (h.domain v).2 (.inr (List.mem_cons_self ..))
  have away : v ≠ r := fun same => lost (same ▸ root)
  have leaf := prepare_leaf r v old done dead s h root lost order
  let next := erase r s v
  have erased := (VirtualCleanupStep.correct_cost r s.tree v h.ready.model away leaf).1
  have frame (w : α) (diff : w ≠ v) : VirtualTree.parent r next.tree w = VirtualTree.parent r s.tree w ∧
      next.tree.level w = s.tree.level w := by
    have parents := congrArg (fun a : AuxFields.State α => a.parent w) erased.fields
    have levels := congrArg (fun a : AuxFields.State α => a.level w) erased.fields
    exact ⟨by simpa [next,erase,VirtualTree.fields,AuxFields.put,diff] using parents,
      by simpa [next,erase,VirtualTree.fields,AuxFields.put,diff] using levels⟩
  have detached : VirtualTree.parent r next.tree v = none := by
    have parents := congrArg (fun a : AuxFields.State α => a.parent v) erased.fields
    simpa [next,erase,VirtualTree.fields,AuxFields.put] using parents
  have correct := counts_moved r s.tree next.tree s.sizes v h.ready.model erased.valid h.ready.counts
    (fun w different => (frame w different).1)
  have rawBack (w p : α) (selected : next.tree.parent w = some p) : s.tree.parent w = some p := by
    change (VirtualCleanupStep.erase r s.tree v).1.parent w = some p at selected
    rw [erased.parents] at selected
    by_cases same : w = v
    · simp [OwnedChildOwners.writeParent,same] at selected
    · simpa only [OwnedChildOwners.writeParent,ite_eq_right same] using selected
  refine ⟨⟨⟨erased.valid,?_⟩,?_,?_,?_,pop_number old done dead s.numbering v h.numbering lost unique⟩,
    fun w mem => frame w (fun same => lost (same ▸ mem)),?_⟩
  · rw [detached] at correct
    exact correct
  · intro w
    change (VirtualCleanupStep.erase r s.tree v).1.present w = true ↔ _
    rw [erased.presence]
    by_cases same : w = v
    · subst w
      simp [VirtualTree.writeFlag,lost,(List.nodup_cons.mp unique).1]
    · rw [VirtualTree.writeFlag,ite_eq_right same,h.domain]
      simp [List.mem_cons,same]
  · intro w p mem selected
    exact h.liveParent w p mem (rawBack w p selected)
  · intro w p missing different parent
    exact h.deadDepth w p missing different (rawBack w p parent)
  · intro p row physical retained
    have other (q : α) : ∃ xs, ChildRow r s.tree q xs := exists_row r s.tree h.ready.model q
    let input (q : α) := if q = p then row else Classical.choose (other q)
    have stored (q : α) : ChildRow r s.tree q (input q) := by
      by_cases same : q = p
      · subst q
        simpa [input] using physical
      · simpa [input,same] using Classical.choose_spec (other q)
    have after := erased_child_rows r s.tree v input h.ready.model stored present away leaf p
    have survives : v ∉ row := fun mem => lost (retained v mem)
    by_cases parent : VirtualTree.parent r s.tree v = some p <;>
      simpa [erase,input,parent,List.erase_of_not_mem survives] using after

theorem cleanup_checked (r : α) (old : State α) (done log : List α) (s : Body α)
    (h : Residue r old done (log.filter s.unreachable) s) (root : r ∈ done)
    (keep : ∀ v ∈ done, s.unreachable v = false)
    (order : log.Pairwise (fun u v => old.level v ≤ old.level u)) (unique : log.Nodup) :
    Residue r old done [] (cleanup r log s) ∧
    (∀ v ∈ done, VirtualTree.parent r (cleanup r log s).tree v = VirtualTree.parent r s.tree v ∧
      (cleanup r log s).tree.level v = s.tree.level v) ∧
    (∀ p row, ChildRow r s.tree p row → (∀ v ∈ row, v ∈ done) → ChildRow r (cleanup r log s).tree p row) := by
  induction log generalizing s with
  | nil => exact ⟨h,fun _ _ => ⟨rfl,rfl⟩,fun _ _ real _ => real⟩
  | cons v rest ih =>
    have below := List.pairwise_cons.mp order
    have tail := (List.nodup_cons.mp unique).2
    cases flag : s.unreachable v with
    | false =>
      have state : Residue r old done (rest.filter s.unreachable) s := by simpa [flag] using h
      simpa [cleanup,flag] using ih s state keep below.2 tail
    | true =>
      have state : Residue r old done (v :: rest.filter s.unreachable) s := by simpa [flag] using h
      have gone : v ∉ done := fun mem => by have impossible := keep v mem; rw [flag] at impossible; cases impossible
      have uniqueDead : (v :: rest.filter s.unreachable).Nodup := by
        exact List.nodup_cons.mpr ⟨fun mem => (List.nodup_cons.mp unique).1 (List.mem_filter.mp mem).1,
          tail.filter _⟩
      obtain ⟨current,fields,rows⟩ := erase_preserves r v old done (rest.filter s.unreachable) s state root gone
        (fun w mem => below.1 w (List.mem_filter.mp mem).1) uniqueDead
      obtain ⟨final,more,stable⟩ := ih (erase r s v) current keep below.2 tail
      simp only [cleanup,flag,ite_true]
      exact ⟨final,fun w mem => ⟨(more w mem).1.trans (fields w mem).1,(more w mem).2.trans (fields w mem).2⟩,
        fun p row physical retained => stable p row (rows p row physical retained) retained⟩

end DynamicLexBFS.OrdinaryBFSDeletionCleanupRun
