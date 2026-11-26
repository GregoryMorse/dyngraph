module
public import OrdinaryBFSChildEdit
public import OrdinaryBFSInsertionScanFrame

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. The parent loop emits a child by doing its linked-tree
edit, writing both numbering maps, and scanning its outgoing row when
promoted or monitored. The lookup readiness of that scan follows from
the combined tree and numbering invariant. -/
namespace DynamicLexBFS.OrdinaryBFSParentBody
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan
open OrdinaryBFSInsertionScanFrame OrdinaryBFSChildEdit
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  tree : VirtualTree.State α
  numbering : Numbering α
  queues : Queues α

structure Ready (r : α) (base : Numbering α) (done : List α) (s : State α) : Prop where
  tree : VirtualTree.Model r s.tree
  written : Prefix base s.numbering done
  rootWritten : r ∈ done
  ranks : ∀ v, s.tree.present v = true → ∃ i, 0 < i ∧ s.numbering.index v = some i
  donePresent : ∀ v ∈ done, s.tree.present v = true
  monitored : MonitorKnown s.queues (fun v => s.tree.present v = true)
  marked : Marked s.queues

structure Result (α : Type) where
  state : State α
  childVisits : Nat
  adjacencyVisits : Nat
  treeUnits : Nat

def emitChild (succ : α → List α) (r owner v : α) (lvl : Nat) (s : State α) : Option (Result α) :=
  let promoted := decide (v ∈ bucket s.queues.here owner)
  let monitored := s.queues.monitor v
  let changed := edit r s.tree owner v lvl promoted monitored
  let numbering := place s.numbering v
  if promoted || monitored then
    (scanRow numbering changed.1.level changed.1.parent owner v lvl s.queues (succ v)).map fun out =>
      ⟨⟨changed.1,numbering,out.queues⟩,1,out.inspected,changed.2⟩
  else some ⟨⟨changed.1,numbering,s.queues⟩,1,0,changed.2⟩

structure Emission (r : α) (base : Numbering α) (done : List α) (s : State α)
    (owner v : α) (row : List α) (out : Result α) : Prop where
  ready : Ready r base (done ++ [v]) out.state
  bucketFrame : out.state.queues.here owner = s.queues.here owner
  preserve : ∀ w, s.tree.present w = true → out.state.tree.present w = true
  levelFrame : ∀ w, w ≠ v → out.state.tree.level w = s.tree.level w
  counts : out.childVisits = 1 ∧ out.treeUnits ≤ 36 ∧
    out.adjacencyVisits =
      if v ∈ bucket s.queues.here owner ∨ s.queues.monitor v = true then row.length else 0

theorem emit_child (succ : α → List α) (r : α) (base : Numbering α) (done : List α)
    (s : State α) (owner v : α) (lvl : Nat) (h : Ready r base done s)
    (active : owner ∈ done) (fresh : v ∉ done)
    (eligible : s.tree.present v = true ∨ v ∈ bucket s.queues.here owner) :
    ∃ out, emitChild succ r owner v lvl s = some out ∧ Emission r base done s owner v (succ v) out := by
  let promo := decide (v ∈ bucket s.queues.here owner)
  let watched := s.queues.monitor v
  let changed := edit r s.tree owner v lvl promo watched
  let n := place s.numbering v
  have notRoot : v ≠ r := fun eq => fresh (eq.symm ▸ h.rootWritten)
  have different : owner ≠ v := fun eq => fresh (eq ▸ active)
  have presentOwner := h.donePresent owner active
  have register : s.tree.present v = true ∨ (promo = true ∧ watched = false) := by
    by_cases present : s.tree.present v = true
    · exact Or.inl present
    · have offer := eligible.resolve_left present
      have unmonitored : watched = false := Bool.eq_false_iff.mpr (fun yes => present (h.monitored v yes))
      exact Or.inr ⟨decide_eq_true offer,unmonitored⟩
  have editOk := edit_correct r s.tree owner v lvl promo watched h.tree notRoot different presentOwner register
  have edited : Edited r s.tree v changed := editOk
  have preserves (w : α) (old : s.tree.present w = true) : changed.1.present w = true := by
    by_cases eq : w = v
    · subst w
      exact edited.present
    · obtain ⟨d,dep⟩ := (h.tree.level_present w).mpr old
      exact (edited.valid.level_present w).mp ⟨d,(edited.levels w eq).trans dep⟩
  have ranks (w : α) (present : changed.1.present w = true) : ∃ i, 0 < i ∧ n.index w = some i := by
    by_cases eq : w = v
    · subst w
      exact ⟨s.numbering.next,by rw [h.written.next]; omega,by simp [n,place,PositionStore.put]⟩
    · obtain ⟨d,dep⟩ := (edited.valid.level_present w).mpr present
      obtain ⟨i,pos,lookup⟩ := h.ranks w ((h.tree.level_present w).mp ⟨d,(edited.levels w eq).symm.trans dep⟩)
      exact ⟨i,pos,by simpa [n,place,PositionStore.put,eq] using lookup⟩
  have oldRank (w : α) (atLevel : changed.1.level w = some (lvl+1)) :
      ∃ p i, changed.1.parent w = some p ∧ n.index p = some i := by
    have nonroot : w ≠ r := by
      intro eq
      subst w
      rw [edited.valid.root_level] at atLevel
      have impossible := Option.some.inj atLevel
      omega
    obtain ⟨p,parent⟩ := edited.valid.present_parent w nonroot
      ((edited.valid.level_present w).mp ⟨_,atLevel⟩)
    obtain ⟨i,_,lookup⟩ := ranks p (edited.valid.parent_present w p parent).2
    exact ⟨p,i,parent,lookup⟩
  have known : MonitorKnown s.queues (fun w => changed.1.present w = true) :=
    fun w yes => preserves w (h.monitored w yes)
  have ready (qs : Queues α) (m : Marked qs) (k : MonitorKnown qs (fun w => changed.1.present w = true)) :
      Ready r base (done ++ [v]) ⟨changed.1,n,qs⟩ := by
    refine ⟨edited.valid,place_prefix base s.numbering done h.written v fresh,
      List.mem_append_left _ h.rootWritten,ranks,?_,k,m⟩
    intro w mem
    rcases List.mem_append.mp mem with old | singleton
    · exact preserves w (h.donePresent w old)
    · have eq : w = v := by simpa using singleton
      subst w
      exact edited.present
  by_cases scan : (promo || watched) = true
  · have j : n.index v = some s.numbering.next := by simp [n,place,PositionStore.put]
    obtain ⟨row,computed,hs⟩ := scan_correct n changed.1.level changed.1.parent owner v lvl s.queues
      (succ v) h.marked _ j (fun w _ => oldRank w)
    have frame := scan_frame s.queues row n changed.1.level changed.1.parent owner v lvl (succ v)
      _ known (fun w p hwp => (edited.valid.parent_present w p hwp).1) different computed
    have needed : v ∈ bucket s.queues.here owner ∨ s.queues.monitor v = true := by simpa [promo,watched] using scan
    refine ⟨⟨⟨changed.1,n,row.queues⟩,1,row.inspected,changed.2⟩,?_,
      ready _ hs.marked frame.2,frame.1,preserves,edited.levels,?_⟩
    · unfold emitChild
      change (if (promo || watched) = true then
        (scanRow n changed.1.level changed.1.parent owner v lvl s.queues (succ v)).map
          (fun result => (⟨⟨changed.1,n,result.queues⟩,1,result.inspected,changed.2⟩ : Result α)) else _) = _
      rw [ite_eq_left scan,computed] <;> rfl
    · exact ⟨rfl,edited.cost,by simpa [needed] using hs.count⟩
  · have unnecessary : ¬(v ∈ bucket s.queues.here owner ∨ s.queues.monitor v = true) := by
      simpa [promo,watched] using scan
    refine ⟨⟨⟨changed.1,n,s.queues⟩,1,0,changed.2⟩,?_,ready _ h.marked known,rfl,preserves,edited.levels,?_⟩
    · unfold emitChild
      change (if (promo || watched) = true then _ else _) = _
      rw [ite_eq_right scan] <;> rfl
    · exact ⟨rfl,edited.cost, by simp [unnecessary]⟩

end DynamicLexBFS.OrdinaryBFSParentBody
