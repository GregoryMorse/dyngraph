module
public import OrdinaryBFSLiveSweepStep

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Quiet writes retain their old sibling order. A quiet
child also precedes every later same-depth old child of a later owner. -/
namespace DynamicLexBFS.OrdinaryBFSLiveSweepOrder
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents OrdinaryBFSFrontierPriority
open OrdinaryBFSFastAlignment OrdinaryBFSInsertionQueues OrdinaryBFSLiveSweepRows
open OrdinaryBFSLayerPredecessors OrdinaryBFSSecondOrder
variable {α : Type} [DecidableEq α]

def QuietBefore (old : State α) (lvl : Nat) (start : Queues α) (a b : α) : Prop :=
  start.exclude a = false → b ∈ old.order → old.level b = lvl → old.order.idxOf a < old.order.idxOf b

theorem quiet_child (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (G : α → α → Bool) (lvl : Nat) (baseOrder layer scans : List α) (start : OrdinaryBFSParentBody.State α)
    (entry : SweepEntry G r old lvl baseOrder layer scans start) (p a : α)
    (am : AtDistance G r a (lvl+1)) (owner : Earliest G layer p a)
    (quiet : start.queues.exclude a = false) : a ∈ old.children p ∧ p ∉ scans := by
  obtain ⟨q,chosen,route⟩ := entry.route a am
  have same := unique_earliest G r layer q p a chosen owner
  subst q
  cases route with
  | promote _ offer _ =>
    have tagged := entry.marked.queued p a (Or.inl offer)
    simp [quiet] at tagged
  | monitor _ watch _ _ =>
    have tagged := entry.marked.monitored a watch
    simp [quiet] at tagged
  | retain parent _ _ known _ silent _ =>
    refine ⟨?_,silent⟩
    rw [h.childLists p]
    exact List.mem_filter.mpr ⟨known,decide_eq_true parent⟩

theorem quiet_compare (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (lvl : Nat) (baseOrder layer scans : List α) (start : OrdinaryBFSParentBody.State α)
    (entry : SweepEntry (Dynamic.update true E x y) r old lvl baseOrder layer scans start)
    (p q a b : α) (am : AtDistance (Dynamic.update true E x y) r a (lvl+1))
    (bm : AtDistance (Dynamic.update true E x y) r b (lvl+1))
    (pa : Earliest (Dynamic.update true E x y) layer p a) (qb : Earliest (Dynamic.update true E x y) layer q b)
    (order : layer.idxOf p ≤ layer.idxOf q)
    (sameRow : p = q → old.parent b = some p → old.order.idxOf a < old.order.idxOf b) :
    QuietBefore old (lvl+1) start.queues a b := by
  intro quiet bOld depth
  let G := Dynamic.update true E x y
  obtain ⟨oldA,pQuiet⟩ := quiet_child E r old h G lvl baseOrder layer scans start entry p a am pa quiet
  have bRoot : b ≠ r := by intro same; rw [same,h.view.root_level] at depth; omega
  obtain ⟨k,_,_,parent,_⟩ := h.view.parents b bOld bRoot
  obtain ⟨kOld,kDepth,kMetric,edge⟩ := original_parent_at_equal_depth E r old h x y k b lvl bm depth parent
  have kMem := (entry.owners k).mpr kMetric
  have upper := qb.2.2 k kMem edge
  by_cases strict : layer.idxOf p < layer.idxOf k
  · have comparison := List.pairwise_iff_getElem.mp entry.quietOrder (layer.idxOf p) (layer.idxOf k)
      (List.idxOf_lt_length_of_mem pa.1) (List.idxOf_lt_length_of_mem kMem) strict
    simp only [List.getElem_idxOf] at comparison
    have oldB : b ∈ old.children k := by
      rw [h.childLists k]
      exact List.mem_filter.mpr ⟨bOld,decide_eq_true parent⟩
    exact child_rank_lt E r old h p k a b oldA oldB (comparison pQuiet kOld kDepth)
  · have same := equal_rank r layer p q pa.1 qb.1 (by omega)
    have original := equal_rank r layer k p kMem pa.1 (by omega)
    exact sameRow same (original ▸ parent)

theorem quiet_row (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (lvl i : Nat) (baseOrder layer scans emitted : List α)
    (start s : OrdinaryBFSParentBody.State α) (p : α) (pMem : p ∈ layer) (rank : layer.idxOf p = i)
    (entry : SweepEntry (Dynamic.update true E x y) r old lvl baseOrder layer scans start)
    (cut : BeforeOwner (Dynamic.update true E x y) r old lvl baseOrder layer emitted i start s) :
    (retained old p (baseOrder ++ emitted) ++ bucket s.queues.here p).Pairwise
      (QuietBefore old (lvl+1) start.queues) := by
  have bucketEq : bucket s.queues.here p = bucket start.queues.here p :=
    by simp only [bucket,cut.buckets p pMem]
  let row := retained old p (baseOrder ++ emitted)
  let extras := bucket s.queues.here p
  change (row ++ extras).Pairwise _
  have sorted : row.Pairwise (fun a b => old.order.idxOf a < old.order.idxOf b) := by
    simpa only [row,retained,h.childLists] using ((old_ranks_ordered E r old h).filter
      (fun v => decide (old.parent v = some p))).filter (fun v => decide (v ∉ baseOrder ++ emitted))
  refine List.pairwise_append.mpr ⟨sorted.imp (fun less _ _ _ => less),?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro a b ha _ _ quiet _ _
    have offered : extras[a] ∈ bucket start.queues.here p := bucketEq ▸ List.getElem_mem ha
    have mark := entry.marked.queued p _ (Or.inl offered)
    simp [quiet] at mark
  · intro a aMem b bMem
    have describe := owner_entries E r old h x y lvl i baseOrder layer scans emitted start s p pMem rank entry cut
    obtain ⟨am,pa⟩ := (describe a).mp (List.mem_append_left extras aMem)
    obtain ⟨bm,pb⟩ := (describe b).mp (List.mem_append_right row bMem)
    have noOriginal (parent : old.parent b = some p) : False := by
      obtain ⟨q,first,route⟩ := entry.route b bm
      have eq := unique_earliest _ r layer q p b first pb
      subst q
      have offered : b ∈ bucket start.queues.here p := bucketEq ▸ bMem
      cases route with
      | promote different _ _ => exact different parent
      | monitor _ _ _ noOffer => exact noOffer p offered
      | retain _ _ noOffer _ _ _ _ => exact noOffer p offered
    exact quiet_compare E r old h x y lvl baseOrder layer scans start entry p p a b am bm pa pb
      (Nat.le_refl _) (fun _ parent => False.elim (noOriginal parent))

end DynamicLexBFS.OrdinaryBFSLiveSweepOrder
