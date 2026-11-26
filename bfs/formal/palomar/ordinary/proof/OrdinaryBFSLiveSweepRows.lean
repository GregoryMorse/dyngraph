module
public import OrdinaryBFSDispatchEntry

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. At a cut in a sweep, a remaining owner's live row and
pending bucket contain exactly the next-layer vertices assigned to it.
The cut describes the writes and physical rows that precede the next
dispatch. -/
namespace DynamicLexBFS.OrdinaryBFSLiveSweepRows
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents
open OrdinaryBFSFrontierPriority OrdinaryBFSFastAlignment OrdinaryBFSInsertionQueues
open OrdinaryBFSParentLoop OrdinaryBFSDispatchEntry OrdinaryBFSMixedChildren OrdinaryBFSLayerPredecessors
open OrdinaryBFSInitialParent OrdinaryBFSNextScanMetric Completion
variable {α : Type} [DecidableEq α]

structure BeforeOwner (G : α → α → Bool) (r : α) (old : State α) (lvl : Nat)
    (baseOrder layer emitted : List α) (i : Nat) (start s : OrdinaryBFSParentBody.State α) : Prop where
  previous : ∀ v, v ∈ emitted ↔ AtDistance G r v (lvl+1) ∧
    ∃ p, layer.idxOf p < i ∧ Earliest G layer p v
  rows : ∀ p ∈ layer, i ≤ layer.idxOf p →
    ChildRow r s.tree p (retained old p (baseOrder ++ emitted))
  original : ∀ v, v ∉ baseOrder ++ emitted → VirtualTree.parent r s.tree v = old.parent v ∧
    s.tree.level v = (oldFields old).level v
  buckets : ∀ p ∈ layer, s.queues.here p = start.queues.here p
  watches : ∀ v, AtDistance G r v (lvl+1) → v ∉ baseOrder ++ emitted →
    s.queues.monitor v = start.queues.monitor v
  futureRows : ∀ p d, lvl < d → AtDistance G r p d →
    ChildRow r s.tree p (retained old p (baseOrder ++ emitted))

theorem initial_cut (G : α → α → Bool) (r : α) (old : State α) (lvl : Nat)
    (baseOrder layer scans : List α) (start : OrdinaryBFSParentBody.State α)
    (entry : SweepEntry G r old lvl baseOrder layer scans start) :
    BeforeOwner G r old lvl baseOrder layer [] 0 start start := by
  refine ⟨by simp,?_,?_,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  · simpa only [List.append_nil] using fun p member (_ : 0 ≤ layer.idxOf p) =>
      entry.rows p lvl (Nat.le_refl _) ((entry.owners p).mp member)
  · simpa only [List.append_nil] using entry.original
  · simpa only [List.append_nil] using fun p d later => entry.rows p d (Nat.le_of_lt later)

theorem equal_rank (r : α) (layer : List α) (p q : α) (pm : p ∈ layer) (qm : q ∈ layer)
    (ranks : layer.idxOf p = layer.idxOf q) : p = q := by
  simpa only [at_index layer r p pm,at_index layer r q qm] using congrArg (Relabel.position layer r) ranks

theorem unique_earliest (G : α → α → Bool) (r : α) (layer : List α) (p q v : α)
    (first : Earliest G layer p v) (second : Earliest G layer q v) : p = q :=
  equal_rank r layer p q first.1 second.1
    (Nat.le_antisymm (first.2.2 q second.1 second.2.1) (second.2.2 p first.1 first.2.1))

theorem owner_unwritten (G : α → α → Bool) (r : α) (old : State α) (lvl i : Nat)
    (baseOrder layer scans emitted : List α) (start s : OrdinaryBFSParentBody.State α)
    (entry : SweepEntry G r old lvl baseOrder layer scans start)
    (cut : BeforeOwner G r old lvl baseOrder layer emitted i start s)
    (p v : α) (pRank : layer.idxOf p = i) (distance : AtDistance G r v (lvl+1))
    (owner : Earliest G layer p v) : v ∉ baseOrder ++ emitted := by
  intro existsIn
  rcases List.mem_append.mp existsIn with prior | seen
  · obtain ⟨d,bounded,old⟩ := (entry.through v).mp prior
    have eq := OrdinaryBFSSecondWindow.distance_determined G r v (lvl+1) d distance old
    omega
  · obtain ⟨_,other,prior,first⟩ := (cut.previous v).mp seen
    have eq := unique_earliest G r layer other p v first owner
    rw [eq,pRank] at prior
    omega

theorem owner_entries (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (lvl i : Nat) (baseOrder layer scans emitted : List α)
    (start s : OrdinaryBFSParentBody.State α) (p : α) (pMem : p ∈ layer) (pRank : layer.idxOf p = i)
    (entry : SweepEntry (Dynamic.update true E x y) r old lvl baseOrder layer scans start)
    (cut : BeforeOwner (Dynamic.update true E x y) r old lvl baseOrder layer emitted i start s) (v : α) :
    v ∈ retained old p (baseOrder ++ emitted) ++ bucket s.queues.here p ↔
      AtDistance (Dynamic.update true E x y) r v (lvl+1) ∧ Earliest (Dynamic.update true E x y) layer p v := by
  let G := Dynamic.update true E x y
  have sameBucket : bucket s.queues.here p = bucket start.queues.here p :=
    by simp only [bucket,cut.buckets p pMem]
  rw [List.mem_append,sameBucket]
  constructor
  · rintro (kept | pending)
    · have members : v ∈ old.children p ∧ v ∉ baseOrder ++ emitted := by simpa [retained] using kept
      obtain ⟨_,stored,_⟩ := child_depth E r old h p v members.1
      have selected : ParentState.first E r old.order v = some p := h.earliest ▸ stored
      have edge := ArxivBFSMonotonic.insert_includes E x y p v
        (ArxivBFSBridge.first_edges E r v p old.order selected).2
      have path : Metric.Walk G r v (lvl+1) := .step ((entry.owners p).mp pMem).1 edge
      obtain ⟨d,bounded,least⟩ := shortest_within_walk G r v (lvl+1) path
      have distance : AtDistance G r v (lvl+1) := by
        have eq : d = lvl+1 := by
          by_cases earlier : d ≤ lvl
          · exact False.elim (members.2 (List.mem_append_left _ ((entry.through v).mpr ⟨d,earlier,least⟩)))
          · omega
        exact eq ▸ least
      obtain ⟨q,first,_⟩ := entry.route v distance
      have order := first.2.2 p pMem edge
      have same : q = p := by
        by_cases equal : layer.idxOf q = layer.idxOf p
        · exact equal_rank r layer q p first.1 pMem equal
        · have earlier : layer.idxOf q < i := by omega
          exact False.elim (members.2 (List.mem_append_right _
            ((cut.previous v).mpr ⟨distance,q,earlier,first⟩)))
      exact ⟨distance,same ▸ first⟩
    · exact entry.offers p v pending
  · rintro ⟨distance,first⟩
    obtain ⟨q,chosen,mode⟩ := entry.route v distance
    have same := unique_earliest G r layer q p v chosen first
    subst q
    have unused := owner_unwritten G r old lvl i baseOrder layer scans emitted start s entry cut
      p v pRank distance first
    have fromTree (stored : old.parent v = some p) : v ∈ retained old p (baseOrder ++ emitted) := by
      obtain ⟨known,_,_⟩ := old_child_depth E r old h p v stored
      refine List.mem_filter.mpr ⟨?_,decide_eq_true unused⟩
      rw [h.childLists p]
      exact List.mem_filter.mpr ⟨known,decide_eq_true stored⟩
    cases mode with
    | promote _ offer _ => exact Or.inr offer
    | monitor stored _ _ _ => exact Or.inl (fromTree stored)
    | retain stored _ _ _ _ _ _ => exact Or.inl (fromTree stored)

theorem dispatch_rows_valid (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (lvl i : Nat) (baseOrder layer scans emitted : List α)
    (start s : OrdinaryBFSParentBody.State α) (p : α) (pMem : p ∈ layer) (pRank : layer.idxOf p = i) (pRoot : p ≠ r)
    (entry : SweepEntry (Dynamic.update true E x y) r old lvl baseOrder layer scans start)
    (cut : BeforeOwner (Dynamic.update true E x y) r old lvl baseOrder layer emitted i start s)
    (unique : (baseOrder ++ emitted).Nodup) :
    let entries := retained old p (baseOrder ++ emitted) ++ bucket s.queues.here p
    ((baseOrder ++ emitted) ++ entries).Nodup ∧ ∀ v ∈ entries, Mode r p v (lvl+1) s := by
  let G := Dynamic.update true E x y
  let row := retained old p (baseOrder ++ emitted)
  let entries := row ++ bucket s.queues.here p
  have exactAt := owner_entries E r old h x y lvl i baseOrder layer scans emitted start s p pMem pRank entry cut
  have pending : bucket s.queues.here p = bucket start.queues.here p := by simp only [bucket,cut.buckets p pMem]
  have rowUnique : row.Nodup := by
    simp only [row,retained,h.childLists]
    exact (h.view.bfs.2.1.filter _).filter _
  have disjoint : ∀ u ∈ row, ∀ v ∈ bucket s.queues.here p, u ≠ v := by
    intro u known v offered same
    subst u
    have oldChild : v ∈ old.children p := (List.mem_filter.mp known).1
    have stored := (child_depth E r old h p v oldChild).2.1
    have ⟨distance,own⟩ := (exactAt v).mp (List.mem_append_right _ offered)
    obtain ⟨q,first,route⟩ := entry.route v distance
    have same := unique_earliest G r layer q p v first own
    subst q
    have wasOffered := pending ▸ offered
    cases route with
    | promote different _ _ => exact different stored
    | monitor _ _ _ noOffer => exact noOffer p wasOffered
    | retain _ _ noOffer _ _ _ _ => exact noOffer p wasOffered
  have entriesUnique : entries.Nodup := List.nodup_append.mpr
    ⟨rowUnique,pending.symm ▸ entry.offerNodup p,disjoint⟩
  refine ⟨List.nodup_append.mpr ⟨unique,entriesUnique,?_⟩,?_⟩
  · intro w prev v mem equal
    subst w
    obtain ⟨distance,owner⟩ := (exactAt v).mp mem
    exact (owner_unwritten G r old lvl i baseOrder layer scans emitted start s entry cut p v pRank distance owner) prev
  · intro v mem
    obtain ⟨distance,owner⟩ := (exactAt v).mp mem
    have unused := owner_unwritten G r old lvl i baseOrder layer scans emitted start s entry cut p v pRank distance owner
    obtain ⟨q,first,route⟩ := entry.route v distance
    have same := unique_earliest G r layer q p v first owner
    subst q
    obtain ⟨parent,level⟩ := cut.original v unused
    exact routed_mode old s r p v (lvl+1) scans pRoot start.queues route (cut.buckets p pMem)
      (cut.watches v distance unused) parent level

end DynamicLexBFS.OrdinaryBFSLiveSweepRows
