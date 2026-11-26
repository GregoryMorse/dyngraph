module
public import OrdinaryBFSSecondWindow

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The initial second-sweep rows and the rotated offers
cover the vertices at the next shortest distance. Only the head can
have a pending bucket, and precisely its retained children are monitored. -/
namespace DynamicLexBFS.OrdinaryBFSSecondFrontier
open OrdinaryBFSState OrdinaryBFSInitialParent OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSRemainingLayer OrdinaryBFSFirstLayerMetric
open OrdinaryBFSFirstLayerExit OrdinaryBFSSecondWindow OrdinaryBFSNextFrontier OrdinaryBFSHeadQueue
open OrdinaryBFSHeadOffer OrdinaryBFSHeadQueueExit OrdinaryBFSPostTailRows OrdinaryBFSAfterTailCut
open OrdinaryBFSFirstLayerTree OrdinaryBFSPostTail OrdinaryBFSParentLoop OrdinaryBFSLiveParent
open OrdinaryBFSLiveChildChain
variable {α : Type} [DecidableEq α]

theorem owner_not_tail (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y owner : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (active : AtDistance (Dynamic.update true E x y) r owner target) : owner ≠ x := by
  have bounds := active_bounds old x y target begins
  intro same
  subst owner
  rcases (first_distances E r old h x y target begins x target (Nat.le_refl _)).mp active with
    ⟨eq,_⟩ | ⟨_,_,depth⟩
  · have known : y ∈ old.order := eq ▸ bounds.1
    have limit := bounds.2.2 known
    rw [←eq] at limit
    omega
  · omega

theorem row_parent (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y owner v : α) (target : Nat) (s : OrdinaryBFSParentBody.State α)
    (fields : VirtualTree.fields r s.tree = AuxFields.put (oldFields old) y (some x) (some target))
    (notTail : owner ≠ x) (notRoot : owner ≠ r) (member : v ∈ afterRows old x y owner) :
    s.tree.parent v = some owner := by
  obtain ⟨retained,away⟩ := (later_mem E r old h x y owner v notTail).mp member
  have parent := (child_depth E r old h owner v retained).2.1
  have updated := congrArg (fun f : AuxFields.State α => f.parent v) fields
  have logical : VirtualTree.parent r s.tree v = some owner := by
    simpa [VirtualTree.fields,AuxFields.put,oldFields,away,parent] using updated
  exact (VirtualTree.raw_nonroot r s.tree v owner notRoot).mp logical

structure InitialRows (E : α → α → Bool) (r : α) (old : State α) (x y : α) (target : Nat)
    (done : List α) (s : OrdinaryBFSParentBody.State α) : Prop where
  emptyOthers : ∀ p, p ≠ y → s.queues.here p = none
  rowDistinct : ∀ p, AtDistance E r p target →
    (done ++ (afterRows old x y p ++ bucket s.queues.here p)).Nodup
  rowDepth : ∀ p, AtDistance E r p target →
    ∀ v ∈ afterRows old x y p ++ bucket s.queues.here p, AtDistance E r v (target+1)
  quietOthers : ∀ p, AtDistance E r p target → p ≠ y →
    ∀ v ∈ afterRows old x y p, s.queues.monitor v = false
  headWatched : ∀ v ∈ afterRows old x y y, s.queues.monitor v = true
  awakeHead : s.queues.here y = none → afterRows old x y y = []
  cover : ∀ v, AtDistance E r v (target+1) →
    ∃ p, AtDistance E r p target ∧ v ∈ afterRows old x y p ++ bucket s.queues.here p

theorem build_rows (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α)
    (h : Valid E r old) (x y : α) (target : Nat) (w : Window) (done : List α)
    (s : OrdinaryBFSParentBody.State α) (select : α → Bool)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (cut : AtCut r old x y target w w.last done s)
    (description : Described x y select s.tree.parent (succ y) s.queues)
    (sound : ∀ v, Picked select (succ y) v → AtDistance (Dynamic.update true E x y) r v (target+1))
    (new : ∀ v, AtDistance (Dynamic.update true E x y) r v (target+1) →
      (∀ _ : v ∈ old.order, target+1 < old.level v) → Picked select (succ y) v)
    (headChildren : ∀ v ∈ old.children y, s.queues.monitor v = true) :
    InitialRows (Dynamic.update true E x y) r old x y target done (rotateState s) := by
  let G := Dynamic.update true E x y
  let t := rotateState s
  have head : AtDistance G r y target :=
    (first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr (Or.inl ⟨rfl,rfl⟩)
  have targetEq := (active_bounds old x y target begins).2.1
  obtain ⟨elsewhere,awake,offers,watched,unique⟩ :=
    rotated_head x y select s.tree.parent (succ y) s.queues description
  have raw (p v : α) (atDepth : AtDistance G r p target) (row : v ∈ afterRows old x y p) :
      s.tree.parent v = some p := by
    have away : p ≠ r := by
      intro eq
      subst p
      have impossible := atDepth.2 0 .root
      omega
    exact row_parent E r old h x y p v target s cut.fields (owner_not_tail E r old h x y p
      target begins atDepth) away row
  have headWatch (v : α) (member : v ∈ afterRows old x y y) : t.queues.monitor v = true :=
    headChildren v ((later_mem E r old h x y y v (owner_not_tail E r old h x y y target begins
      head)).mp member).1
  have depth (p : α) (owner : AtDistance G r p target)
      (v : α) (member : v ∈ afterRows old x y p ++ bucket t.queues.here p) :
      AtDistance G r v (target+1) := by
    rcases List.mem_append.mp member with row | pending
    · by_cases isHead : p = y
      · subst p
        exact sound v ((watched v).mp (headWatch v row)).1
      · obtain ⟨child,away⟩ := (later_mem E r old h x y p v
          (owner_not_tail E r old h x y p target begins owner)).mp row
        have oldDepth := (((first_distances E r old h x y target begins p target
          (Nat.le_refl _)).mp owner).resolve_left (fun eq => isHead eq.1)).2.2
        obtain ⟨seen,_,childLevel⟩ := child_depth E r old h p v child
        exact (next_distance E r old h x y v target begins).mpr
          ⟨away,fun _ => by omega,Or.inl ⟨seen,by omega⟩⟩
    · by_cases isHead : p = y
      · subst p
        exact sound v ((offers v).mp pending).1
      · have empty : t.queues.here p = none := elsewhere p isHead
        simp [bucket,empty] at pending
  refine ⟨elsewhere,?_,depth,?_,headWatch,?_,?_⟩
  · intro p owner
    apply List.nodup_append.mpr
    refine ⟨cut.ready.written.unique,?_,?_⟩
    · have rowUnique : (afterRows old x y p).Nodup := by
        rw [later_row E r old h x y p (owner_not_tail E r old h x y p target begins owner),h.childLists]
        exact (h.view.bfs.2.1.filter _).filter _
      by_cases isHead : p = y
      · subst p
        refine List.nodup_append.mpr ⟨rowUnique,unique,?_⟩
        intro v row z pending same
        subst z
        exact ((offers v).mp pending).2 (raw y v owner row)
      · have empty : (rotateState s).queues.here p = none := elsewhere p isHead
        simpa [bucket,empty] using rowUnique
    · intro v earlier z row same
      subst z
      obtain ⟨d,le,early⟩ := ((layer_semantics E r old h x y target w done s begins read cut).1 v).mp earlier
      have incompatible := distance_determined G r v d (target+1) early (depth p owner v row)
      omega
  · intro p owner different v row
    cases status : t.queues.monitor v
    · rfl
    · exact False.elim (different (Option.some.inj ((raw p v owner row).symm.trans ((watched v).mp status).2)))
  · intro sleep
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v row
    exact (awake.mpr ⟨v,((watched v).mp (headWatch v row)).1⟩) sleep
  · intro v distance
    obtain ⟨away,after,_⟩ := (next_distance E r old h x y v target begins).mp distance
    by_cases earlier : v ∈ old.order ∧ old.level v = target+1
    · have notRoot : v ≠ r := by
        intro eq
        have oldDepth := earlier.2
        rw [eq,h.view.root_level] at oldDepth
        omega
      obtain ⟨p,seen,_,previous,levels⟩ := h.view.parents v earlier.1 notRoot
      have owner : AtDistance G r p target := by
        by_cases same : p = y
        · exact same ▸ head
        · exact (first_distances E r old h x y target begins p target (Nat.le_refl _)).mpr
            (Or.inr ⟨same,seen,by omega⟩)
      have row : v ∈ old.children p := by rw [h.childLists p]; simp [earlier.1,previous]
      exact ⟨p,owner,List.mem_append_left _ ((later_mem E r old h x y p v
        (owner_not_tail E r old h x y p target begins owner)).mpr ⟨row,away⟩)⟩
    · have picked := new v distance (fun mem => by
        have bound := after mem
        have different : old.level v ≠ target+1 := fun same => earlier ⟨mem,same⟩
        omega)
      by_cases same : s.tree.parent v = some y
      · have value := congrArg (fun f : AuxFields.State α => f.parent v) cut.fields
        have yNotRoot : y ≠ r := by intro eq; subst y; have impossible := head.2 0 .root; omega
        have logical := (VirtualTree.raw_nonroot r s.tree v y yNotRoot).mpr same
        have previous : old.parent v = some y := by
          simpa [VirtualTree.fields,AuxFields.put,oldFields,away,logical] using value.symm
        have seen : v ∈ old.order := by
          by_cases member : v ∈ old.order
          · exact member
          · rw [h.view.outside v member] at previous
            cases previous
        have child : v ∈ old.children y := by rw [h.childLists y]; simp [seen,previous]
        exact ⟨y,head,List.mem_append_left _ ((later_mem E r old h x y y v
          (owner_not_tail E r old h x y y target begins head)).mpr ⟨child,away⟩)⟩
      · exact ⟨y,head,List.mem_append_right _ ((offers v).mpr ⟨picked,same⟩)⟩

end DynamicLexBFS.OrdinaryBFSSecondFrontier
