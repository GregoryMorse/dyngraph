module
public import OrdinaryBFSDeletionScan
public import OrdinaryBFSDeletionVisitOrder

@[expose] public section

set_option autoImplicit false

/-! BFS:27–28. The streamed deletion prescan classifies every old
subtree vertex exactly once. Its two sets are disjoint, and their union
is the old subtree. The old parent test is what makes the union exact. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFlagPartition
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSDeletionPrescan
open OrdinaryBFSDeletionTraversal OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionVisitOrder ArxivBFSBridge
variable {α : Type} [DecidableEq α]

structure Classified (seen : List α) (s : Scan α) : Prop where
  domain : ∀ v, v ∈ seen ↔ s.monitor v = true ∨ s.unreachable v = true
  disjoint : ∀ v, s.monitor v = true → s.unreachable v = false

theorem predecessor_monitor_frame (old : State α) (top q v z : α) (s : Scan α)
    (different : v ≠ q) : (visitPred old top q s z).monitor v = s.monitor v := by
  unfold visitPred
  split
  · rfl
  · simp only
    split <;> simp [mark,different]

theorem incoming_monitor_frame (old : State α) (top q v : α) (s : Scan α) (zs : List α)
    (different : v ≠ q) : (visitIncoming old top q s zs).monitor v = s.monitor v := by
  induction zs generalizing s with
  | nil => rfl
  | cons z rest ih => rw [visitIncoming,ih,predecessor_monitor_frame old top q v z s different]

theorem incoming_keeps_monitor (old : State α) (top q v : α) (s : Scan α) (zs : List α)
    (prior : s.monitor v = true) : (visitIncoming old top q s zs).monitor v = true := by
  induction zs generalizing s with
  | nil => exact prior
  | cons z rest ih =>
    apply ih
    unfold visitPred
    split
    · exact prior
    · simp only
      split
      · exact (mark_true s.monitor q v).2 (.inl prior)
      · exact prior

theorem incoming_watches (old : State α) (top q p : α) (s : Scan α) (zs : List α)
    (present : p ∈ zs) (different : p ≠ q) (hasParent : old.parent p ≠ none)
    (watching : s.monitor p = true) (available : s.unreachable p = false) :
    (visitIncoming old top q s zs).monitor q = true := by
  induction zs generalizing s with
  | nil => simp at present
  | cons z rest ih =>
    rw [visitIncoming]
    rcases List.mem_cons.mp present with head | tail
    · subst z
      apply incoming_keeps_monitor
      simp [visitPred,different,hasParent,watching,available,mark]
    · apply ih _ tail
      · rwa [predecessor_monitor_frame old top q p z s different]
      · rw [←(incoming_log old top q s [z]).1] at available
        exact available

theorem visit_monitor_eq (old : State α) (y : α) (pred : α → List α) (s : Scan α)
    (pair : α × α) :
    (visit old y pred s pair).monitor = (visitIncoming old y pair.2 s (pred pair.2)).monitor := by
  simp only [visit]
  split <;> rfl

theorem visit_flag_frame (old : State α) (y : α) (pred : α → List α) (s : Scan α)
    (pair : α × α) (v : α) (different : v ≠ pair.2) :
    (visit old y pred s pair).unreachable v = s.unreachable v := by
  have frames := (incoming_log old y pair.2 s (pred pair.2)).1
  simp only [visit]
  split <;> simp [mark,different,frames]

theorem parent_watches (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (treeEdge : old.parent y = some x) (p q : α) (parent : old.parent q = some p)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (s : Scan α) (seen : List α) (classified : Classified seen s)
    (sound : MonitorSound (Dynamic.update false E x y) r old.parent y s)
    (ready : (visitIncoming old y q s (pred q)).monitor p = true) :
    (visitIncoming old y q s (pred q)).monitor q = true := by
  have qNotRoot : q ≠ r := by
    intro eq
    rw [eq,valid.view.root_parent] at parent
    cases parent
  have yNotRoot : y ≠ r := by
    intro eq
    rw [eq,valid.view.root_parent] at treeEdge
    cases treeEdge
  obtain ⟨pMem,earlier⟩ := earlier_parent E r old valid q p
    (parent_member E r old valid p q parent) qNotRoot parent
  have different : p ≠ q := by
    intro same
    rw [same] at earlier
    omega
  have prior : s.monitor p = true := by
    rwa [incoming_monitor_frame old y q p s (pred q) different] at ready
  have marked := sound p prior
  have pNotRoot : p ≠ r := fun eq => root_outside E r y old valid yNotRoot (eq ▸ marked.1)
  obtain ⟨a,_,_,pHasParent,_⟩ := valid.view.parents p pMem pNotRoot
  have stays : ¬ (p = x ∧ q = y) := by
    intro gone
    exact deleted_parent_outside E r old valid x y treeEdge (gone.1 ▸ marked.1)
  have oldArc := edge_of_parent E r old valid q p parent
  have arc := (ArxivBFSNonTreeDeletion.delete_edge_preserved E x y p q stays).trans oldArc
  exact incoming_watches old y q p s (pred q) ((rows q p).2 arc) different
    (by simp [pHasParent]) prior (classified.disjoint p prior)

theorem visit_partition (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (treeEdge : old.parent y = some x) (pred : α → List α)
    (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (s : Scan α) (seen : List α) (pair : α × α) (fresh : pair.2 ∉ seen)
    (parent : old.parent pair.2 = some pair.1) (classified : Classified seen s)
    (sound : MonitorSound (Dynamic.update false E x y) r old.parent y s) :
    Classified (seen ++ [pair.2]) (visit old y pred s pair) := by
  let ready := visitIncoming old y pair.2 s (pred pair.2)
  have frame := visit_monitor_eq old y pred s pair
  have flagBefore : s.unreachable pair.2 = false := by
    cases h : s.unreachable pair.2 with
    | false => rfl
    | true => exact (fresh ((classified.domain pair.2).2 (.inr h))).elim
  have flagReady : ready.unreachable pair.2 = false := by
    rw [(incoming_log old y pair.2 s (pred pair.2)).1]
    exact flagBefore
  have here : ((visit old y pred s pair).monitor pair.2,
      (visit old y pred s pair).unreachable pair.2) =
      (ready.monitor pair.2, !ready.monitor pair.2) := by
    simp only [frame]
    cases target : ready.monitor pair.2 with
    | true =>
      have noLog : (!ready.monitor pair.1 && !ready.monitor pair.2) = false := by simp [target]
      simp only [visit]
      change (true,(if !ready.monitor pair.1 && !ready.monitor pair.2 then
        {ready with unreachable := mark ready.unreachable pair.2
                    reverseLog := pair.2 :: ready.reverseLog} else ready).unreachable pair.2) = (true,false)
      simp [noLog,flagReady]
    | false =>
      have owner : ready.monitor pair.1 = false := by
        cases checked : ready.monitor pair.1 with
        | false => rfl
        | true =>
          have yes : ready.monitor pair.2 = true :=
            parent_watches E r x y old valid treeEdge pair.1 pair.2 parent pred rows s seen classified sound checked
          rw [yes] at target
          cases target
      have doLog : (!ready.monitor pair.1 && !ready.monitor pair.2) = true := by simp [owner,target]
      simp only [visit]
      change (false,(if !ready.monitor pair.1 && !ready.monitor pair.2 then
        {ready with unreachable := mark ready.unreachable pair.2
                    reverseLog := pair.2 :: ready.reverseLog} else ready).unreachable pair.2) = (false,true)
      simp [doLog,mark]
  have other (v : α) (different : v ≠ pair.2) :
      (visit old y pred s pair).monitor v = s.monitor v ∧
      (visit old y pred s pair).unreachable v = s.unreachable v := by
    exact ⟨(congrFun frame v).trans (incoming_monitor_frame old y pair.2 v s (pred pair.2) different),
      visit_flag_frame old y pred s pair v different⟩
  refine ⟨?_,?_⟩
  · intro v
    by_cases same : v = pair.2
    · subst v
      have m := congrArg Prod.fst here
      have f := congrArg Prod.snd here
      change (visit old y pred s pair).monitor pair.2 = ready.monitor pair.2 at m
      change (visit old y pred s pair).unreachable pair.2 = !ready.monitor pair.2 at f
      rw [m,f]
      cases ready.monitor pair.2 <;> simp
    · have preserved := other v same
      simpa [same,preserved.1,preserved.2] using classified.domain v
  · intro v watched
    by_cases same : v = pair.2
    · subst v
      have m := congrArg Prod.fst here
      have f := congrArg Prod.snd here
      change (visit old y pred s pair).monitor pair.2 = ready.monitor pair.2 at m
      change (visit old y pred s pair).unreachable pair.2 = !ready.monitor pair.2 at f
      rw [f,←m,watched]
      rfl
    · have preserved := other v same
      rw [preserved.2]
      exact classified.disjoint v (preserved.1.symm ▸ watched)

theorem run_partition (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (treeEdge : old.parent y = some x) (pred : α → List α)
    (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (s : Scan α) (seen : List α) (visits : List (α × α))
    (distinct : (seen ++ visits.map Prod.snd).Nodup)
    (inside : ∀ w ∈ visits, Below old.parent y w.2)
    (parents : ∀ w ∈ visits, old.parent w.2 = some w.1)
    (classified : Classified seen s)
    (sound : MonitorSound (Dynamic.update false E x y) r old.parent y s) :
    Classified (seen ++ visits.map Prod.snd) (run old y pred s visits) := by
  induction visits generalizing s seen with
  | nil => simpa [run] using classified
  | cons pair rest ih =>
    have fresh : pair.2 ∉ seen := fun here =>
      (List.nodup_append.mp distinct).2.2 pair.2 here pair.2 (by simp) rfl
    have after := visit_partition E r x y old valid treeEdge pred rows s seen pair fresh
      (parents pair (by simp)) classified sound
    have watching : MonitorSound (Dynamic.update false E x y) r old.parent y (visit old y pred s pair) := by
      intro v watched
      rw [visit_monitor_eq] at watched
      exact incoming_monitor E r x y old valid pair.2 s (inside pair (by simp)) (pred pair.2)
        (fun z edge => (rows pair.2 z).1 edge) sound v watched
    have unique : ((seen ++ [pair.2]) ++ rest.map Prod.snd).Nodup := by
      simpa [List.append_assoc] using distinct
    simpa [List.append_assoc,run] using ih _ _ unique
      (fun w mem => inside w (List.mem_cons_of_mem pair mem))
      (fun w mem => parents w (List.mem_cons_of_mem pair mem)) after watching

theorem linked_scan_partition (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (treeEdge : old.parent y = some x) (pred : α → List α)
    (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (out : Scan α) (returned : linkedScan old r tree sizes x y pred = some out) :
    (∀ v, Below old.parent y v ↔ out.monitor v = true ∨ out.unreachable v = true) ∧
    (∀ v, out.monitor v = true → out.unreachable v = false) := by
  obtain ⟨visits,walked,coverage⟩ := linked_subtree_walk E r old valid tree linked sizes counts x y treeEdge
  have unique := linked_visits_unique E r old valid tree linked sizes counts x y visits walked
  have plain := (linked_walk_eq r old tree linked sizes counts x y old.order.length).symm.trans walked
  have parents (pair : α × α) (seen : pair ∈ visits) : old.parent pair.2 = some pair.1 := by
    obtain ⟨p,v⟩ := pair
    refine walk_visit_parent old.children old.parent (children_exact E r old valid) _ _ _ plain
      (fun a b first => ?_) p v seen
    cases List.mem_singleton.mp first
    exact treeEdge
  have classified := run_partition E r x y old valid treeEdge pred rows empty [] visits
    (by simpa using unique)
    (fun pair seen => (coverage pair.2).1 ⟨pair.1,by cases pair; exact seen⟩) parents
    ⟨by simp [empty],by simp [empty]⟩ (by intro v h; simp [empty] at h)
  simp only [linked_scan_trace,walked,Option.map_some,Option.some.injEq] at returned
  subst out
  refine ⟨?_,classified.disjoint⟩
  intro v
  have visited : v ∈ visits.map Prod.snd ↔ ∃ a, (a,v) ∈ visits := by
    constructor
    · intro seen
      obtain ⟨⟨p,w⟩,mem,eq⟩ := List.mem_map.mp seen
      change w = v at eq
      subst w
      exact ⟨p,mem⟩
    · rintro ⟨p,mem⟩
      exact List.mem_map.mpr ⟨(p,v),mem,rfl⟩
  exact (coverage v).symm.trans (visited.symm.trans (by simpa using classified.domain v))

end DynamicLexBFS.OrdinaryBFSDeletionFlagPartition
