module
public import OrdinaryBFSDeletionLinkedScan
public import OrdinaryBFSDeletionAncestor

@[expose] public section

set_option autoImplicit false

/-! BFS:27–29 and S06.deletion. Execute the predecessor tests for every
linked subtree visit, including the sticky monitor set and the backwards
cleanup log. The candidate table comes from these same predecessor visits. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionScan
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSDeletionPrescan
open OrdinaryBFSDeletionTraversal OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionAncestor
open OrdinaryBFSDeletionCandidateTable
open ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

structure Scan (α : Type) where
  candidates : α → List α
  monitor : α → Bool
  unreachable : α → Bool
  reverseLog : List α

def empty : Scan α := ⟨fun _ => [],fun _ => false,fun _ => false,[]⟩

def mark (set : α → Bool) (v : α) : α → Bool :=
  fun q => if q = v then true else set q

def visitPred (old : State α) (top q : α) (s : Scan α) (z : α) : Scan α :=
  if z = q ∨ old.parent z = none then s else
    let watched := !(ancestor old.parent top old.order.length z).1 ||
      (s.monitor z && !s.unreachable z)
    {s with candidates := addCandidate s.candidates z q
            monitor := if watched then mark s.monitor q else s.monitor}

def visitIncoming (old : State α) (top q : α) : Scan α → List α → Scan α
  | s, [] => s
  | s, z::zs => visitIncoming old top q (visitPred old top q s z) zs

def visit (old : State α) (top : α) (pred : α → List α) (s : Scan α)
    (pair : α × α) : Scan α :=
  let ready := visitIncoming old top pair.2 s (pred pair.2)
  if !ready.monitor pair.1 && !ready.monitor pair.2 then
    {ready with unreachable := mark ready.unreachable pair.2
                reverseLog := pair.2 :: ready.reverseLog}
  else ready

def run (old : State α) (top : α) (pred : α → List α) : Scan α → List (α × α) → Scan α
  | s, [] => s
  | s, pair::rest => run old top pred (visit old top pred s pair) rest

def runLayers (children : α → List α) (old : State α) (top : α) (pred : α → List α) :
    Nat → Scan α → List (α × α) → Option (Scan α)
  | _, s, [] => some s
  | 0, _, _::_ => none
  | fuel+1, s, pair::rest =>
    runLayers children old top pred fuel (run old top pred s (pair::rest)) (next children (pair::rest))

def linkedScan (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (x y : α) (pred : α → List α) : Option (Scan α) :=
  runLayers (fun owner => (readRow r tree sizes owner).getD []) old y pred old.order.length empty [(x,y)]

theorem run_append (old : State α) (top : α) (pred : α → List α)
    (s : Scan α) (first rest : List (α × α)) :
    run old top pred s (first ++ rest) = run old top pred (run old top pred s first) rest := by
  induction first generalizing s with
  | nil => rfl
  | cons pair first ih => exact ih (visit old top pred s pair)

theorem run_layers_eq (children : α → List α) (old : State α) (top : α) (pred : α → List α)
    (fuel : Nat) (s : Scan α) (layer : List (α × α)) :
    runLayers children old top pred fuel s layer = (walk children fuel layer).map (run old top pred s) := by
  induction fuel generalizing s layer with
  | zero => cases layer <;> rfl
  | succ fuel ih =>
    cases layer with
    | nil => rfl
    | cons pair rest =>
      simp only [runLayers,walk,ih]
      cases after : walk children fuel (next children (pair::rest)) with
      | none => rfl
      | some visits =>
        simpa only [Option.map_some] using
          congrArg some ((run_append old top pred s (pair::rest) visits).symm)

theorem linked_scan_trace (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (x y : α) (pred : α → List α) :
    linkedScan old r tree sizes x y pred =
      (linkedWalk r tree sizes x y old.order.length).map (run old y pred empty) :=
  run_layers_eq _ old y pred old.order.length empty [(x,y)]

theorem mark_true (set : α → Bool) (v w : α) :
    mark set v w = true ↔ set w = true ∨ w = v := by
  by_cases same : w = v <;> simp [mark,same]

theorem incoming_candidates (old : State α) (top q : α) (s : Scan α) (zs : List α) :
    (visitIncoming old top q s zs).candidates = scanIncoming old q s.candidates zs := by
  induction zs generalizing s with
  | nil => rfl
  | cons z zs ih =>
    rw [visitIncoming,ih,scanIncoming]
    by_cases rejected : z = q ∨ old.parent z = none <;> simp [visitPred,scanPred,rejected]

theorem candidates_exact (old : State α) (top : α) (pred : α → List α)
    (s : Scan α) (visits : List (α × α)) :
    (run old top pred s visits).candidates =
      collectCandidates old pred s.candidates (visits.map Prod.snd) := by
  induction visits generalizing s with
  | nil => rfl
  | cons pair visits ih =>
    rw [run,ih,List.map_cons,collectCandidates]
    simp only [visit]
    split <;> rw [incoming_candidates]

def MonitorSound (E : α → α → Bool) (r : α) (parent : α → Option α) (top : α)
    (s : Scan α) : Prop :=
  ∀ v, s.monitor v = true → Below parent top v ∧ Reachable E r v

theorem predecessor_monitor (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (q z : α) (s : Scan α) (inside : Below old.parent y q)
    (arc : Dynamic.update false E x y z q = true)
    (sound : MonitorSound (Dynamic.update false E x y) r old.parent y s) :
    MonitorSound (Dynamic.update false E x y) r old.parent y (visitPred old y q s z) := by
  by_cases rejected : z = q ∨ old.parent z = none
  · simpa [visitPred,rejected] using sound
  · let watched := !(ancestor old.parent y old.order.length z).1 ||
        (s.monitor z && !s.unreachable z)
    by_cases watch : watched = true
    · have reachZ : Reachable (Dynamic.update false E x y) r z := by
        cases test : (ancestor old.parent y old.order.length z).1 with
        | false =>
          have notInside : ¬ Below old.parent y z := by
            intro below
            have yes := (ancestor_exact E r old valid y z).mpr below
            rw [yes] at test
            cases test
          have inOld : z ∈ old.order := by
            cases parent : old.parent z with
            | none => exact (rejected (Or.inr parent)).elim
            | some p => exact parent_member E r old valid p z parent
          exact Metric.walk_reachable _ r (outside_shortest E r x y z old valid inOld notInside).1
        | true =>
          cases monitor : s.monitor z with
          | false => simp [watched,test,monitor] at watch
          | true => exact (sound z monitor).2
      intro v marked
      have either : s.monitor v = true ∨ v = q := (mark_true s.monitor q v).mp (by
        simpa [visitPred,rejected,show (!(ancestor old.parent y old.order.length z).1 ||
          (s.monitor z && !s.unreachable z)) = true from watch] using marked)
      rcases either with prior | rfl
      · exact sound v prior
      · exact ⟨inside,.step reachZ arc⟩
    · intro v marked
      apply sound v
      simpa [visitPred,rejected,show
        ¬ (!(ancestor old.parent y old.order.length z).1 ||
          (s.monitor z && !s.unreachable z)) = true from watch] using marked

theorem incoming_monitor (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (q : α) (s : Scan α) (inside : Below old.parent y q)
    (zs : List α) (arcs : ∀ z ∈ zs, Dynamic.update false E x y z q = true)
    (sound : MonitorSound (Dynamic.update false E x y) r old.parent y s) :
    MonitorSound (Dynamic.update false E x y) r old.parent y (visitIncoming old y q s zs) := by
  induction zs generalizing s with
  | nil => exact sound
  | cons z zs ih =>
    rw [visitIncoming]
    exact ih _ (fun v mem => arcs v (List.mem_cons_of_mem z mem))
      (predecessor_monitor E r x y old valid q z s inside (arcs z (by simp)) sound)

def LogExact (s : Scan α) : Prop := ∀ q, s.unreachable q = true ↔ q ∈ s.reverseLog

theorem incoming_log (old : State α) (top q : α) (s : Scan α) (zs : List α) :
    (visitIncoming old top q s zs).unreachable = s.unreachable ∧
      (visitIncoming old top q s zs).reverseLog = s.reverseLog := by
  induction zs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih =>
    rw [visitIncoming]
    obtain ⟨flags,ordered⟩ := ih (visitPred old top q s z)
    rw [flags,ordered]
    by_cases rejected : z = q ∨ old.parent z = none <;> simp [visitPred,rejected]

theorem visit_log (old : State α) (y : α) (pred : α → List α) (s : Scan α)
    (pair : α × α) (exactLog : LogExact s) : LogExact (visit old y pred s pair) := by
  obtain ⟨flags,ordered⟩ := incoming_log old y pair.2 s (pred pair.2)
  intro q
  simp only [visit]
  split
  · rw [mark_true,flags,ordered,exactLog q,List.mem_cons,or_comm]
  · rw [flags,ordered]
    exact exactLog q

theorem visit_keeps_flag (old : State α) (y : α) (pred : α → List α) (s : Scan α)
    (pair : α × α) (q : α) (marked : s.unreachable q = true) :
    (visit old y pred s pair).unreachable q = true := by
  have flags := (incoming_log old y pair.2 s (pred pair.2)).1
  simp only [visit]
  split
  · exact (mark_true _ _ _).mpr (Or.inl (flags.symm ▸ marked))
  · exact flags.symm ▸ marked

theorem run_keeps_flag (old : State α) (y : α) (pred : α → List α) (s : Scan α)
    (visits : List (α × α)) (q : α) (marked : s.unreachable q = true) :
    (run old y pred s visits).unreachable q = true := by
  induction visits generalizing s with
  | nil => exact marked
  | cons pair visits ih => exact ih _ (visit_keeps_flag old y pred s pair q marked)

theorem unflagged_visit (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (treeEdge : old.parent y = some x) (pred : α → List α) (s : Scan α) (pair : α × α)
    (oldParent : old.parent pair.2 = some pair.1)
    (sound : MonitorSound (Dynamic.update false E x y) r old.parent y
      (visitIncoming old y pair.2 s (pred pair.2)))
    (unflagged : (visit old y pred s pair).unreachable pair.2 = false) :
    Reachable (Dynamic.update false E x y) r pair.2 := by
  let ready := visitIncoming old y pair.2 s (pred pair.2)
  by_cases qMarked : ready.monitor pair.2 = true
  · exact (sound pair.2 qMarked).2
  · by_cases ownerMarked : ready.monitor pair.1 = true
    · have parentReached := sound pair.1 ownerMarked
      have stays : ¬ (pair.1 = x ∧ pair.2 = y) := by
        intro gone
        exact deleted_parent_outside E r old valid x y treeEdge (gone.1 ▸ parentReached.1)
      have parentArc := edge_of_parent E r old valid pair.2 pair.1 oldParent
      have retained := ArxivBFSNonTreeDeletion.delete_edge_preserved E x y pair.1 pair.2 stays
      exact .step parentReached.2 (retained.trans parentArc)
    · have qFalse : ready.monitor pair.2 = false := by
        cases check : ready.monitor pair.2 <;> simp_all
      have ownerFalse : ready.monitor pair.1 = false := by
        cases check : ready.monitor pair.1 <;> simp_all
      have marked : (visit old y pred s pair).unreachable pair.2 = true := by
        simp only [visit]
        change ((if !ready.monitor pair.1 && !ready.monitor pair.2 then
          {ready with unreachable := mark ready.unreachable pair.2
                      reverseLog := pair.2 :: ready.reverseLog} else ready).unreachable pair.2 = true)
        simp [qFalse,ownerFalse,mark]
      rw [marked] at unflagged
      cases unflagged

theorem run_flags (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (s : Scan α) (visits : List (α × α)) (inside : ∀ w ∈ visits, Below old.parent y w.2)
    (sound : MonitorSound (Dynamic.update false E x y) r old.parent y s) (exactLog : LogExact s) :
    let out := run old y pred s visits
    MonitorSound (Dynamic.update false E x y) r old.parent y out ∧ LogExact out := by
  induction visits generalizing s with
  | nil => exact ⟨sound,exactLog⟩
  | cons pair rest ih =>
    have ready := incoming_monitor E r x y old valid pair.2 s (inside pair (by simp)) (pred pair.2)
      (fun z seen => (rows pair.2 z).mp seen) sound
    have after : MonitorSound (Dynamic.update false E x y) r old.parent y (visit old y pred s pair) := by
      intro w watched
      apply ready w
      simp only [visit] at watched
      split at watched <;> exact watched
    exact ih _ (fun w seen => inside w (List.mem_cons_of_mem pair seen)) after
      (visit_log old y pred s pair exactLog)

theorem run_unflagged (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (treeEdge : old.parent y = some x)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (s : Scan α) (visits : List (α × α)) (inside : ∀ w ∈ visits, Below old.parent y w.2)
    (parents : ∀ w ∈ visits, old.parent w.2 = some w.1)
    (sound : MonitorSound (Dynamic.update false E x y) r old.parent y s) :
    ∀ pair ∈ visits, (run old y pred s visits).unreachable pair.2 = false →
      Reachable (Dynamic.update false E x y) r pair.2 := by
  induction visits generalizing s with
  | nil => simp
  | cons pair rest ih =>
    have ready := incoming_monitor E r x y old valid pair.2 s (inside pair (by simp)) (pred pair.2)
      (fun z seen => (rows pair.2 z).mp seen) sound
    intro w seen absent
    rcases List.mem_cons.mp seen with same | later
    · subst w
      apply unflagged_visit E r x y old valid treeEdge pred s pair (parents pair (by simp)) ready
      cases ownFlag : (visit old y pred s pair).unreachable pair.2 with
      | false => rfl
      | true =>
        have preserved := run_keeps_flag old y pred (visit old y pred s pair) rest pair.2 ownFlag
        change (run old y pred (visit old y pred s pair) rest).unreachable pair.2 = false at absent
        rw [preserved] at absent
        cases absent
    · have after : MonitorSound (Dynamic.update false E x y) r old.parent y (visit old y pred s pair) := by
        intro v watched
        apply ready v
        simp only [visit] at watched
        split at watched <;> exact watched
      exact ih _ (fun v member => inside v (List.mem_cons_of_mem pair member))
        (fun v member => parents v (List.mem_cons_of_mem pair member)) after w later absent

theorem linked_scan_correct (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (treeEdge : old.parent y = some x) (pred : α → List α)
    (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true) :
    ∃ out, linkedScan old r tree sizes x y pred = some out ∧
      (∀ a b, b ∈ out.candidates a ↔
        Below old.parent y b ∧ a ∈ pred b ∧ a ≠ b ∧ old.parent a ≠ none) ∧
      MonitorSound (Dynamic.update false E x y) r old.parent y out ∧ LogExact out ∧
      (∀ v, Below old.parent y v → out.unreachable v = false →
        Reachable (Dynamic.update false E x y) r v) := by
  obtain ⟨visits,walked,coverage⟩ :=
    linked_subtree_walk E r old valid tree linked sizes counts x y treeEdge
  let out := run old y pred empty visits
  have inside (pair : α × α) (seen : pair ∈ visits) : Below old.parent y pair.2 :=
    (coverage pair.2).mp ⟨pair.1,by cases pair; exact seen⟩
  have emptySound : MonitorSound (Dynamic.update false E x y) r old.parent y empty := by
    intro v h
    simp [empty] at h
  have flags := run_flags E r x y old valid pred rows empty visits inside emptySound (by intro q; simp [empty])
  have plain := (linked_walk_eq r old tree linked sizes counts x y old.order.length).symm.trans walked
  have parents (pair : α × α) (seen : pair ∈ visits) : old.parent pair.2 = some pair.1 := by
    obtain ⟨p,v⟩ := pair
    refine walk_visit_parent old.children old.parent (children_exact E r old valid) _ _ _ plain
      (fun a b first => ?_) p v seen
    cases List.mem_singleton.mp first
    exact treeEdge
  refine ⟨out,by simp [linked_scan_trace,walked,out],?_,flags.1,flags.2,?_⟩
  · intro a b
    change b ∈ (run old y pred empty visits).candidates a ↔ _
    rw [candidates_exact,collectCandidates_mem]
    have visitEquiv : b ∈ visits.map Prod.snd ↔ Below old.parent y b := by
      rw [←coverage b]
      constructor
      · intro bMem
        obtain ⟨⟨p,v⟩,seen,heq⟩ := List.mem_map.mp bMem
        change v = b at heq
        subst v
        exact ⟨p,seen⟩
      · rintro ⟨p,seen⟩
        exact List.mem_map.mpr ⟨(p,b),seen,rfl⟩
    simp [empty,visitEquiv]
  · intro v inSubtree absent
    obtain ⟨p,seen⟩ := (coverage v).mpr inSubtree
    exact run_unflagged E r x y old valid treeEdge pred rows empty visits inside parents emptySound (p,v) seen absent

end DynamicLexBFS.OrdinaryBFSDeletionScan
