module
public import OrdinaryBFSPreTailLoop

@[expose] public section

set_option autoImplicit false

/-! BFS:21–24. Execute the initial parent sweep through the changed
tail for any position of the tail in its old layer. Even after the
unchanged parents have been skipped, the guard excludes the offered
head from the produced prefix and the existing row of the tail. -/
namespace DynamicLexBFS.OrdinaryBFSInitialTailRun
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionWindow OrdinaryBFSParentEntry
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent
open OrdinaryBFSPreTail OrdinaryBFSPreTailLoop OrdinaryBFSInsertionQueues OrdinaryBFSInitialParent
variable {α : Type} [DecidableEq α]

theorem tail_row_distinct (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α)
    (h : Valid E r old) (x y : α) (target : Nat) (w : Window) (done : List α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (unique : done.Nodup)
    (cut : CoveredAt old (old.level x) (old.order.idxOf x) done) : (done ++ (old.children x ++ [y])).Nodup := by
  obtain ⟨lx,tail,_,head⟩ := ArxivBFSInsertionGuard.started_level (guardState old) x y target begins
  have tailMem : x ∈ old.order := by by_cases mem : x ∈ old.order <;> simp [guardState,mem] at tail ⊢
  have dx : old.level x = lx := by simpa [guardState,tailMem] using tail
  have notEarlier : y ∉ done := by
    intro member
    obtain ⟨oldHead,low | ⟨p,parent,depth,earlier⟩⟩ := (cut y).mp member
    · rcases head with new | ⟨d,oldDepth,bound⟩
      · simp [guardState,oldHead] at new
      · have value : old.level y = d := by simpa [guardState,oldHead] using oldDepth
        omega
    · have notRoot : y ≠ r := by intro eq; rw [eq,h.view.root_level] at depth; omega
      have pMem := (earlier_parent E r old h y p oldHead notRoot parent).1
      have pIndex : (guardState old).index p = some (old.order.idxOf p) := by simp [guardState,h.index p,pMem]
      have tailIndex : (guardState old).index x = some (old.order.idxOf x) := by simp [guardState,h.index x,tailMem]
      have targetLevel : (guardState old).level y = some (lx+1) := by simp [guardState,oldHead,depth,dx]
      have selected : (guardState old).parent y = some p := parent
      have notBetter : ¬old.order.idxOf x < old.order.idxOf p := by omega
      simp [ArxivBFSInsertionGuard.start,tail,targetLevel,selected,pIndex,tailIndex,notBetter] at begins
  have oldAndOffer := (List.nodup_append.mp (initially_distinct E r old h x y target w begins read)).2.1
  have outside := (cut_step E r old h (old.level x) x done tailMem rfl cut).1
  refine List.nodup_append.mpr ⟨unique,oldAndOffer,?_⟩
  intro v visited q inRow eq
  subst q
  rcases List.mem_append.mp inRow with child | offered
  · exact outside v child visited
  · have single : v = y := by simpa using offered
    exact notEarlier (single ▸ visited)

theorem run_through_tail (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (h : Valid E r old) (tree : VirtualTree.State α)
    (physical : VirtualTree.Model r tree) (presence : ∀ v, tree.present v = true ↔ v ∈ old.order)
    (sizes : α → Nat) (rows : ∀ p, ChildRow r tree p (old.children p)) (counts : ∀ p, sizes p = (old.children p).length)
    (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) :
    let start := startBody old tree w.write x y
    let i := w.first-1
    let fuel := old.order.idxOf x-i
    ∃ lead moved done, runRange succ r (old.level x) sizes fuel i start = some lead ∧
      lead.body.state.numbering.read (old.order.idxOf x+1) = some x ∧
      runLiveParent succ r x target lead.body.state (sizes x) = some moved ∧
      Ready r (fromState old w.write) (done ++ (old.children x ++ [y])) moved.body.state ∧
      lead.body.childVisits = 0 ∧ lead.body.adjacencyVisits = 0 ∧ lead.body.treeUnits = 0 ∧ lead.linkReads ≤ fuel ∧
      moved.body.childVisits = sizes x+1 ∧ moved.linkReads = sizes x+1 := by
  obtain ⟨lead,done,ran,ready,cut,unchanged,readTail,children,arcs,units,credit⟩ :=
    run_to_tail E succ r old h tree physical presence sizes rows counts x y target w begins read
  let s := lead.body.state
  obtain ⟨lx,known,_,_⟩ := ArxivBFSInsertionGuard.started_level (guardState old) x y target begins
  have tailMem : x ∈ old.order := by by_cases mem : x ∈ old.order <;> simp [guardState,mem] at known ⊢
  have active : x ∈ done := (cut x).mpr ⟨tailMem,Or.inl (Nat.le_refl _)⟩
  have liveRow : ChildRow r s.tree x (old.children x) := by rw [show s.tree = tree from unchanged.tree]; exact rows x
  have queue : s.queues.here x = some [y] := by
    rw [show s.queues = OrdinaryBFSInsertionQueues.start x y from unchanged.queues]
    simp [OrdinaryBFSInsertionQueues.start,setRow]
  have items : bucket s.queues.here x = [y] := by simp [bucket,queue]
  have distinct : (done ++ (old.children x ++ bucket s.queues.here x)).Nodup := by
    rw [items]
    exact tail_row_distinct E r old h x y target w done begins read ready.written.unique cut
  have slow : ¬fast s x (old.children x) := by intro quick; have absent := quick.1; rw [queue] at absent; cases absent
  obtain ⟨moved,body,next,_,links,_,visits⟩ := live_correct succ r (fromState old w.write) done s x target
    (old.children x) (sizes x) ready active liveRow (counts x) distinct (fun quick => False.elim (slow quick))
  refine ⟨lead,moved,done,ran,readTail,body,by simpa only [items] using next,children,arcs,units,credit,?_,?_⟩
  · simpa [items,counts x] using (visits slow).1
  · simpa [slow,guardReads,queue,counts x] using links

end DynamicLexBFS.OrdinaryBFSInitialTailRun
