module
public import OrdinaryBFSPendingBuffer
public import OrdinaryBFSNumberingCapacity
public import OrdinaryBFSCertificateCounts
public import OrdinaryBFSGraphStep

@[expose] public section

set_option autoImplicit false

/-! BFS:14. The insertion queue's actual journals support its two row
tables and two flag maps. Count the occupied slots together with the
journals themselves and the pending-row buffer. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionQueueSpace
open OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSIndexedEmission OrdinaryBFSIndexedCandidateRows
open OrdinaryBFSPendingBuffer OrdinaryBFSNumberingCapacity OrdinaryBFSNumberingSweep
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSChildFamilyStorage OrdinaryBFSState
open OrdinaryBFSInsertionQueues
open OrdinaryBFSInsertionEntry OrdinaryBFSIndexedActiveInsertion OrdinaryBFSInsertionCost
open OrdinaryBFSInsertionLinkStorage OrdinaryBFSIndexedInsertionSuffix OrdinaryBFSMixedStep
open OrdinaryBFSInsertionResultState OrdinaryBFSCertificateCounts
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSAdjacencyStorage
variable {α : Type} [DecidableEq α]

def liveJournalSize (s : Indexed α) : Nat :=
  s.hereLog.length+s.laterLog.length+s.flagLog.length

def sparseTableSlots (s : Indexed α) : Nat :=
  s.hereLog.length+s.laterLog.length+2*s.flagLog.length

structure QueueFits (s : Indexed α) (n : Nat) : Prop where
  here : OrdinaryBFSInsertionScratchRows.Covers s.here s.hereLog
  later : OrdinaryBFSInsertionScratchRows.Covers s.later s.laterLog
  flags : OrdinaryBFSInsertionScratchFlags.Covers (flags s) s.flagLog
  combined : liveJournalSize s+sparseTableSlots s ≤ 18*n

omit [DecidableEq α] in
theorem queue_fits (s : Indexed α) (q : Queues α) (rep : Refines s q)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) : QueueFits s vertices.length := by
  have journal := journal_on_universe s q rep vertices allVertices
  simp only [journalTotal] at journal
  exact ⟨rep.hereWrites,rep.laterWrites,rep.flagWrites.covers,by
    simp only [liveJournalSize,sparseTableSlots]
    omega⟩

theorem pending_owner_space (E : α → α → Bool) (r owner : α) (old : State α) (valid : Valid E r old)
    (s : IndexedBody α) (q : Queues α) (rep : Refines s.queues q) (tree : TreeSupport r s.tree)
    (write : Nat) (done vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (numbered : Prefix (fromState old write) s.numbering done) :
    ∃ (childKeys rootKeys : List (OwnedChildLists.Address α)) (row : List α),
      DefaultOutside s.tree.children childKeys ∧ DefaultOutside s.tree.roots rootKeys ∧
      QueueFits s.queues vertices.length ∧
      read s.queues.here.table owner = some (row,row.length+2) ∧
      childKeys.length+rootKeys.length+s.numbering.indexSize+s.numbering.readSize+
        liveJournalSize s.queues+sparseTableSlots s.queues+row.length ≤ 25*vertices.length := by
  obtain ⟨childKeys,rootKeys,children,roots,links⟩ := tree_address_bound r s.tree vertices allVertices tree
  obtain ⟨forward,reverse,_⟩ := prefix_capacity E r old valid write s.numbering done vertices numbered allVertices
  obtain ⟨row,ran,_,size,_⟩ := pending_buffer s.queues q rep owner vertices allVertices
  have fits := queue_fits s.queues q rep vertices allVertices
  have journal := fits.combined
  exact ⟨childKeys,rootKeys,row,children,roots,fits,ran,by omega⟩

theorem rotated_space (s : Indexed α) (q : Queues α) (rep : Refines s q)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) :
    QueueFits s vertices.length ∧ QueueFits (rotateIndexed s) vertices.length ∧
      Closed (closeIndexed (rotateIndexed s)) := by
  have next := rotate_refines s q rep
  exact ⟨queue_fits s q rep vertices allVertices,queue_fits _ _ next vertices allVertices,
    (close_refines _ _ next).1⟩

/-- Each step of a journal clear has support in the unprocessed suffix. -/
inductive ClearStages {κ σ : Type} (erase : σ → κ → σ) (supported : σ → List κ → Prop) :
    σ → List κ → Prop where
  | stop {s} : supported s [] → ClearStages erase supported s []
  | next {s k rest} : supported s (k::rest) → ClearStages erase supported (erase s k) rest →
      ClearStages erase supported s (k::rest)

theorem row_clear_stages (s : OrdinaryBFSInsertionRowIndex.Layer α)
    (log : List (OrdinaryBFSInsertionScratchRows.Key α))
    (support : OrdinaryBFSInsertionScratchRows.Covers s log) :
    ClearStages OrdinaryBFSInsertionScratchRows.erase OrdinaryBFSInsertionScratchRows.Covers s log := by
  induction log generalizing s with
  | nil => exact .stop support
  | cons key rest ih =>
    have keeps : OrdinaryBFSInsertionScratchRows.Covers (OrdinaryBFSInsertionScratchRows.erase s key) rest := by
      intro i outside
      by_cases same : i = key
      · subst i
        exact OrdinaryBFSInsertionScratchRows.erase_self s key
      · exact OrdinaryBFSInsertionScratchRows.erase_away s i key same (support i (by simp [same,outside]))
    exact .next support (ih _ keeps)

theorem flag_clear_stages (s : OrdinaryBFSInsertionScratchFlags.Flags α) (log : List α)
    (support : OrdinaryBFSInsertionScratchFlags.Covers s log) :
    ClearStages OrdinaryBFSInsertionScratchFlags.erase OrdinaryBFSInsertionScratchFlags.Covers s log := by
  induction log generalizing s with
  | nil => exact .stop support
  | cons vertex rest ih =>
    have keeps : OrdinaryBFSInsertionScratchFlags.Covers (OrdinaryBFSInsertionScratchFlags.erase s vertex) rest := by
      intro v outside
      by_cases same : v = vertex
      · simp [OrdinaryBFSInsertionScratchFlags.erase,OrdinaryBFSInsertionScratchRows.eraseAt,same]
      · have previous := support v (by simp [same,outside])
        simpa [OrdinaryBFSInsertionScratchFlags.erase,OrdinaryBFSInsertionScratchRows.eraseAt,same] using previous
    exact .next support (ih _ keeps)

theorem close_stages (s : Indexed α) (n : Nat) (fit : QueueFits s n) :
    ClearStages OrdinaryBFSInsertionScratchRows.erase OrdinaryBFSInsertionScratchRows.Covers s.here s.hereLog ∧
    ClearStages OrdinaryBFSInsertionScratchRows.erase OrdinaryBFSInsertionScratchRows.Covers s.later s.laterLog ∧
    ClearStages OrdinaryBFSInsertionScratchFlags.erase OrdinaryBFSInsertionScratchFlags.Covers (flags s) s.flagLog ∧
    Closed (closeIndexed s) := by
  have a := OrdinaryBFSInsertionScratchRows.clear_correct s.here s.hereLog fit.here
  have b := OrdinaryBFSInsertionScratchRows.clear_correct s.later s.laterLog fit.later
  have c := OrdinaryBFSInsertionScratchFlags.clear_correct (flags s) s.flagLog fit.flags
  refine ⟨row_clear_stages s.here s.hereLog fit.here,row_clear_stages s.later s.laterLog fit.later,
    flag_clear_stages (flags s) s.flagLog fit.flags,?_⟩
  unfold closeIndexed
  rw [a,b,c]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def ReleaseFits (n : Nat) (work : Suffix α) : Prop :=
  ∃ childKeys rootKeys : List (OwnedChildLists.Address α),
    DefaultOutside work.run.body.tree.children childKeys ∧ DefaultOutside work.run.body.tree.roots rootKeys ∧
    QueueFits work.run.body.queues n ∧
    childKeys.length+rootKeys.length+work.run.body.numbering.indexSize+work.run.body.numbering.readSize+
      work.exit.ends.size+liveJournalSize work.run.body.queues+sparseTableSlots work.run.body.queues ≤ 25*n

theorem metered_release_space (E : α → α → Bool) (r x y : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (sparse : TreeSupport r c.tree)
    (succ : α → List α) (edges : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) :
    let fuel := vertices.length+1
    let cached := fromState c.view 1
    insertMetered succ r c.tree cached c.sizes c.ends x y fuel = some (.unchanged 16) ∨
      ∃ work,
        insertIndexed succ r c.tree cached c.sizes c.ends x y fuel = some (.repaired work) ∧
        insertMetered succ r c.tree cached c.sizes c.ends x y fuel = some (.repaired (releaseScratch work)) ∧
        ReleaseFits vertices.length work ∧ Closed (releaseScratch work).run.body.queues := by
  let fuel := vertices.length+1
  let cached := fromState c.view 1
  rcases insert_terminates E succ r c.view valid.view c.tree valid.linked c.sizes valid.cached c.ends
      valid.endpoints x y fuel vertices edges (fun v _ => allVertices v) (Nat.le_refl _) with
    ⟨idle,_⟩ | ⟨plain,_,w,done,ran,_,returned⟩
  · obtain ⟨checked,evaluated,matchBody⟩ := insert_indexed_refines E succ r c.view valid.view c.tree valid.linked
      cached rfl c.sizes c.ends valid.endpoints x y fuel .unchanged idle
    cases checked with
    | repaired wrong => exact False.elim matchBody
    | unchanged units =>
      have count : units = 16 := matchBody
      exact .inl (by simp [insertMetered,evaluated,finalize,count,fuel,cached])
  · obtain ⟨checked,evaluated,related⟩ := insert_indexed_refines E succ r c.view valid.view c.tree valid.linked
      cached rfl c.sizes c.ends valid.endpoints x y fuel (.repaired plain) ran
    cases checked with
    | unchanged units => exact False.elim related
    | repaired work =>
      have completed : insertMetered succ r c.tree cached c.sizes c.ends x y fuel =
          some (.repaired (releaseScratch work)) := by simp [insertMetered,evaluated,finalize]
      obtain ⟨after,executed,_,support⟩ := insert_metered_supported E succ r c.view valid.view c.tree valid.linked
        cached rfl c.sizes valid.cached c.ends valid.endpoints x y fuel edges sparse (.repaired plain) ran
      have equal := Option.some.inj (executed.symm.trans completed)
      subst after
      have sparseWork : TreeSupport r work.run.body.tree := support
      obtain ⟨children,roots,childCover,rootCover,treeCount⟩ :=
        tree_address_bound r work.run.body.tree vertices allVertices sparseWork
      obtain ⟨body,sizesMatch,last,budget,paid⟩ := related
      have queues := queue_fits _ _ body.queues vertices allVertices
      have joint := queues.combined
      obtain ⟨forward,reverse,_⟩ := indexed_prefix_capacity E r c.view valid.view w.write _ _ body
        done vertices returned.ready.written allVertices
      obtain ⟨view,linked,sized,_⟩ :=
        returned_joint_state E r c.view valid.view x y w.write plain done returned
      let result : Certificate α := ⟨returnedState r plain done,plain.body.tree,plain.sizes,plain.exit.ends⟩
      have checkedResult : ValidCertificate (Dynamic.update true E x y) r result :=
        ⟨view,linked,sized,fun _ => rfl⟩
      have boundary := boundaries_le_order _ r result checkedResult
      have doneFits := returned.ready.written.unique.length_le_of_subset (fun v _ => allVertices v)
      have ends : work.exit.ends.size ≤ vertices.length := by
        rw [last]
        exact Nat.le_trans boundary doneFits
      have closed := (release_refines work plain body sizesMatch last budget paid).reclaimed
      exact .inr ⟨work,evaluated,completed,⟨children,roots,childCover,rootCover,queues,by omega⟩,closed⟩

theorem indexed_insert_release_space (E : α → α → Bool) (r x y : α)
    (graph : GraphIndex α) (succ pred : α → List α) (stored : Stores graph E succ pred)
    (c : Certificate α) (valid : ValidCertificate E r c) (sparse : TreeSupport r c.tree)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    let edited := (edit true graph x y).1
    let rows := rowsOf edited.successor
    let m := (outgoing vertices rows).length
    let fuel := vertices.length+1
    let cached := fromState c.view 1
    TableFits edited.successor vertices.length m ∧ TableFits edited.predecessor vertices.length m ∧
      (insertMetered rows r c.tree cached c.sizes c.ends x y fuel = some (.unchanged 16) ∨
        ∃ work,
          insertIndexed rows r c.tree cached c.sizes c.ends x y fuel = some (.repaired work) ∧
          insertMetered rows r c.tree cached c.sizes c.ends x y fuel = some (.repaired (releaseScratch work)) ∧
          ReleaseFits vertices.length work ∧ Closed (releaseScratch work).run.body.queues) := by
  let G := Dynamic.update true E x y
  let edited := (edit true graph x y).1
  let S := rowsOf edited.successor
  let P := rowsOf edited.predecessor
  let m := (outgoing vertices S).length
  have actual := (edit_correct true E graph succ pred stored x y).1
  have exactRows : Stores edited G S P := by
    obtain ⟨forward,reverse⟩ := rows_exact G edited _ _ actual
    change Stores edited G (rowsOf edited.successor) (rowsOf edited.predecessor)
    rw [forward,reverse]
    exact actual
  have forwardUnique := OwnedChildMove.row_nodup _ S exactRows.forward.rows_linked
  have reverseUnique := OwnedChildMove.row_nodup _ P exactRows.reverse.rows_linked
  have balanced := (adjacency_entries G vertices S P allVertices distinct exactRows.successor exactRows.predecessor
    forwardUnique reverseUnique).2.2.2
  have backwardCount : (outgoing vertices P).length ≤ m := by rw [mirrored_size]; dsimp [m]; omega
  exact ⟨fit_table _ S exactRows.forward exactRows.forwardSupport vertices allVertices distinct _ (Nat.le_refl _),
    fit_table _ P exactRows.reverse exactRows.reverseSupport vertices allVertices distinct _ backwardCount,
    metered_release_space E r x y c valid sparse S exactRows.successor vertices allVertices⟩

end DynamicLexBFS.OrdinaryBFSInsertionQueueSpace
