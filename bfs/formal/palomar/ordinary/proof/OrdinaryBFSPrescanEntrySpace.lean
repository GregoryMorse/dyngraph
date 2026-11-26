module
public import OrdinaryBFSDeletionRepairSpace

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Every candidate-table state during
an actual incoming-row loop supports only arcs of the edited graph. -/
namespace DynamicLexBFS.OrdinaryBFSPrescanEntrySpace
open OrdinaryBFSState OrdinaryBFSAdjacencyEdit OrdinaryBFSAdjacencyStorage OrdinaryBFSGraphEdit
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSCandidateStorage OrdinaryBFSIndexedIncoming
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionCandidateTable OrdinaryBFSOwnedLinkFrame
open OrdinaryBFSIndexedPrescan
variable {α : Type} [DecidableEq α]

structure CandidateState (G : α → α → Bool) (s : Buffer α) (rows : α → List α) : Prop where
  represented : Represents s.table rows
  sparse : MemberSupport s.table.links rows
  sound : ∀ p v, v ∈ rows p → G p v = true

omit [DecidableEq α] in
theorem candidate_fits (G : α → α → Bool) (s : Buffer α) (rows : α → List α)
    (state : CandidateState G s rows) (succ : α → List α)
    (exactRows : ∀ p v, v ∈ succ p ↔ G p v = true) (vertices : List α)
    (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    TableFits s.table vertices.length (outgoing vertices succ).length := by
  have present : outgoing vertices rows ⊆ outgoing vertices succ := by
    rintro ⟨p,v⟩ found
    obtain ⟨owner,member,w,listed,equal⟩ :=
      (slot_member (fun a b => (a,b)) vertices rows (p,v)).mp found
    cases equal
    exact (out_member G vertices succ exactRows _ _).mpr ⟨member,state.sound _ _ listed⟩
  have unique := slots_nodup (fun p v => (p,v)) rows (fun _ _ _ _ eq => Prod.mk.inj eq)
    (OwnedChildMove.row_nodup _ rows state.represented.rows_linked) vertices distinct
  exact fit_table s.table rows state.represented state.sparse vertices allVertices distinct _
    (unique.length_le_of_subset present)

theorem predecessor_state (old : State α) (top q : α) (G : α → α → Bool) (s : Buffer α)
    (rows : α → List α) (before : CandidateState G s rows) (p : α) (edge : G p q = true) :
    let out := (predecessor old old.order.length top q s p).1
    CandidateState G out (visitPred old top q (project s rows) p).candidates ∧ out.reverseLog = s.reverseLog := by
  by_cases skip : p = q ∨ old.parent p = none
  · simpa [predecessor,visitPred,skip,project] using And.intro before (rfl : s.reverseLog = s.reverseLog)
  · have model := (predecessor_refines old old.order.length top q s p rows before.represented rfl).1
    have sparse := add_supported s.table rows p q before.represented before.sparse
    refine ⟨⟨model,?_,?_⟩,?_⟩
    · simpa [predecessor,visitPred,skip,project] using sparse
    · intro owner v found
      have unique := OwnedChildMove.row_nodup _ rows before.represented.rows_linked
      have mem : v ∈ editRows true rows p q owner := by simpa [visitPred,skip,editRows,project] using found
      rw [row_membership true rows p q owner v unique] at mem
      by_cases same : owner=p ∧ v=q
      · obtain ⟨rfl,rfl⟩ := same
        exact edge
      · exact before.sound owner v (by simpa only [ite_eq_right same] using mem)
    · simp [predecessor,skip]

inductive IncomingFits (old : State α) (top q : α) (n m : Nat) : Buffer α → List α → Prop where
  | stop {s} : TableFits s.table n m → IncomingFits old top q n m s []
  | visit {s p rest}
      (current : TableFits s.table n m)
      (tail : IncomingFits old top q n m (predecessor old old.order.length top q s p).1 rest) :
      IncomingFits old top q n m s (p::rest)

theorem incoming_fits (old : State α) (top q : α) (G : α → α → Bool) (s : Buffer α)
    (predRow : List α) (edges : ∀ p ∈ predRow, G p q = true) (rows : α → List α)
    (before : CandidateState G s rows) (succ : α → List α)
    (exactRows : ∀ p v, v ∈ succ p ↔ G p v = true) (vertices : List α)
    (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    let out := (incoming old old.order.length top q s predRow).1
    IncomingFits old top q vertices.length (outgoing vertices succ).length s predRow ∧
      CandidateState G out (visitIncoming old top q (project s rows) predRow).candidates ∧
      out.reverseLog = s.reverseLog := by
  induction predRow generalizing s rows with
  | nil => exact ⟨.stop (candidate_fits G s rows before succ exactRows vertices allVertices distinct),before,rfl⟩
  | cons p rest ih =>
    let first := (predecessor old old.order.length top q s p).1
    let logical := visitPred old top q (project s rows) p
    obtain ⟨state,unchanged⟩ := predecessor_state old top q G s rows before p (edges p (by simp))
    have projection := (predecessor_refines old old.order.length top q s p rows before.represented rfl).2.1
    obtain ⟨tail,ret,log⟩ := ih first (fun z mem => edges z (List.mem_cons_of_mem _ mem))
      logical.candidates state
    have fit := candidate_fits G s rows before succ exactRows vertices allVertices distinct
    refine ⟨.visit fit tail,?_,log.trans unchanged⟩
    simp only [OrdinaryBFSIndexedIncoming.incoming,visitIncoming]
    rw [←projection]
    exact ret

theorem prescan_visit (old : State α) (top : α) (G : α → α → Bool) (s : Buffer α)
    (pred : α → List α) (edges : ∀ q p, p ∈ pred q → G p q = true) (pair : α × α)
    (rows : α → List α) (before : CandidateState G s rows) (succ : α → List α)
    (exactRows : ∀ p v, v ∈ succ p ↔ G p v = true) (vertices : List α)
    (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    let out := (visitIndexed old old.order.length top pred s pair).1
    IncomingFits old top pair.2 vertices.length (outgoing vertices succ).length s (pred pair.2) ∧
      CandidateState G out (visit old top pred (project s rows) pair).candidates ∧
      out.reverseLog.length ≤ s.reverseLog.length+1 := by
  let stage := (incoming old old.order.length top pair.2 s (pred pair.2)).1
  let logical := visitIncoming old top pair.2 (project s rows) (pred pair.2)
  obtain ⟨trace,supported,log⟩ := incoming_fits old top pair.2 G s (pred pair.2) (edges pair.2)
    rows before succ exactRows vertices allVertices distinct
  have shape : (visit old top pred (project s rows) pair).candidates = logical.candidates := by
    change (if !logical.monitor pair.1 && !logical.monitor pair.2 then
      {logical with unreachable := mark logical.unreachable pair.2, reverseLog := pair.2 :: logical.reverseLog}
      else logical).candidates = logical.candidates
    split <;> rfl
  refine ⟨trace,?_,?_⟩
  · rw [shape]
    change CandidateState G (if !stage.monitor pair.1 && !stage.monitor pair.2 then
      {stage with unreachable := mark stage.unreachable pair.2, reverseLog := pair.2 :: stage.reverseLog}
      else stage) logical.candidates
    split
    · exact ⟨supported.represented,supported.sparse,supported.sound⟩
    · exact supported
  · change (if !stage.monitor pair.1 && !stage.monitor pair.2 then
      {stage with unreachable := mark stage.unreachable pair.2, reverseLog := pair.2 :: stage.reverseLog}
      else stage).reverseLog.length ≤ s.reverseLog.length+1
    have preserved : stage.reverseLog = s.reverseLog := log
    split <;> simp [preserved]

inductive VisitFits (old : State α) (top : α) (pred : α → List α) (n m : Nat) :
    Buffer α → List (α × α) → Prop where
  | stop {s} : TableFits s.table n m → s.reverseLog.length ≤ n → VisitFits old top pred n m s []
  | next {s pair rest}
      (table : IncomingFits old top pair.2 n m s (pred pair.2))
      (row : (pred pair.2).length ≤ n)
      (reverseLog : s.reverseLog.length ≤ n)
      (tail : VisitFits old top pred n m (visitIndexed old old.order.length top pred s pair).1 rest) :
      VisitFits old top pred n m s (pair::rest)

theorem visits_fit (old : State α) (top : α) (G : α → α → Bool) (s : Buffer α)
    (pred : α → List α) (edges : ∀ q p, p ∈ pred q → G p q = true) (nodup : ∀ q, (pred q).Nodup)
    (pairs : List (α × α)) (rows : α → List α) (before : CandidateState G s rows) (succ : α → List α)
    (exactRows : ∀ p v, v ∈ succ p ↔ G p v = true) (vertices : List α)
    (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup)
    (budget : s.reverseLog.length+pairs.length ≤ vertices.length) :
    let out := (runIndexed old old.order.length top pred s pairs).1
    VisitFits old top pred vertices.length (outgoing vertices succ).length s pairs ∧
      CandidateState G out (run old top pred (project s rows) pairs).candidates ∧
      out.reverseLog.length ≤ s.reverseLog.length+pairs.length := by
  induction pairs generalizing s rows with
  | nil =>
    exact ⟨.stop (candidate_fits G s rows before succ exactRows vertices allVertices distinct) (by omega),
      before,by simp [runIndexed]⟩
  | cons pair rest ih =>
    let first := (visitIndexed old old.order.length top pred s pair).1
    let logical := visit old top pred (project s rows) pair
    obtain ⟨table,supported,log⟩ := prescan_visit old top G s pred edges pair rows before succ exactRows
      vertices allVertices distinct
    have prior : first.reverseLog.length ≤ s.reverseLog.length+1 := log
    have fields := (visit_refines old old.order.length top pred s pair rows before.represented rfl).2.1
    obtain ⟨tail,result,reverseLog⟩ := ih first logical.candidates supported (by simp only [List.length_cons] at budget; omega)
    have row := (nodup pair.2).length_le_of_subset (fun v _ => allVertices v)
    refine ⟨.next table row (by omega) tail,?_,?_⟩
    · simp only [runIndexed,run]
      rw [←fields]
      exact result
    · change (runIndexed old old.order.length top pred first rest).1.reverseLog.length ≤
        s.reverseLog.length+(pair::rest).length
      simp only [List.length_cons]
      omega

end DynamicLexBFS.OrdinaryBFSPrescanEntrySpace
