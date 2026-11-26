module
public import OrdinaryBFSDeletionLifetimeRecords
public import OrdinaryBFSGraphEditRecords

@[expose] public section

set_option autoImplicit false

/-! BFS:14, BFS:18–20, and BFS:revised:accounting. Use the same metered
return, old graph, and published certificate for the phase bounds,
invariants, and operation charge of each update. -/
namespace DynamicLexBFS.OrdinaryBFSMixedStepRecords
open OrdinaryBFSGraphHistory OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSAdjacencyStorage
open OrdinaryBFSNumberingSweep OrdinaryBFSMixedStep OrdinaryBFSUpdateAccounting
open OrdinaryBFSInsertionLifetime OrdinaryBFSInsertionCost OrdinaryBFSDeletionCost
open OrdinaryBFSDeletionPublication OrdinaryBFSDeletionLifetimeRecords OrdinaryBFSPersistentRecords
open OrdinaryBFSGraphEditRecords
variable {α : Type} [DecidableEq α]

def arcsAt (vertices : List α) (s : Snapshot α) : Nat :=
  (outgoing vertices (rowsOf s.graph.successor)).length

def CutRecords (vertices : List α) (s : Snapshot α) : Prop :=
  CertificateRecords s vertices.length ∧ StoredRecords s vertices.length (arcsAt vertices s)

def UpdatePhases (r : α) (vertices : List α) (s t : Snapshot α) (add : Bool) (x y : α)
    (counts : Work) (units : Nat) : Prop :=
  let graph := (edit add s.graph x y).1
  let c := s.cert
  let cached := fromState c.view 1
  match add with
  | true => ∃ result,
      insertMetered (rowsOf graph.successor) r c.tree cached c.sizes c.ends x y (vertices.length+1) = some result ∧
      InsertionLifetime r x y s vertices result ∧ counts = insertCounts result ∧ units = insertUnits result
  | false => ∃ result,
      deleteMetered c.view r c.tree c.sizes c.ends cached x y (rowsOf graph.predecessor) = some result ∧
      Published r c t.cert result.value ∧ counts = result.work ∧ units = result.units ∧
      ((c.view.parent y ≠ some x ∧ result = inactive) ∨
        (c.view.parent y = some x ∧ TreeDeletionPhases r x y s vertices result))

structure StepRecords (r : α) (vertices : List α) (E : α → α → Bool)
    (s t : Snapshot α) (add : Bool) (x y : α) (counts : Work) (units : Nat) : Prop where
  graph : t.graph = (edit add s.graph x y).1
  evaluated : Evaluates r (vertices.length+1) (operation add t.graph x y) s.cert t.cert
  metered : Metered r (vertices.length+1) (operation add t.graph x y) s.cert t.cert counts units
  phases : UpdatePhases r vertices s t add x y counts units
  editSpace : EditRecords add s x y vertices.length (arcsAt vertices s)
  before : CutRecords vertices s
  after : CutRecords vertices t
  valid : Maintains (Dynamic.update add E x y) r t
  cost : (edit add s.graph x y).2+units ≤ 4116*counts.volume

theorem deletion_step_records (E : α → α → Bool) (r x y : α) (s : Snapshot α)
    (old : Maintains E r s) (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) :
    ∃ t counts units, StepRecords r vertices E s t false x y counts units := by
  let graph := edit false s.graph x y
  let c := s.cert
  let rows := rowsOf graph.1.predecessor
  have input : Inputs E r vertices (operation false graph.1 x y) :=
    (updated_input false E s.graph _ _ old.graph r x y vertices all).1
  have editCost : graph.2 ≤ 20 := (edit_correct false E s.graph _ _ old.graph x y).2
  have finish (t : Snapshot α) (out : MeteredReturn α)
      (graphEq : t.graph = graph.1)
      (ran : deleteMetered c.view r c.tree c.sizes c.ends (fromState c.view 1) x y rows = some out)
      (published : Published r c t.cert out.value)
      (evaluated : Evaluates r (vertices.length+1) (operation false graph.1 x y) c t.cert)
      (valid : Maintains (Dynamic.update false E x y) r t)
      (caseProof : (c.view.parent y ≠ some x ∧ out = inactive) ∨
        (c.view.parent y = some x ∧ TreeDeletionPhases r x y s vertices out)) :
      ∃ counts units, StepRecords r vertices E s t false x y counts units := by
    obtain ⟨counts,units,metered,budget⟩ :=
      metered_certificate E r vertices c t.cert old.valid old.sparse _ input evaluated
    have source := metered
    change Metered r (vertices.length+1) (.remove x y rows) c t.cert counts units at source
    obtain ⟨result,checked,_,_,sameCounts,sameUnits⟩ := source
    have sameResult : result = out := Option.some.inj (checked.symm.trans ran)
    subst result
    have volume : 1 ≤ counts.volume := by unfold Work.volume; omega
    refine ⟨counts,units,graphEq,?_,?_,⟨out,ran,published,sameCounts,sameUnits,caseProof⟩,?_,?_,?_,valid,?_⟩
    · rw [graphEq]; exact evaluated
    · rw [graphEq]; exact metered
    · exact edit_records false s x y _ _ (persistent_records E r s old vertices all unique).1
        (edit_peak false E s.graph _ _ old.graph vertices all unique x y)
    · exact persistent_records E r s old vertices all unique
    · exact persistent_records _ r t valid vertices all unique
    · change graph.2+units ≤ 4116*counts.volume
      omega
  by_cases cut : c.view.parent y = some x
  · obtain ⟨t,out,_,_,same,ran,phases,published,evaluated,valid,_⟩ := tree_deletion_records E r x y s old cut vertices all unique
    obtain ⟨counts,units,proof⟩ := finish t out same ran published evaluated valid (.inr ⟨cut,phases⟩)
    exact ⟨t,counts,units,proof⟩
  · let t : Snapshot α := ⟨graph.1,c⟩
    obtain ⟨ran,plain⟩ := delete_cost_inactive E r x y c.view old.valid.view c.tree old.valid.linked c.sizes
      c.ends (fromState c.view 1) rows cut
    obtain ⟨_,validView,linked⟩ := OrdinaryBFSDeletionEntry.absent_guard E r x y c.view old.valid.view c.tree
      old.valid.linked c.sizes rows cut
    have graphStore := (edit_correct false E s.graph _ _ old.graph x y).1
    have valid : Maintains (Dynamic.update false E x y) r t :=
      ⟨exact_of_stores _ _ _ _ graphStore,⟨validView,linked,old.valid.cached,old.valid.endpoints⟩,old.sparse⟩
    obtain ⟨counts,units,proof⟩ := finish t inactive rfl ran rfl (.inl ⟨plain,rfl⟩) valid (.inl ⟨cut,rfl⟩)
    exact ⟨t,counts,units,proof⟩

theorem step_records (E : α → α → Bool) (r : α) (s : Snapshot α)
    (old : Maintains E r s) (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup)
    (add : Bool) (x y : α) : ∃ t counts units, StepRecords r vertices E s t add x y counts units := by
  cases add with
  | false => exact deletion_step_records E r x y s old vertices all unique
  | true =>
    let graph := edit true s.graph x y
    let rows := rowsOf graph.1.successor
    let c := s.cert
    obtain ⟨t,counts,units,result,_,editSpace,same,evaluated,metered,valid,_,budget,ran,life⟩ :=
      insertion_lifetime E r x y s old vertices all unique
    have source := metered
    change Metered r (vertices.length+1) (.add x y rows) c t.cert counts units at source
    obtain ⟨out,_,checked,_,_,_,sameCounts,sameUnits⟩ := source
    have sameResult : out = result := Option.some.inj (checked.symm.trans ran)
    subst out
    refine ⟨t,counts,units,same,?_,?_,⟨result,ran,life,sameCounts,sameUnits⟩,?_,?_,?_,valid,budget⟩
    · rw [same]; exact evaluated
    · rw [same]; exact metered
    · exact edit_records true s x y _ _ (persistent_records E r s old vertices all unique).1 editSpace
    · exact persistent_records E r s old vertices all unique
    · exact persistent_records _ r t valid vertices all unique

end DynamicLexBFS.OrdinaryBFSMixedStepRecords
