module
public import OrdinaryBFSGraphHistory
public import OrdinaryBFSInsertionCost
public import OrdinaryBFSDeletionPublication

@[expose] public section

set_option autoImplicit false

/-! BFS:revised:accounting and S07.cost. Charge both directions of the
graph edit and the actual metered certificate transition in one call.
The work coordinates are the appendix's counts with multiplicity. -/
namespace DynamicLexBFS.OrdinaryBFSUpdateAccounting
open OrdinaryBFSMixedStep OrdinaryBFSGraphHistory OrdinaryBFSGraphStep OrdinaryBFSGraphEdit
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionCost OrdinaryBFSIndexedActiveInsertion
open OrdinaryBFSDeletionCost OrdinaryBFSDeletionPublication
open OrdinaryBFSVirtualTreeStorage
variable {α : Type} [DecidableEq α]

def insertUnits : InsertWork α → Nat
  | .unchanged units => units
  | .repaired work => work.run.units

def insertCounts : InsertWork α → Work
  | .unchanged _ => ⟨0,0,0,0,0,0,0⟩
  | .repaired out => ⟨out.run.parents,out.run.children,0,out.run.adjacency,out.levels,out.edits,0⟩

omit [DecidableEq α] in
theorem insertion_charge (out : InsertWork α) (plain : OrdinaryBFSInsertionEntry.Result α)
    (matchOutput : FinalMatch out plain) : insertUnits out ≤ 4096*(insertCounts out).volume := by
  cases out <;> cases plain
  · rename_i units
    change units = 16 at matchOutput
    subst units
    change 16 ≤ 4096 * 1
    decide
  · exact False.elim matchOutput
  · exact False.elim matchOutput
  · have bound := matchOutput.budget
    unfold WorkBound at bound
    simpa [insertUnits,insertCounts,Work.volume] using bound

def Metered (r : α) (fuel : Nat) (op : Update α) (c after : Certificate α) (counts : Work) (units : Nat) : Prop :=
  let cached := fromState c.view 1
  match op with
  | .add x y succ =>
    ∃ result reference, insertMetered succ r c.tree cached c.sizes c.ends x y fuel = some result ∧
      OrdinaryBFSInsertionEntry.insert succ r c.view c.tree c.sizes c.ends x y fuel = some reference ∧
      FinalMatch result reference ∧
      (match reference with
      | .unchanged => after = c
      | .repaired ret => ∃ order, after = ⟨OrdinaryBFSInsertionResultState.returnedState r ret order,
          ret.body.tree,ret.sizes,ret.exit.ends⟩) ∧
      counts = insertCounts result ∧ units = insertUnits result
  | .remove x y pred =>
    ∃ result, deleteMetered c.view r c.tree c.sizes c.ends cached x y pred = some result ∧
      OrdinaryBFSDeletionUpdate.delete c.view r c.tree c.sizes c.ends x y pred = some result.value ∧
      (match result.value with
      | .unchanged => after = c
      | .repaired body ends => ∃ order, after = publish r body ends order) ∧
      counts = result.work ∧ units = result.units

theorem metered_certificate (E : α → α → Bool) (r : α) (vertices : List α)
    (c after : Certificate α) (valid : ValidCertificate E r c) (sparse : TreeSupport r c.tree)
    (op : Update α) (input : Inputs E r vertices op)
    (executed : Evaluates r (vertices.length+1) op c after) :
    ∃ counts units, Metered r (vertices.length+1) op c after counts units ∧
      units ≤ 4096*counts.volume := by
  cases op with
  | add x y succ =>
    obtain ⟨edges,_⟩ := input
    let cached := fromState c.view 1
    let fuel := vertices.length+1
    have reference : ∃ plain, OrdinaryBFSInsertionEntry.insert succ r c.view c.tree c.sizes c.ends x y fuel =
        some plain ∧ (match plain with
          | .unchanged => after = c
          | .repaired ret => ∃ order, after = ⟨OrdinaryBFSInsertionResultState.returnedState r ret order,
              ret.body.tree, ret.sizes, ret.exit.ends⟩) := by
      rcases executed with ⟨ran,unchanged⟩ | ⟨out,order,ran,repaired⟩
      · exact ⟨.unchanged,ran,unchanged⟩
      · exact ⟨.repaired out,ran,order,repaired⟩
    obtain ⟨plain,ran,same⟩ := reference
    obtain ⟨out,checked,matched,_⟩ := OrdinaryBFSInsertionLinkStorage.insert_metered_supported E succ r c.view
      valid.view c.tree valid.linked cached rfl c.sizes valid.cached c.ends valid.endpoints x y fuel edges sparse plain ran
    exact ⟨insertCounts out,insertUnits out,⟨out,plain,checked,ran,matched,same,rfl,rfl⟩,
      insertion_charge out plain matched⟩
  | remove x y pred =>
    obtain ⟨out,checked,agrees,work,_⟩ := delete_full_work E r x y c.view valid.view c.tree valid.linked c.sizes
      valid.cached c.ends valid.endpoints (fromState c.view 1) rfl pred input
    have same : match out.value with
        | .unchanged => after = c
        | .repaired body ends => ∃ order, after = publish r body ends order := by
      rcases executed with ⟨plain,unchanged⟩ | ⟨body,ends,order,plain,repaired⟩
      · rw [Option.some.inj (agrees.symm.trans plain)]
        exact unchanged
      · rw [Option.some.inj (agrees.symm.trans plain)]
        exact ⟨order,repaired⟩
    refine ⟨out.work,out.units,⟨out,checked,agrees,same,rfl,rfl⟩,?_⟩
    omega

theorem indexed_update_accounting (E : α → α → Bool) (r : α) (vertices : List α)
    (allVertices : ∀ v, v ∈ vertices) (start : Snapshot α) (initial : Maintains E r start)
    (insert : Bool) (x y : α) :
    let graph := edit insert start.graph x y
    let op := operation insert graph.1 x y
    ∃ after counts units, after.graph = graph.1 ∧
      Evaluates r (vertices.length+1) op start.cert after.cert ∧
      Metered r (vertices.length+1) op start.cert after.cert counts units ∧
      Maintains (Dynamic.update insert E x y) r after ∧
      graph.2 + units ≤ 4116*counts.volume := by
  let graph := edit insert start.graph x y
  let op := operation insert graph.1 x y
  obtain ⟨after,same,ran,kept⟩ := edit_preserves r vertices allVertices E start initial insert x y
  change after.graph = graph.1 at same
  rw [same] at ran
  have input : Inputs E r vertices op :=
    (updated_input insert E start.graph _ _ initial.graph r x y vertices allVertices).1
  obtain ⟨counts,units,metered,cost⟩ := metered_certificate E r vertices start.cert after.cert initial.valid
    initial.sparse op input ran
  have editCost : graph.2 ≤ 20 := (edit_correct insert E start.graph _ _ initial.graph x y).2
  have positive : 1 ≤ counts.volume := by unfold Work.volume; omega
  have work : graph.2+units ≤ 4116*counts.volume := by omega
  exact ⟨after,counts,units,same,ran,metered,kept,work⟩

end DynamicLexBFS.OrdinaryBFSUpdateAccounting
