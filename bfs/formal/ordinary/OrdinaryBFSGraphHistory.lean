module
public import OrdinaryBFSGraphStep
public import OrdinaryBFSCertificateCounts

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and BFS:37. Store and edit both arc indexes along the same
sequence of indexed graph edits and certified transitions. The history
is a specification of the live state at its cuts. -/
namespace DynamicLexBFS.OrdinaryBFSGraphHistory
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSAdjacencyStorage
open OrdinaryBFSChildFamilyStorage OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSMixedStep OrdinaryBFSCertificateCounts
variable {α : Type} [DecidableEq α]

def indexedEmpty : GraphIndex α := ⟨OrdinaryBFSIndexedCandidateRows.empty,OrdinaryBFSIndexedCandidateRows.empty⟩

def Exact (s : GraphIndex α) (E : α → α → Bool) : Prop :=
  Stores s E (rowsOf s.successor) (rowsOf s.predecessor)

theorem exact_of_stores (s : GraphIndex α) (E : α → α → Bool) (succ pred : α → List α)
    (stores : Stores s E succ pred) : Exact s E := by
  obtain ⟨forward,reverse⟩ := rows_exact E s succ pred stores
  unfold Exact
  rw [forward,reverse]
  exact stores

theorem empty_exact : Exact (indexedEmpty : GraphIndex α) (fun _ _ => false) :=
  exact_of_stores _ _ (fun _ => []) (fun _ => [])
    ⟨OrdinaryBFSIndexedCandidateRows.empty_represents,OrdinaryBFSIndexedCandidateRows.empty_represents,
      by simp,by simp,OrdinaryBFSOwnedLinkFrame.empty_support,OrdinaryBFSOwnedLinkFrame.empty_support⟩

def buildInto : List (α × α) → GraphIndex α → GraphIndex α × Nat
  | [], s => (s,0)
  | (x,y)::rest, s =>
    let step := edit true s x y
    let further := buildInto rest step.1
    (further.1,step.2+further.2)

def withArcs (E : α → α → Bool) (arcs : List (α × α)) (u v : α) : Bool :=
  E u v || decide ((u,v) ∈ arcs)

theorem build_exact (arcs : List (α × α)) (s : GraphIndex α) (E : α → α → Bool) (h : Exact s E) :
    Exact (buildInto arcs s).1 (withArcs E arcs) ∧ (buildInto arcs s).2 ≤ 20*arcs.length := by
  induction arcs generalizing s E with
  | nil =>
    have noArcs : withArcs E [] = E := by funext u v; simp [withArcs]
    simpa [buildInto,noArcs] using h
  | cons arc rest ih =>
    obtain ⟨x,y⟩ := arc
    let step := edit true s x y
    let edited := Dynamic.update true E x y
    obtain ⟨stored,charge⟩ := edit_correct true E s _ _ h x y
    obtain ⟨tail,more⟩ := ih step.1 edited (exact_of_stores _ _ _ _ stored)
    have same : withArcs edited rest = withArcs E ((x,y)::rest) := by
      funext u v
      by_cases key : (u,v) = (x,y)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj key
        simp [withArcs,edited,Dynamic.update,Dynamic.changed]
      · by_cases atTail : u=x
        · have different : v≠y := fun atHead => key (atTail ▸ atHead ▸ rfl)
          simp [withArcs,edited,Dynamic.update,Dynamic.changed,atTail,different]
        · simp [withArcs,edited,Dynamic.update,atTail]
    refine ⟨same ▸ tail,?_⟩
    change (edit true s x y).2 + (buildInto rest (edit true s x y).1).2 ≤ 20*(rest.length+1)
    dsimp only [step] at more
    omega

theorem build_from_rows (E : α → α → Bool) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (succ : α → List α) (rows : ∀ u v, v ∈ succ u ↔ E u v = true) :
    let arcs := outgoing vertices succ
    Exact (buildInto arcs indexedEmpty).1 E ∧ (buildInto arcs indexedEmpty).2 ≤ 20*arcs.length := by
  let arcs := outgoing vertices succ
  have exactGraph : withArcs (fun _ _ => false) arcs = E := by
    funext u v
    have holds : withArcs (fun _ _ => false) arcs u v = true ↔ E u v = true := by
      simpa [withArcs,allVertices u] using out_member E vertices succ rows u v
    cases left : withArcs (fun _ _ => false) arcs u v <;> cases right : E u v <;>
      simp_all
  simpa only [exactGraph] using build_exact arcs indexedEmpty (fun _ _ => false) empty_exact

structure Snapshot (α : Type) where
  graph : GraphIndex α
  cert : Certificate α

structure Maintains (E : α → α → Bool) (r : α) (s : Snapshot α) : Prop where
  graph : Exact s.graph E
  valid : ValidCertificate E r s.cert
  sparse : TreeSupport r s.cert.tree

abbrev ArcEdit (α : Type) := Bool × α × α

def graphAfterEdits (E : α → α → Bool) : List (ArcEdit α) → α → α → Bool
  | [] => E
  | (add,x,y)::rest => graphAfterEdits (Dynamic.update add E x y) rest

inductive WithGraph (r : α) (fuel : Nat) :
    (α → α → Bool) → Snapshot α → List (ArcEdit α) → Snapshot α → Prop where
  | nil (E : α → α → Bool) (s : Snapshot α) : WithGraph r fuel E s [] s
  | cons {E : α → α → Bool} {s t f : Snapshot α} {add : Bool} {x y : α} {rest : List (ArcEdit α)}
      (stored : t.graph = (edit add s.graph x y).1)
      (evaluated : Evaluates r fuel (operation add t.graph x y) s.cert t.cert)
      (maintains : Maintains (Dynamic.update add E x y) r t)
      (later : WithGraph r fuel (Dynamic.update add E x y) t rest f) :
      WithGraph r fuel E s ((add,x,y)::rest) f

theorem edit_preserves (r : α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (E : α → α → Bool) (s : Snapshot α) (state : Maintains E r s) (add : Bool) (x y : α) :
    ∃ t : Snapshot α, t.graph = (edit add s.graph x y).1 ∧
      Evaluates r (vertices.length+1) (operation add t.graph x y) s.cert t.cert ∧
      Maintains (Dynamic.update add E x y) r t := by
  obtain ⟨c,ran,valid,support⟩ := graph_and_certificate_step add E s.graph _ _ state.graph
    r x y vertices allVertices s.cert state.valid state.sparse
  have indexed := (edit_correct add E s.graph _ _ state.graph x y).1
  exact ⟨⟨(edit add s.graph x y).1,c⟩,rfl,ran,exact_of_stores _ _ _ _ indexed,valid,support⟩

theorem total (r : α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (ops : List (ArcEdit α))
    (E : α → α → Bool) (start : Snapshot α) (initial : Maintains E r start) :
    ∃ final, WithGraph r (vertices.length+1) E start ops final ∧ Maintains (graphAfterEdits E ops) r final := by
  induction ops generalizing E start with
  | nil => exact ⟨start,.nil _ _,initial⟩
  | cons op rest ih =>
    obtain ⟨add,x,y⟩ := op
    obtain ⟨next,stored,ran,valid⟩ := edit_preserves r vertices allVertices E start initial add x y
    obtain ⟨final,later,ret⟩ := ih _ next valid
    exact ⟨final,.cons stored ran valid later,ret⟩

theorem initialized (E : α → α → Bool) (r : α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (succ : α → List α) (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (ops : List (ArcEdit α)) :
    ∃ start final, start.graph = (buildInto (outgoing vertices succ) indexedEmpty).1 ∧
      OrdinaryBFSInitializedHistory.initializeCertificate succ r vertices = some start.cert ∧
      Maintains E r start ∧ WithGraph r (vertices.length+1) E start ops final ∧
      Maintains (graphAfterEdits E ops) r final := by
  obtain ⟨certificate,ran,valid,sparse,_⟩ :=
    OrdinaryBFSInitialCertificateStorage.initialized_storage E succ r vertices (allVertices r)
      (fun _ _ v _ => allVertices v) rows allVertices
  let start : Snapshot α := ⟨(buildInto (outgoing vertices succ) indexedEmpty).1,certificate⟩
  have exactGraph := (build_from_rows E vertices allVertices succ rows).1
  have holds : Maintains E r start := ⟨exactGraph,valid,sparse⟩
  obtain ⟨final,executed,result⟩ := total r vertices allVertices ops E start holds
  exact ⟨start,final,rfl,ran,holds,executed,result⟩

theorem split_execution (r : α) (fuel : Nat) (passed pending : List (ArcEdit α))
    (E : α → α → Bool) (start final : Snapshot α) (initial : Maintains E r start)
    (execution : WithGraph r fuel E start (passed ++ pending) final) :
    ∃ middle, Maintains (graphAfterEdits E passed) r middle ∧ WithGraph r fuel E start passed middle ∧
      WithGraph r fuel (graphAfterEdits E passed) middle pending final := by
  induction passed generalizing E start with
  | nil => exact ⟨start,initial,.nil _ _,execution⟩
  | cons op rest ih =>
    obtain ⟨add,x,y⟩ := op
    cases execution with
    | cons stored evaluated valid later =>
      obtain ⟨middle,cut,head,tail⟩ := ih _ _ valid later
      exact ⟨middle,cut,.cons stored evaluated valid head,tail⟩

def CutFits (vertices : List α) (s : Snapshot α) : Prop :=
  let m := (outgoing vertices (rowsOf s.graph.successor)).length
  TableFits s.graph.successor vertices.length m ∧ TableFits s.graph.predecessor vertices.length m ∧
    ∃ (childKeys rootKeys : List (OwnedChildLists.Address α)),
      DefaultOutside s.cert.tree.children childKeys ∧ DefaultOutside s.cert.tree.roots rootKeys ∧
      childKeys.length+rootKeys.length+s.cert.view.order.length+s.cert.ends.size ≤ 6*vertices.length

theorem persistent_fit (E : α → α → Bool) (r : α) (vertices : List α)
    (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup)
    (s : Snapshot α) (valid : Maintains E r s) : CutFits vertices s := by
  let succ := rowsOf s.graph.successor
  let pred := rowsOf s.graph.predecessor
  have exactRows := valid.graph
  have forwardUnique := OwnedChildMove.row_nodup _ succ exactRows.forward.rows_linked
  have reverseUnique := OwnedChildMove.row_nodup _ pred exactRows.reverse.rows_linked
  have matchCounts := (adjacency_entries E vertices succ pred allVertices distinct
    exactRows.successor exactRows.predecessor forwardUnique reverseUnique).2.2.2
  have count : (outgoing vertices pred).length ≤ (outgoing vertices succ).length := by
    rw [mirrored_size]
    omega
  exact ⟨fit_table _ succ exactRows.forward exactRows.forwardSupport vertices allVertices distinct _ (Nat.le_refl _),
    fit_table _ pred exactRows.reverse exactRows.reverseSupport vertices allVertices distinct _ count,
    certificate_link_and_array_bound E r s.cert valid.valid vertices allVertices valid.sparse⟩

theorem history_cut (r : α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (distinct : vertices.Nodup) (E : α → α → Bool) (start final : Snapshot α)
    (initial : Maintains E r start) (passed pending : List (ArcEdit α))
    (execution : WithGraph r (vertices.length+1) E start (passed ++ pending) final) :
    ∃ middle, WithGraph r (vertices.length+1) E start passed middle ∧
      WithGraph r (vertices.length+1) (graphAfterEdits E passed) middle pending final ∧ CutFits vertices middle := by
  obtain ⟨middle,cut,head,tail⟩ := split_execution r _ passed pending E start final initial execution
  exact ⟨middle,head,tail,persistent_fit _ r vertices allVertices distinct middle cut⟩

end DynamicLexBFS.OrdinaryBFSGraphHistory
