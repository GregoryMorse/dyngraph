module
public import PaperWholeSpaceInitial
public import PaperWholeSpaceBankBound

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Instantiate the actual certificate
initializer's scratch and node bounds on the input graph. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialBound
open History Completion CertificateHeap
open PaperWholeSpaceInitial PaperWholeSpaceBoundary PaperWholeSpaceResume

theorem length_walk (V : List Nat) : collectAlloc V = 128 * (V.length + 1) := by
  induction V with
  | nil => rfl
  | cons v vs ih =>
    simp only [collectAlloc,List.length_cons,ih]
    omega

theorem seed_charge (r : Nat) (V : List Nat) :
    seedScratch r V ≤ 256 * ((InitialState.create r V).charge + 4) := by
  let residue := BoundaryLists.erase r V
  let view := InitialView.build r residue.1
  have erased : eraseAlloc r V ≤ 128 * (residue.2 + 1) :=
    PaperWholeSpaceBoundaryLists.erase_bound r V
  have seeded := PaperWholeSpaceBoundaryBound.seed_bound view.rows IndexedSeed.empty
  change eraseAlloc r V + seedAlloc view.rows IndexedSeed.empty + 512 ≤
    256 * (residue.2 + (view.charge + (NamedSeed.append view.rows IndexedSeed.empty).2 + 4) + 3 + 4)
  omega

theorem search_charge (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) :
    scratch succ pred r V ≤
      128 * ((InitialSearch.search succ pred r V).charge + (InitialState.create r V).charge + 16) := by
  let state := InitialState.start r V
  let front := IndexedFront.peek state.base.partition
  have seeded := seed_charge r V
  cases selected : front.1 with
  | none =>
    have observed : (IndexedFront.peek (InitialState.start r V).base.partition).1 = none := selected
    have raw : (IndexedFront.peek (StoredUpdate.start (InitialState.create r V) (fun _ => none) 0).base.partition).1 =
        none := selected
    have out : (InitialSearch.search succ pred r V).charge = (InitialState.create r V).charge + front.2 + 3 := by
      simp only [InitialSearch.search,raw]
      rfl
    simp only [scratch,observed,out]
    omega
  | some pair =>
    rcases pair with ⟨source,v⟩
    let advanced := LeafMachine.advance succ state source v 1
    let finished := LeafCompletion.finish succ pred r V.length 2 advanced.1
    have observed : (IndexedFront.peek (InitialState.start r V).base.partition).1 = some (source,v) := selected
    have raw : (IndexedFront.peek (StoredUpdate.start (InitialState.create r V) (fun _ => none) 0).base.partition).1 =
        some (source,v) := selected
    have out : (InitialSearch.search succ pred r V).charge =
        (InitialState.create r V).charge + front.2 + advanced.2 + finished.charge + V.length + 3 := by
      simp only [InitialSearch.search,raw]
      rfl
    have rootWords : advanceAlloc succ state source v 1 ≤ 128 * (advanced.2 + 1) :=
      PaperWholeSpaceResumeBound.advance_bound succ state source v 1
    have tailWords : finishAlloc succ pred r V.length 2 advanced.1 ≤ 128 * (finished.charge + 1) :=
      PaperWholeSpaceResumeBound.finish_bound succ pred r V.length 2 advanced.1
    simp only [scratch,observed,out,length_walk]
    change seedScratch r V + 128 * (V.length + 1) + advanceAlloc succ state source v 1 +
      finishAlloc succ pred r V.length 2 advanced.1 + 256 ≤ _
    omega

theorem initial_bound (E : Nat → Nat → Bool) (r : Nat) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (model : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r ∈ V) (unique : V.Nodup) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    scratch succ pred r V ≤ 16384 * (PaperTimeClausesModel.graphSize E V + 1) ∧
      ∀ point, point ∈ PaperCertificatePeakProgram.initial succ pred r V →
        PaperCertificatePeakProgram.bounded point ∧
        PaperCertificatePeakProgram.nodes point ≤ 2 * PaperTimeClausesModel.graphSize E V + 3 := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  have rows := PaperTimeClausesDegrees.row_masses E V graph model support unique
  have inputs := PaperGraphRead.row_inputs graph E model
  have charge := (InitialSearch.search_correct_cost E succ pred r V inputs.1 inputs.2.1 inputs.2.2
    (PaperGraphSupport.support_closed E V support) root unique).2.2.2.2
  change (InitialSearch.search succ pred r V).charge ≤
    50 * IndexedCost.mass (fun v => (succ v).length) V +
      2 * IndexedCost.mass (fun v => (pred v).length) V + 61 * V.length + 75 at charge
  change IndexedCost.mass (fun v => (succ v).length) V = Size.arcs E V ∧
    IndexedCost.mass (fun v => (pred v).length) V = Size.arcs E V at rows
  rw [rows.1,rows.2] at charge
  have seed := (InitialState.create_correct_cost r V root unique).2
  have scratchWords := search_charge succ pred r V
  refine ⟨?_,PaperCertificatePeakBound.initial_bound E r V graph model support root unique⟩
  change scratch succ pred r V ≤ 16384 * (V.length + Size.arcs E V + 1)
  omega

end DynamicLexBFS.PaperWholeSpaceInitialBound
