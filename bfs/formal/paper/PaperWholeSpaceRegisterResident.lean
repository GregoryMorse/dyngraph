module
public import PaperWholeSpaceEntryOccupancy
public import PaperWholeSpaceRegistration
public import PaperWholeSpaceRegistrationPeak

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. For an explicit registration
or the raw update's endpoint block, combine the dictionary migration
and certificate-node observations from that same call. Registration
can enlarge the universe only by adding isolated vertices. -/
namespace DynamicLexBFS.PaperWholeSpaceRegistration
open History Completion PaperGraphSupport PaperBankProgram PaperAffineHash
open PaperTimeClausesModel

theorem include_graph (E : Nat → Nat → Bool) (V : List Nat) (v : Nat) (support : Support E V) :
    graphSize E V ≤ graphSize E (includeVertex V v) := by
  by_cases present : v∈V
  · simp only [includeVertex,ite_eq_left present,Nat.le_refl]
  have isolated := fresh_isolated E V v support present
  have degrees : Size.degree E (V++[v])=Size.degree E V := by
    funext w
    simp only [Size.degree,List.filter_append,List.filter_cons,(isolated w).2,Bool.false_eq_true,
      ite_false,List.filter_nil,List.append_nil]
  have empty : Size.degree E V v=0 := by
    have row : V.filter (E v)=[] :=
      List.filter_eq_nil_iff.mpr (fun w _ => by simp [(isolated w).1])
    simp only [Size.degree,row,List.length_nil]
  have arcs : Size.arcs E (V++[v])=Size.arcs E V := by
    simp only [Size.arcs,degrees,Size.weight,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,empty,Nat.add_zero]
  simp only [includeVertex,ite_eq_right present,graphSize,arcs,List.length_append,List.length_singleton]
  omega

theorem graph_before_registration (E : Nat → Nat → Bool) (V vertices : List Nat) (support : Support E V) :
    graphSize E V ≤ graphSize E (PaperRegistrationBatchSource.universe V vertices) := by
  induction vertices generalizing V with
  | nil => exact Nat.le_refl _
  | cons v rest ih =>
    let W := includeVertex V v
    have first := include_graph E V v support
    have later := ih W (support_mono E V W support (include_subset V v))
    exact Nat.le_trans first later

theorem block_peak {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V order vertices : List Nat) (source : PaperGrowingStored.State Nat)
    (records : Records) (cursors : Cursors) (positions : List PaperHashBuckets.Entry) (bounds : Nat → Option Nat)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source records positions bounds)
    (only : PaperWholeSpaceEntry.OnlyCertificate bits (records .certificate))
    (root : r∈V) (unique : V.Nodup) (support : Support E V)
    (seed : Seed width) (stores : Stores) (represented : Models seed stores records cursors)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (inputLength : vertices.length≤2)
    (labels : ∀ v∈vertices, PaperMemberWordModel.Vertex bits v)
    (nodes : source.bfs.base.base.base.core.machine.base.certificate.next+2*vertices.length+2<2^bits)
    (slots : PaperMemberWordModel.Cell bits (source.bfs.base.base.base.core.machine.base.nextSlot+vertices.length+1))
    (registered : source.bfs.base.base.base.core.registered+vertices.length+1<2^bits)
    (room : Room width records (128*vertices.length)) :
    let W := PaperRegistrationBatchSource.universe V vertices
    let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload source.bfs) vertices
    ∀ bankWords ∈ PaperWholeSpaceBank.points seed p stores,
      ∀ point ∈ PaperWholeSpaceRegistrationTrace.points source.bfs vertices,
        PaperCertificatePeakProgram.bounded point ∧
        bankWords + 8*PaperCertificatePeakProgram.nodes point + 16 ≤ 65536*(graphSize E W+1) := by
  let W := PaperRegistrationBatchSource.universe V vertices
  let K := 27*graphSize E V+38
  have occupied : ∀ b,(records b).length≤K :=
    PaperWholeSpaceEntry.occupied_banks bits E r V order source records positions bounds inv only root unique support
      (fun b => (represented b).1.words)
  obtain ⟨_,cert⟩ := inv.stored
  have banks := bank_space bits E r V order vertices source.bfs inv.logical.2 root unique support
    records cursors stores seed represented cert.word.certificate cert.word.closed cert.word.done cert.word.done_closed
    inv.scratch.1 hw size labels nodes slots registered room K occupied
  have heap := PaperWholeSpaceRegistrationPeak.block_bound E r V order vertices source.bfs inv.logical.2 root unique support
  have grows : graphSize E V ≤ graphSize E W := graph_before_registration E V vertices support
  dsimp only
  intro bankWords hBank snap hHeap
  have bankCount := banks bankWords hBank
  obtain ⟨bounded,heapCount⟩ := heap snap hHeap
  refine ⟨bounded,?_⟩
  change bankWords ≤ 148 * (27 * graphSize E V + 38 + 128 * vertices.length + 1) at bankCount
  change PaperCertificatePeakProgram.nodes snap ≤ 2 * graphSize E W + 3 at heapCount
  change bankWords + 8 * PaperCertificatePeakProgram.nodes snap + 16 ≤ 65536 * (graphSize E W + 1)
  omega

end DynamicLexBFS.PaperWholeSpaceRegistration
