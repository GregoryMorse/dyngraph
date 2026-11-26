module
public import PaperWholeSpaceInitialMembers
public import PaperWholeSpaceFinishInventory

@[expose] public section

/-! D4 / LEX:extra:setup. The initializer's actual returned seed bank
has the release-aware representation and the certificate inventory. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open History CertificateHeap PaperBankProgram PaperWholeSpaceStoredStep
open PaperWholeSpaceStoredFinish PaperWholeSpaceDoneInventory

theorem seed_inventory {width : Nat} (bits r : Nat) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (input : Records) (control : Cursors)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (root : r∈V) (unique : V.Nodup)
    (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wf : ∀ b,PaperHashHistory.WellFormed width ((PaperInitialSearchSeed.records input) b)) :
    let a := meaning (PaperInitialSearchSeed.program width bits r V)
      (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)
    ∃ order, StoredRep bits a.records (InitialState.start r V) graph order ∧
      CertificateInventory bits V a.records (InitialState.start r V) ∧ OnlyDone bits (a.records .done) := by
  let input := PaperInitialSearchSeed.records input
  let control := PaperInitialSearchSeed.cursors control
  let p := PaperInitialSearchSeed.program width bits r V
  let a := meaning p input control
  let initial := InitialState.start r V
  let order := (PaperRecordingWordHeader.rows r (PaperRecordingSeed.erase r V).value).map Prod.fst
  have word := (PaperInitialSearchSeed.correct (width:=width) bits r V graph input control rfl rfl
    out inc hw size (labels r root) labels).1
  have ownership := PaperWholeSpaceInitialFields.seed_certificate_support (width:=width)
    bits r V input control hw size (labels r root) labels
  have rep : StoredRep bits a.records initial graph order :=
    ⟨word,ownership.1.live,ownership.1.supported,ownership.2⟩
  have canonical := PaperWholeSpaceInitialFields.create_members (width:=width) bits r V
    ⟨0,0⟩ hw size root labels
  have members : PaperWholeSpaceMemberInventory.Canonical bits V (a.records .certificate) := by
    simpa only [a,p,input,control,meaning_lift,PaperInitialSearchSeed.program,put,ite_true,
      PaperInitialSearchSeed.records,PaperInitialSearchSeed.cursors] using canonical
  obtain ⟨cells,actual,shape,model,history,_⟩ := (InitialState.start_model r V root unique).2
  have equal := PartitionIdentity.rep_unique initial.base.partition.outer 0 actual order model.partition.outer rep.live
  rw [equal] at model
  have registered : History.vertices (interpret cells shape) ⊆ V :=
    (history.vertices.trans (Size.initial_vertices r V root)).subset
  have counted := PaperWholeSpaceSweep.union_inventory bits V (a.records .certificate) initial.base
    cells order shape model rep.word.certificate (banks_wellFormed p input control wf .certificate)
    rep.legal rep.owned registered members
  have only : OnlyDone bits (a.records .done) := by
    change OnlyDone bits (a.records .done)
    simp only [a,p,PaperInitialSearchSeed.program,meaning_lift,put,
      ite_eq_right (show Bank.done ≠ Bank.certificate from by decide)]
    exact PaperWholeSpaceDoneInventory.empty bits
  exact ⟨order,rep,⟨members,counted⟩,only⟩

end DynamicLexBFS.PaperWholeSpaceInitialSearch
