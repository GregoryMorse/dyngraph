module
public import StoredUpdateBound

@[expose] public section

/-! Construct the initial root-isolated certificate and its explicit held
rows. Only one or three node records are created. Member insertion into
the indexed partition is a subsequent actual seeding operation. -/
namespace DynamicLexBFS.InitialView
open History CertificateHeap CertificateContext
variable {α : Type}

def singleView : CollapseView.State α :=
  ⟨⟨(CertificateRecord.initial 1).heap,CertificateCellMap.initial 1,fun _ => none⟩,2,2⟩

def splitView : CollapseView.State α :=
  let made := CertificateRecord.fork (CertificateRecord.initial (α := α) 1) 1 .root 0 (.cell 2) (.cell 1)
  ⟨⟨made.1.heap,CertificateCellMap.hitMap (CertificateCellMap.initial 1) 1 2 2,fun _ => none⟩,made.1.next,3⟩

def shape (C : List α) : Shape α :=
  if C = [] then .cell 1 1 else CertificateRecord.forkShape 1 2 .root 0 (.cell 2) (.cell 1)

def build (r : α) (C : List α) : BoundaryLocal.Output α :=
  if C = [] then ⟨singleView,[(1,[r])],6⟩ else
    let made := CertificateRecord.fork (CertificateRecord.initial (α := α) 1) 1 .root 0 (.cell 2) (.cell 1)
    ⟨⟨⟨made.1.heap,CertificateCellMap.hitMap (CertificateCellMap.initial 1) 1 2 2,
        fun _ => none⟩,made.1.next,3⟩,[(2,[r]),(1,C)],made.2+11⟩

theorem single_model (r : α) :
    CollapseView.Model (singleView (α := α)) (CutSeeding.contents [(1,[r])]) (.cell 1 1) := by
  refine ⟨CertificateRecord.initial_valid 1,CertificateFootprint.initial_exact 1,
    CertificateCellMap.initial_rep 1,CertificateLeafMap.initial_rep 1 1,by simp [slots],?_,by change 0 < 2; decide,?_,?_⟩
  · simp [interpret,vertices,CutSeeding.contents]
  · intro c hc
    have he : c = 1 := List.mem_singleton.mp hc
    simp [singleView,he]
  · intro c hc
    by_cases he : c = 1
    · simp [slots,he]
    · simp [CutSeeding.contents,he] at hc

theorem split_model (r : α) (C : List α) (hn : (r :: C).Nodup) :
    CollapseView.Model (splitView (α := α)) (CutSeeding.contents [(2,[r]),(1,C)])
      (CertificateRecord.forkShape 1 2 .root 0 (.cell 2) (.cell 1)) := by
  have hv := CertificateRecord.fork_correct_cost (CertificateRecord.initial (α := α) 1) .hole 1 1
    .root 0 (.cell 2) (.cell 1) (CertificateRecord.initial_valid 1)
  have hf := CertificateFootprint.fork_exact (CertificateRecord.initial (α := α) 1) .hole 1 1
    .root 0 (.cell 2) (.cell 1) (CertificateRecord.initial_valid 1) (CertificateFootprint.initial_exact 1)
  refine ⟨?_,?_,?_,?_,by simp [CertificateRecord.forkShape,CertificateRecord.childShape,slots],?_,by change 0 < 3; decide,?_,?_⟩
  · simpa only [splitView,CollapseView.certificate,CollapseStore.record,CertificateRecord.initial,plug] using hv.1
  · simpa only [splitView,CollapseView.certificate,CollapseStore.record,CertificateRecord.initial,plug] using hf
  · intro c i
    by_cases h2 : c = 2 <;> by_cases h1 : c = 1 <;>
      simp [splitView,CertificateCellMap.hitMap,CertificateCellMap.initial,CertificateCellMap.put,
        CertificateCellMap.rows,CertificateRecord.forkShape,CertificateRecord.childShape,h2,h1,eq_comm]
  · intro v i
    simp [splitView,CertificateLeafMap.rows,CertificateRecord.forkShape,CertificateRecord.childShape]
  · simpa [CertificateRecord.forkShape,CertificateRecord.childShape,interpret,vertices,CutSeeding.contents] using hn
  · intro c hc
    simp only [CertificateRecord.forkShape,CertificateRecord.childShape,slots,List.mem_append,List.mem_singleton] at hc
    change c < 3
    rcases hc with h2 | h1 <;> omega
  · intro c hc
    by_cases h2 : c = 2
    · simp [CertificateRecord.forkShape,CertificateRecord.childShape,slots,h2]
    · by_cases h1 : c = 1
      · simp [CertificateRecord.forkShape,CertificateRecord.childShape,slots,h1]
      · simp [CutSeeding.contents,h2,h1] at hc

theorem build_model (r : α) (C : List α) (hn : (r :: C).Nodup) :
    CollapseView.Model (build r C).state (CutSeeding.contents (build r C).rows) (shape C) := by
  by_cases hc : C = []
  · simpa only [build,shape,ite_eq_left hc] using single_model r
  · simpa only [build,shape,ite_eq_right hc,splitView] using split_model r C hn

theorem build_rows (r : α) (C : List α) :
    (build r C).rows = CutContext.liveCells (CutSeeding.contents (build r C).rows) (shape C) := by
  by_cases hc : C = [] <;>
    simp [build,shape,hc,CertificateRecord.forkShape,CertificateRecord.childShape,CutContext.liveCells,CutSeeding.contents]

theorem build_positive (r : α) (C : List α) : ∀ c ∈ (build r C).rows.map Prod.fst, 0 < c := by
  intro c hc
  by_cases he : C = [] <;> simp [build,he] at hc <;> omega

theorem build_members (r : α) (C : List α) : ((build r C).rows.map Prod.snd).flatten = r :: C := by
  by_cases hc : C = [] <;> simp [build,hc]

theorem build_history (r : α) (C : List α) :
    interpret (CutSeeding.contents (build r C).rows) (shape C) =
      if C = [] then .cell [r] else .branch .root 0 [] (.cell [r]) (.cell C) := by
  by_cases hc : C = [] <;>
    simp [build,shape,hc,CertificateRecord.forkShape,CertificateRecord.childShape,interpret,CutSeeding.contents]

theorem build_charge (r : α) (C : List α) : (build r C).charge ≤ 18 := by
  by_cases hc : C = [] <;>
    simp [build,hc,CertificateRecord.fork,CertificateRecord.initial,CertificateHeap.initial,write]

end DynamicLexBFS.InitialView
