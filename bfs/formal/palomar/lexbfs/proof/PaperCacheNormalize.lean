module
public import PaperCacheWalk

@[expose] public section

/-! S02.correct / LEX:extra:cache. Turn the computed rightmost leaf
into the registration cache invariant. Reserved outer-list handle zero
can only be an empty cell; the existing local collapse gives it a fresh
positive cell handle without changing history, members or live order. -/
namespace DynamicLexBFS.PaperCacheNormalize
open History CertificateHeap CertificateContext PaperRegistrationTail PaperCacheWalk
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem end_context (shape : Shape α) (tip slot : Nat) (he : CellEnd shape tip slot) :
    ∃ ctx, shape = plug ctx (.cell tip slot) ∧ ∀ fresh, CellEnd (plug ctx (.cell tip fresh)) tip fresh := by
  induction he with
  | cell i c => exact ⟨.hole,rfl,fun fresh => .cell i fresh⟩
  | @right i k t left right target source tail ih =>
    obtain ⟨ctx,hs,hnew⟩ := ih
    refine ⟨.right i k t left ctx,?_,?_⟩
    · rw [hs]; rfl
    · intro fresh
      exact .right i k t left _ (hnew fresh)

omit [DecidableEq α] in
theorem zero_empty (state : IndexedRefinement.State α) (cells : Nat → List α) (order : List Nat)
    (hm : IndexedRefinement.Valid state cells order) : cells 0 = [] := by
  have hn : (0 : Nat) ∉ order := (List.nodup_cons.mp hm.outer.1).1
  by_cases hz : cells 0 = []
  · exact hz
  · exact False.elim (hn ((hm.live 0).mp hz))

omit [DecidableEq α] in
theorem fresh_empty (state : CertificateMachine.State α) (cells : Nat → List α)
    (order : List Nat) (shape : Shape α) (hm : CertificateMachine.Model state cells order shape) :
    cells state.nextSlot = [] := by
  by_cases hz : cells state.nextSlot = []
  · exact hz
  · have hs := hm.active state.nextSlot ((hm.partition.live state.nextSlot).mp hz)
    have hb := hm.slotBound state.nextSlot hs
    omega

def atZero (state : LeafMachine.State α) (tip : Nat) : PaperStoredRegistration.Result α :=
  let view := CollapseView.ofMachine state.base state.done
  let changed := CollapseView.collapse view tip
  ⟨⟨CollapseView.join changed.1 state.base.partition,state.visited,changed.1.stores.done⟩,
    tip,changed.2+3⟩

def normalize (state : LeafMachine.State α) (tip : Nat) : PaperStoredRegistration.Result α :=
  match state.base.certificate.heap tip with
  | some ⟨_,_,.cell slot⟩ =>
    if slot = 0 then
      let out := atZero state tip
      { out with charge := out.charge+4 }
    else ⟨state,tip,5⟩
  | _ => ⟨state,tip,5⟩

theorem zero_correct (state : LeafMachine.State α) (seen : List α) (h : Tree α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (tip : Nat)
    (hm : LeafMachine.Model state seen h)
    (hb : CertificateMachine.Model state.base cells order shape)
    (he : Equiv (interpret cells shape) h) (hd : CertificateLeafMap.Rep state.done shape)
    (ht : CellEnd shape tip 0) :
    LeafMachine.Model (atZero state tip).state seen h ∧
      PaperStoredRegistration.Cache (atZero state tip).state tip ∧ (atZero state tip).charge ≤ 14 := by
  obtain ⟨ctx,hshape,hend⟩ := end_context shape tip 0 ht
  have hz := zero_empty state.base.partition cells order hb.partition
  have hf := fresh_empty state.base cells order shape hb
  let view := CollapseView.ofMachine state.base state.done
  have hview : CollapseView.Model view cells (plug ctx (.cell tip 0)) := by
    rw [← hshape]
    exact CollapseView.of_machine_model state.base state.done cells order shape hb hd
  have hc := CollapseView.collapse_correct_cost view cells ctx (.cell tip 0) [] hview
    (by simp only [interpret,vertices,hz]; exact .refl [])
  have hcells : CollapseView.collapseCells cells (.cell tip 0) view.nextSlot [] = cells := by
    funext c
    dsimp only [CollapseView.collapseCells,view,CollapseView.ofMachine,slots]
    simp only [List.mem_singleton]
    by_cases hcf : c = state.base.nextSlot
    · subst c
      simp only [ite_true,hf]
    · by_cases hcz : c = 0
      · subst c
        simp only [ite_eq_right hcf,ite_true,hz]
      · simp only [ite_eq_right hcf,ite_eq_right hcz]
  rw [hcells] at hc
  let newShape := plug ctx (.cell tip state.base.nextSlot)
  have hjoin := CollapseView.join_model (CollapseView.collapse view tip).1 state.base.partition cells order newShape hc.1 hb.partition
  have hh : interpret cells newShape = interpret cells shape := by
    rw [hshape]
    simp only [newShape,interpret_plug,interpret,hf,hz]
  have hQ := PartitionIdentity.leaf_fringe state seen h cells order shape hm hb he
  have hnewQ : order.map cells = fringe (interpret cells newShape) := by rw [hh]; exact hQ
  have hhistory : Equiv (interpret cells newShape) h := by rw [hh]; exact he
  obtain ⟨_,_,_,_,hseen,_,_⟩ := hm.1
  refine ⟨PaperStoredRegistration.leaf_model (atZero state tip).state seen h cells order newShape
      hjoin.1 hnewQ hseen hjoin.2 hhistory,
    ⟨newShape,hjoin.1.certificate,hjoin.1.footprint,.cell (hend _) hb.positive⟩,?_⟩
  have hcost : (CollapseView.collapse view tip).2 ≤ 11 := by
    have hh := hc.2
    change (CollapseView.collapse view tip).2 ≤ 11 at hh
    exact hh
  change (CollapseView.collapse view tip).2+3 ≤ 14
  omega

theorem normalize_correct (state : LeafMachine.State α) (seen : List α) (h : Tree α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (tip : Nat)
    (hm : LeafMachine.Model state seen h)
    (hb : CertificateMachine.Model state.base cells order shape)
    (he : Equiv (interpret cells shape) h) (hd : CertificateLeafMap.Rep state.done shape)
    (ht : Ending shape tip) :
    LeafMachine.Model (normalize state tip).state seen h ∧
      PaperStoredRegistration.Cache (normalize state tip).state (normalize state tip).tip ∧
      (normalize state tip).charge ≤ 20 := by
  cases ht with
  | @cell shape tip slot tail =>
    obtain ⟨parent,born,hread⟩ := read_cell state.base.certificate.heap shape 0 0 tip _ hb.certificate.stored tail
    by_cases hz : slot = 0
    · subst slot
      have hh := zero_correct state seen h cells order shape tip hm hb he hd tail
      simp only [normalize,hread,ite_true]
      exact ⟨hh.1,hh.2.1,by omega⟩
    · have hp : 0 < slot := Nat.pos_of_ne_zero hz
      simp only [normalize,hread,ite_eq_right hz]
      exact ⟨hm,⟨shape,hb.certificate,hb.footprint,.cell tail hp⟩,by decide⟩
  | done _ v time =>
    have hread : state.base.certificate.heap tip = some ⟨0,0,.done v time⟩ := hb.certificate.stored
    simp only [normalize,hread]
    exact ⟨hm,⟨_,hb.certificate,hb.footprint,.done tip v time⟩,by decide⟩

end DynamicLexBFS.PaperCacheNormalize
