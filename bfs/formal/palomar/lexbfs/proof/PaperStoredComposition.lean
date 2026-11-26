module
public import PaperFringeReconstruct
public import PaperBoundaryRebuild
public import PaperPrefixView
public import PaperDegrees

@[expose] public section

/-! S03.cost/maintenance, LEX:thm:complexity/LEX:lem:fringe:
the actual stored cut/correct/resume now has one composed full client meter.
No grouped cut, correct next state, scan multiplicity or total cost is an
input law. The actual graph invariant discharges all old selected bounds. -/
namespace DynamicLexBFS.PaperStoredComposition
open PaperVerifierMeter History CertificateHeap Completion IndexedCost
variable {α : Type} [DecidableEq α]

def reconstruct (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : StoredExecutable.Supported state) (input : List α) :
    Result (List (Nat × List α)) :=
  let leaves := PaperCutPreparation.leaves state done input
  let out := PaperFringeReconstruct.reconstruct (StoredExecutable.forest state T hs) leaves.value
  ⟨out.value,leaves.words+out.words+64,leaves.requests+out.requests⟩

omit [DecidableEq α] in
theorem reconstruct_refines (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : StoredExecutable.Supported state) (input : List α) :
    (reconstruct state done T hs input).value=(StoredExecutable.reconstruct state done T hs input).cells ∧
    units (reconstruct state done T hs input) ≤
      16384*((StoredExecutable.reconstruct state done T hs input).charge+1) := by
  have hl := PaperCutPreparation.leaves_refines state done input
  have hf := PaperFringeReconstruct.reconstruct_refines (StoredExecutable.forest state T hs)
    (LeafInput.prepare state done input).1
  have hc := LeafInput.prepare_charge state done input
  refine ⟨by simp only [reconstruct,hl.1,hf.1,StoredExecutable.reconstruct],?_⟩
  simp only [reconstruct,hl.1,StoredExecutable.reconstruct,units]
  simp only [units] at hl hf
  omega

def prepare (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : StoredExecutable.Supported state) (input : List α) :
    Result (CollapseView.State α × IndexedRefinement.State α × List (Nat × List α)) :=
  let found := reconstruct state done T hs input
  let drained := PaperCutPreparation.drain input state.partition
  let collected := PaperCutPreparation.collect found.value (CollapseView.ofMachine state done)
  ⟨(collected.value.1,drained.value,collected.value.2),
    found.words+drained.words+collected.words+64,found.requests+drained.requests+collected.requests⟩

theorem prepare_refines (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : StoredExecutable.Supported state) (input : List α) :
    (prepare state done T hs input).value=((StoredExecutable.prepare state done T hs input).view,
      (StoredExecutable.prepare state done T hs input).partition,(StoredExecutable.prepare state done T hs input).rows) ∧
    units (prepare state done T hs input) ≤ 32768*((StoredExecutable.prepare state done T hs input).charge+1) := by
  have hf := reconstruct_refines state done T hs input
  have hd := PaperCutPreparation.drain_refines input state.partition
  have hc := PaperCutPreparation.collect_refines (StoredExecutable.reconstruct state done T hs input).cells
    (CollapseView.ofMachine state done)
  refine ⟨?_,?_⟩
  · simp only [prepare,hf.1,hd.1,hc.1,StoredExecutable.prepare]
  · simp only [prepare,hf.1,StoredExecutable.prepare,units]
    simp only [units] at hf hd hc
    omega

def correct (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : StoredExecutable.Supported state) (input : List α) (ins : Bool) (pivot y : α) :
    Result (CertificateMachine.State α × CertificateLeafMap.Map α) :=
  let prepared := prepare state done T hs input
  let rebuilt := PaperBoundaryRebuild.rebuild prepared.value.1 prepared.value.2.1 prepared.value.2.2 ins pivot y T
  ⟨rebuilt.value,prepared.words+rebuilt.words+64,prepared.requests+rebuilt.requests⟩

theorem correct_refines (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : StoredExecutable.Supported state) (input : List α) (ins : Bool) (pivot y : α) :
    (correct state done T hs input ins pivot y).value=
      ((StoredExecutable.correct state done T hs input ins pivot y).state,
       (StoredExecutable.correct state done T hs input ins pivot y).done) ∧
    units (correct state done T hs input ins pivot y) ≤
      65536*((StoredExecutable.correct state done T hs input ins pivot y).charge+1) := by
  have hp := prepare_refines state done T hs input
  have hr := PaperBoundaryRebuild.rebuild_refines (StoredExecutable.prepare state done T hs input).view
    (StoredExecutable.prepare state done T hs input).partition (StoredExecutable.prepare state done T hs input).rows
    ins pivot y T
  refine ⟨by simp only [correct,hp.1,hr.1,StoredExecutable.correct],?_⟩
  simp only [correct,hp.1,StoredExecutable.correct,units]
  simp only [units] at hp hr
  omega

def coreUpdate (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : StoredExecutable.Supported state) (input : List α)
    (ins : Bool) (pivot y r : α) (position : α → Option Nat) (succ pred : α → List α) (fuel : Nat) :
    Result (List α × LeafMachine.State α) :=
  let repaired := correct state done T hs input ins pivot y
  let start : LeafMachine.State α := ⟨repaired.value.1,PrefixVisited.prefixFlag position T,repaired.value.2⟩
  let continued := PaperLeafFinish.finish succ pred r fuel (T+1) start
  ⟨continued.value,repaired.words+continued.words+64,repaired.requests+continued.requests⟩

theorem core_refines (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : StoredExecutable.Supported state) (input : List α)
    (ins : Bool) (pivot y r : α) (position : α → Option Nat) (succ pred : α → List α) (fuel : Nat) :
    (coreUpdate state done T hs input ins pivot y r position succ pred fuel).value=
      ((StoredExecutable.update state done T hs input ins pivot y r position succ pred fuel).suffix,
       (StoredExecutable.update state done T hs input ins pivot y r position succ pred fuel).state) ∧
    units (coreUpdate state done T hs input ins pivot y r position succ pred fuel) ≤
      262144*((StoredExecutable.update state done T hs input ins pivot y r position succ pred fuel).charge+1) := by
  have hr := correct_refines state done T hs input ins pivot y
  have hf := PaperLeafFinish.finish_refines succ pred r fuel (T+1)
    (StoredUpdate.start (StoredExecutable.correct state done T hs input ins pivot y) position T)
  dsimp only [StoredUpdate.start] at hf
  refine ⟨?_,?_⟩
  · simp only [coreUpdate,hr.1,StoredExecutable.update,StoredUpdate.start]
    exact hf.1
  · simp only [coreUpdate,hr.1,StoredExecutable.update,StoredUpdate.start,units]
    simp only [units] at hr hf
    omega

/-- The request substitution includes the derived two-index prefix view.
It does not copy or scan the retained prefix. -/
def update (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : StoredExecutable.Supported state) (input : List α)
    (ins : Bool) (pivot y r : α) (position : α → Option Nat) (succ pred : α → List α) (fuel : Nat) :
    Result (List α × LeafMachine.State α) :=
  PaperPrefixView.lift (coreUpdate state done T hs input ins pivot y r position succ pred fuel)

theorem update_refines (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : StoredExecutable.Supported state) (input : List α)
    (ins : Bool) (pivot y r : α) (position : α → Option Nat) (succ pred : α → List α) (fuel : Nat) :
    (update state done T hs input ins pivot y r position succ pred fuel).value=
      ((StoredExecutable.update state done T hs input ins pivot y r position succ pred fuel).suffix,
       (StoredExecutable.update state done T hs input ins pivot y r position succ pred fuel).state) ∧
    units (update state done T hs input ins pivot y r position succ pred fuel) ≤
      33554432*((StoredExecutable.update state done T hs input ins pivot y r position succ pred fuel).charge+1) := by
  have hc := core_refines state done T hs input ins pivot y r position succ pred fuel
  have hl := PaperPrefixView.lift_volume (coreUpdate state done T hs input ins pivot y r position succ pred fuel)
  exact ⟨hc.1,by change units (PaperPrefixView.lift _) ≤ _; omega⟩

/-- Exact manuscript boundary lemma for the actual costed correction. Cell
members are unordered sets (represented by permutations); branch kind/time,
ordered hit/miss children and empty children are preserved by Equiv. -/
theorem boundary_correct_client_bound (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre suffix input : List α) (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre++[pivot])
    (ha : E pivot y = !ins) (ho : RootedOrder E r V (pre++pivot::suffix))
    (hh : Equiv (interpret cells shape) (run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten) :
    let T := pre.length+1
    let supported : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let out := correct state done T supported input ins pivot y
    ∃ newCells newOrder newShape,
      CertificateMachine.Model out.value.1 newCells newOrder newShape ∧
      CertificateLeafMap.Rep out.value.2 newShape ∧
      interpret newCells newShape=Dynamic.amend ins pivot y T (cut T (interpret cells shape)) ∧
      Equiv (interpret newCells newShape)
        (run (Dynamic.update ins E pivot y) 1 (pre++[pivot]) (Size.initial r V)) ∧
      newOrder.map newCells=fringe (interpret newCells newShape) ∧
      units out ≤ 8388608*(input.length+EventCharge.laterEvents T (interpret cells shape)+1) := by
  let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
  have hv : Execution.Valid E r [] 1 ((pre++[pivot])++suffix) (Size.initial r V) := by
    simpa only [List.append_assoc,List.singleton_append] using ho.2.2.2
  have he : Equiv (interpret cells shape) (run E 1 ((pre++[pivot])++suffix) (Size.initial r V)) := by
    simpa only [List.append_assoc,List.singleton_append] using hh
  have hcut := StoredPrefix.cut_remaining E r V (pre++[pivot]) suffix (interpret cells shape)
    hr hn (by simp) hv he
  simp only [List.length_append,List.length_singleton] at hcut
  have hactive : y ∈ (fringe (cut (pre.length+1) (interpret cells shape))).flatten :=
    hcut.mem_iff.mpr ((mem_remaining V (pre++[pivot]) y).mpr ⟨hy,hkeep⟩)
  have hb := StoredBoundary.correct_cost ins E r pivot y V pre suffix input state done cells order shape
    hm hd hr hn ho.2.2.2 hh hi hactive ha
  obtain ⟨newCells,newShape,newOrder,hmnew,hdnew,hhistory,hrows⟩ := hb.1
  have hx : pivot ∉ pre := by
    intro hp
    exact (List.nodup_append.mp ho.2.1).2.2 pivot hp pivot (by simp) rfl
  have hpref := CellUpdate.corrected_equiv_prefix ins E r pivot y V pre suffix (interpret cells shape)
    hr hn hx ha hh
  have href := correct_refines state done (pre.length+1) hs input ins pivot y
  have heq : StoredExecutable.correct state done (pre.length+1) hs input ins pivot y=
      StoredBoundary.correct state done shape (pre.length+1) hm.certificate hm.footprint input ins pivot y := rfl
  rw [heq] at href
  dsimp only
  rw [href.1]
  refine ⟨newCells,newOrder,newShape,hmnew,hdnew,hhistory,?_,hrows,?_⟩
  · rw [hhistory]
    exact hpref
  · have hc := hb.2
    omega

theorem update_correct_client_bound (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre suffix input : List α) (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (position : α → Option Nat)
    (succ pred : α → List α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot])
    (ha : E pivot y = !ins) (ho : RootedOrder E r V (pre ++ pivot :: suffix))
    (hh : Equiv (interpret cells shape) (run E 1 (pre ++ pivot :: suffix) (Size.initial r V)))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre ++ pivot :: suffix))
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w=true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v=true)
    (hclosed : Closed (Dynamic.update ins E pivot y) V) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let Enew := Dynamic.update ins E pivot y
    let repairedHistory := Dynamic.amend ins pivot y T (cut T (interpret cells shape))
    let U := remaining V kept
    let supported : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let out := update state done T supported input ins pivot y r position succ pred V.length
    RootedOrder Enew r V (kept++out.value.1) ∧
    Terminal Enew r (kept++out.value.1) (run Enew (T+1) out.value.1 repairedHistory) ∧
    LeafMachine.Model out.value.2 (kept++out.value.1) (run Enew (T+1) out.value.1 repairedHistory) ∧
    (∃ newCells newOrder newShape, CertificateMachine.Model out.value.2.base newCells newOrder newShape ∧
      Equiv (interpret newCells newShape) (run Enew 1 (kept++out.value.1) (Size.initial r V)) ∧
      CertificateLeafMap.Rep out.value.2.done newShape ∧
      (CertificateFootprint.allocated out.value.2.base.certificate).length ≤ 2*(V.length+Size.arcs Enew V)+3) ∧
    (∃ marked, out.value.2.visited=PaperPrefixView.view position T marked) ∧
    units out ≤ 8589934592*(U.length+mass (fun v => (succ v).length) U+mass (fun v => (pred v).length) U) := by
  let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
  have href := update_refines state done (pre.length+1) hs input ins pivot y r position succ pred V.length
  have hcorrect := StoredUpdate.update_correct_cost ins E r pivot y V pre suffix input state done cells order shape
    position succ pred hm hd hr hn hy hkeep ha ho hh hi hp hsucc hsn hpred hclosed
  have hcharge := StoredUpdateBound.core_affected_charge ins E r pivot y V pre suffix input state done cells order shape
    position succ pred hm hd hr hn hy hkeep ha ho hh hi hp hsucc hsn hpred hclosed
  have hdegree := PaperDegrees.remaining_weight_le_successor_mass ins E pivot y V pre succ hn hsucc
  have hpositive := PaperDegrees.remaining_positive pivot y V pre hy hkeep
  have hview := PaperPrefixView.finish_represents succ pred r V.length (pre.length+2) (pre.length+1)
    position (StoredUpdate.start (StoredExecutable.correct state done (pre.length+1) hs input ins pivot y)
      position (pre.length+1)) (fun _ => false) rfl
  have heq : StoredExecutable.update state done (pre.length+1) hs input ins pivot y r position succ pred V.length=
      StoredUpdate.update state done shape (pre.length+1) hm.certificate hm.footprint input ins pivot y r position succ pred V.length := rfl
  rw [heq] at href
  dsimp only at hcorrect hcharge
  dsimp only
  rw [href.1]
  refine ⟨hcorrect.1,hcorrect.2.1,hcorrect.2.2.1,hcorrect.2.2.2.1,?_,?_⟩
  · rw [← heq]
    change ∃ marked, (LeafCompletion.finish succ pred r V.length ((pre.length+1)+1)
      (StoredUpdate.start (StoredExecutable.correct state done (pre.length+1) hs input ins pivot y)
        position (pre.length+1))).state.visited=PaperPrefixView.view position (pre.length+1) marked
    have hclock : (pre.length+1)+1=pre.length+2 := by omega
    rw [hclock]
    exact hview
  · omega

end DynamicLexBFS.PaperStoredComposition
