module
public import PaperWholeSpacePrepareCore
public import PaperWholeSpaceGraphBounds
public import PaperWholeSpaceEntryOccupancy

@[expose] public section

/-! LEX:complexity:certificate_space. The old replay determines the
reconstruction input and post-cut event volume. An arc edit changes the
size measure by at most one, with the endpoint universe already enlarged.
This is the conversion from correction's local bank charge to call size. -/
namespace DynamicLexBFS.PaperWholeSpaceCorrectionPoints
open History Completion CertificateHeap
open PaperTimeClausesModel (graphSize)

theorem correction_volume (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (source : OrderCore.State Nat)
    (model : OrderCore.Model E r V (pre++pivot::suffix) source)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (machine : CertificateMachine.Model source.machine.base cells order shape)
    (root : r∈V) (unique : V.Nodup) (closed : Closed E V)
    (history : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (inputEq : input=suffix++(fringe (interpret cells shape)).flatten) :
    input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1≤
      3*graphSize (Dynamic.update ins E pivot y) V+7 := by
  let kept := pre++[pivot]
  have valid : Execution.Valid E r [] 1 (kept++suffix) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using model.rooted.2.2.2
  have replay : Equiv (interpret cells shape) (History.run E 1 (kept++suffix) (Size.initial r V)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using history
  have cut := StoredCutRestore.recorded_members E r V kept suffix source.machine.base cells order shape machine root unique valid replay
  rw [StoredCut.cutCells_fringe,←inputEq] at cut
  have remaining := StoredPrefix.cut_remaining E r V kept suffix (interpret cells shape)
    root unique (by simp [kept]) valid replay
  have cutLength : input.length=(Completion.remaining V kept).length :=
    (congrArg List.length cut).symm.trans remaining.length_eq
  have inputLength : input.length≤V.length := by
    rw [cutLength]
    exact List.length_filter_le _ _
  have allocated := (CertificateFootprint.allocated_perm source.machine.base.certificate shape
    machine.certificate machine.footprint).length_eq
  have events := PaperWholeSpacePrepareCore.events_nodes cells (pre.length+1) shape
  have count := PaperCertificatePeakBound.model_bound E r V (pre++pivot::suffix) source model root unique closed
  have old := PaperWholeSpaceGraphBounds.old_graph ins E pivot y V unique
  have size : V.length≤graphSize E V := by unfold graphSize; omega
  omega

theorem correction_cap_at_edit_size
    (ins : Bool) (E : Nat → Nat → Bool) (pivot y : Nat) (V : List Nat) (unique : V.Nodup)
    (certificateKeys doneKeys volume point : Nat)
    (cert : certificateKeys≤27*graphSize E V+38)
    (done : doneKeys≤27*graphSize E V+38)
    (envelope : volume≤3*graphSize (Dynamic.update ins E pivot y) V+7)
    (measured : point≤128*(certificateKeys+doneKeys+272*volume+128)) :
    point≤280000*(graphSize (Dynamic.update ins E pivot y) V+1) := by
  have old := PaperWholeSpaceGraphBounds.old_graph ins E pivot y V unique
  omega

end DynamicLexBFS.PaperWholeSpaceCorrectionPoints
