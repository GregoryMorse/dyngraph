module
public import PaperWholeSpaceGuardPeak
public import PaperWholeSpaceDispatchInert
public import PaperWholeSpaceEntryOccupancy
public import PaperWholeSpaceGraphBounds

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1500000

/-! LEX:complexity:certificate_space. Inert dispatch keeps the certificate
banks and positions returned by the paid guard while editing the two graph
indexes. No pivot lookup or certificate replay is on this branch. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open Completion PaperBankProgram PaperVerifierMeter
open PaperWholeSpaceGuardPeak (residentWords prelude prelude_peak)
open PaperWholeSpaceCorrectionPoints (Within)
open PaperTimeClausesModel (graphSize)

theorem inert_edit_certificate_frame {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperRawEntryProgram.State)
    (idle : (PaperRawEntryProgram.probe bits ins x y seed old.core.fields).value.1=true) :
    let checked := PaperRawEntryProgram.probe bits ins x y seed old.core.fields
    let published := (execute bits ins r x y seed old).value
    PaperWholeSpaceGuardPeak.certificate published.core.fields = PaperWholeSpaceGuardPeak.certificate checked.value.2 ∧
      published.core.fields.position=checked.value.2.position := by
  simp only [execute,idle,ite_true] <;> exact ⟨rfl,rfl⟩

theorem inert_dictionary_peak {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V order : List Nat) (source : PaperGrowingStored.State Nat)
    (root : r∈V) (unique : V.Nodup) (support : PaperGraphSupport.Support E V)
    (idle : (PaperFrontend.probe ins (E x y) source.bfs.base.base.base.core.globalOrder.position x y).idle=true)
    (data : PaperRawHistoryModel.Witness) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawHistoryModel.Represented bits seed data (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source data.records data.position bounds)
    (keys : PaperWholeSpaceEntry.OnlyCertificate bits (data.records .certificate))
    (limits : PaperRawDispatchMean.Limits width bits ins x y V order source data.records data.tree data.position) :
    ∀ seed,
      Within (24000*(graphSize (Dynamic.update ins E x y) V+1))
        (prelude bits ins x y seed (old seed).core.fields) ∧
      residentWords (execute bits ins r x y seed (old seed)).value.core.fields≤
        24000*(graphSize (Dynamic.update ins E x y) V+1) := by
  let fields := fun seed => (old seed).core.fields
  let graph := source.graph
  let pos := source.bfs.base.base.base.core.globalOrder.position
  let tree := source.bfs.base.base.tree
  let sample := PaperAffineHash.sample width 0 0
  have occupied := PaperWholeSpaceEntry.occupied_banks (width:=width) bits E r V order source data.records
    data.position bounds inv keys root unique support (fun bank => ((hold sample).fields.banks bank).1.words)
  have cert := occupied .certificate
  have done := occupied .done
  have posKeys := inv.positionCount
  have closed := PaperGraphSupport.support_closed E V support
  have selected := inv.logical.2.1.core.core.core.core.rooted
  have included : order ⊆ V := fun v member =>
    Completion.reachable_in E r V closed root v ((selected.2.2.1 v).mpr member)
  have length := selected.2.1.length_le_of_subset included
  have graphComparison := PaperWholeSpaceGraphBounds.old_graph ins E x y V unique
  have graphSizeV : V.length≤graphSize E V := by unfold graphSize; omega
  have hw : 2*bits+2≤width := by have h := limits.width_room; omega
  have hx := PaperMemberWordModel.vertex_bound bits x limits.x_label
  have hy := PaperMemberWordModel.vertex_bound bits y limits.y_label
  have outRoom : (data.records .outgoing).length+1<2^(width-2) := by
    have h := limits.dictionary_room .outgoing
    omega
  have certRoom : (data.records .certificate).length<2^(width-2) := by
    have h := limits.dictionary_room .certificate
    omega
  have doneRoom : (data.records .done).length<2^(width-2) := by
    have h := limits.dictionary_room .done
    omega
  have positionRoom : data.position.length+1<2^(width-2) := by
    have h := limits.position_room
    omega
  have incoming := (PaperWholeSpaceEntry.raw inv).machine.outgoing
  have peak := prelude_peak bits ins E x y tree graph pos inv.logical.1 bounds data.tree data.treeCursor
    data.position data.positionCursor data.records data.cursors fields (fun seed => (hold seed).fields)
    inv.position incoming hw hx hy outRoom positionRoom certRoom doneRoom
  obtain ⟨_,_,replies,_⟩ := PaperRawEntryProbe.correct_mean bits ins E x y tree graph pos inv.logical.1 bounds
    data.tree data.treeCursor data.position data.positionCursor data.records data.cursors fields
    (fun seed => (hold seed).fields) inv.position incoming hw hx hy outRoom positionRoom
  have fits : 128*(data.position.length+(data.records .certificate).length+(data.records .done).length+4) ≤
      24000*(graphSize (Dynamic.update ins E x y) V+1) := by omega
  intro seed
  refine ⟨PaperWholeSpaceCorrectionPoints.within_mono (peak seed) fits,?_⟩
  let checked := PaperRawEntryProgram.probe bits ins x y seed (fields seed)
  have selected : checked.value.1=true := (replies seed).2.trans idle
  have after := inert_edit_certificate_frame bits ins r x y seed (old seed) selected
  have same : residentWords (execute bits ins r x y seed (old seed)).value.core.fields=residentWords checked.value.2 := by
    unfold residentWords
    rw [after.1,after.2]
  rw [same]
  apply Nat.le_trans (peak seed _ ?_) fits
  unfold prelude
  change _ ∈ (PaperWholeSpaceGuardPeak.guard bits ins x y seed (fields seed) ++
    if checked.value.1 then [residentWords checked.value.2] else PaperWholeSpaceGuardPeak.positionPoints bits x seed checked.value.2)
  rw [selected]
  exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))

end DynamicLexBFS.PaperWholeSpaceDispatch
