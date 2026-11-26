module
public import PaperCertificatePeakReclaim

@[expose] public section

/-! D4: compose the actual cut, at most one boundary fork, and resumed
recording. All bounds count every present node, including detached nodes.
Only certificate validity is required; no desired peak or visit budget is
an input. Member, map and temporary word storage is a separate obligation. -/
namespace DynamicLexBFS.PaperCertificatePeakSource
open History CertificateHeap PaperCertificatePeakProgram PaperCertificatePeakBasic

theorem below_count (points : List Snapshot) (upper : Snapshot) (checked : Below points upper) :
    ∀ point,point∈points → bounded point ∧ nodes point≤nodes upper := by
  intro point member
  obtain ⟨bound,limit,sub⟩:=checked point member
  exact ⟨bound,count_mono point upper limit sub⟩

theorem surgery_bound (state : CollapseView.State Nat) (target : Nat) (ins : Bool) (pivot y time : Nat)
    (event : MemberLists.CellEvent Nat) (bound : CertificateRecord.StoreBound (CollapseView.certificate state)) :
    let final:=(BoundaryLocal.surgery state target ins pivot y time event).state
    CertificateRecord.StoreBound (CollapseView.certificate final) ∧
      nodes (observe (CollapseView.certificate final))≤nodes (observe (CollapseView.certificate state))+2 ∧
      ∀ point,point∈surgery state target ins pivot y time event →
        bounded point ∧ nodes point≤nodes (observe (CollapseView.certificate state))+2 := by
  let cleared:=(CollapseView.collapse state target).1
  have cut:=PaperCertificatePeakReclaim.collapse state target bound
  have smaller : nodes (observe (CollapseView.certificate cleared))≤nodes (observe (CollapseView.certificate state)):=
    count_mono _ _ (Nat.le_refl _) cut.2.1
  have cutPeak:=below_count _ _ cut.2.2
  cases held : (BoundaryLists.edit ins y event).1 with
  | unsplit C =>
    simp only [BoundaryLocal.surgery,PaperCertificatePeakProgram.surgery,held]
    refine ⟨cut.1,by change nodes (observe (CollapseView.certificate cleared))≤_;omega,?_⟩
    intro point member
    have checked:=cutPeak point member
    exact ⟨checked.1,by omega⟩
  | split H M =>
    have grow:=PaperCertificatePeakRecord.fork_growth (CollapseView.certificate cleared) target (.hit pivot) time
      (.cell cleared.nextSlot) (.cell state.nextSlot) cut.1
    have finalCount:=PaperCertificatePeakRecord.fork_count (CollapseView.certificate cleared) target (.hit pivot) time
      (.cell cleared.nextSlot) (.cell state.nextSlot) cut.1
    have recording:=below_count _ _ grow.2
    change nodes (observe (CertificateRecord.fork (CollapseView.certificate cleared) target (.hit pivot) time
      (.cell cleared.nextSlot) (.cell state.nextSlot)).1)≤nodes (observe (CollapseView.certificate cleared))+2 at finalCount
    simp only [BoundaryLocal.surgery,PaperCertificatePeakProgram.surgery,held]
    refine ⟨grow.1.bounded,by change nodes (observe (CertificateRecord.fork (CollapseView.certificate cleared) target (.hit pivot) time
      (.cell cleared.nextSlot) (.cell state.nextSlot)).1)≤_;omega,?_⟩
    intro point member
    rcases List.mem_append.mp member with h | h
    · have checked:=cutPeak point h
      exact ⟨checked.1,by omega⟩
    · have checked:=recording point h
      exact ⟨checked.1,by omega⟩

theorem assemble_bound (state : CollapseView.State Nat) (rows : List (Nat × List Nat)) (ins : Bool) (pivot y time : Nat)
    (bound : CertificateRecord.StoreBound (CollapseView.certificate state)) :
    let final:=(BoundaryAssemble.assemble state rows ins pivot y time).state
    CertificateRecord.StoreBound (CollapseView.certificate final) ∧
      nodes (observe (CollapseView.certificate final))≤nodes (observe (CollapseView.certificate state))+2 ∧
      ∀ point,point∈assemble state rows ins pivot y time →
        bounded point ∧ nodes point≤nodes (observe (CollapseView.certificate state))+2 := by
  cases found : (BoundaryLocate.locate state rows pivot y time).1 with
  | none =>
    simp only [BoundaryAssemble.assemble,PaperCertificatePeakProgram.assemble,found]
    refine ⟨bound,by omega,?_⟩
    intro point member
    have same:=List.mem_singleton.mp member
    subst point
    exact ⟨bound,by omega⟩
  | some pair =>
    rcases pair with ⟨target,event⟩
    simpa only [BoundaryAssemble.assemble,PaperCertificatePeakProgram.assemble,found] using
      surgery_bound state target ins pivot y time event bound

theorem update_bound (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported state) (input : List Nat) (ins : Bool) (pivot y r : Nat)
    (position : Nat → Option Nat) (succ pred : Nat → List Nat) (fuel : Nat) :
    let final:=StoredExecutable.update state done T supported input ins pivot y r position succ pred fuel
    ∀ point,point∈PaperCertificatePeakProgram.update state done T supported input ins pivot y r position succ pred fuel →
      bounded point ∧ nodes point≤(CertificateFootprint.allocated state.certificate).length+
        (CertificateFootprint.allocated final.state.base.certificate).length+2 := by
  dsimp only
  have supportCopy:=supported
  obtain ⟨shape,valid,_⟩:=supportCopy
  let found:=StoredExecutable.reconstruct state done T supported input
  let prepared:=StoredExecutable.prepare state done T supported input
  let repaired:=StoredExecutable.correct state done T supported input ins pivot y
  have collected:=PaperCertificatePeakReclaim.collect found.cells (CollapseView.ofMachine state done) valid.allocated
  have preparedBound : CertificateRecord.StoreBound (CollapseView.certificate prepared.view):=collected.1
  have preparedCount : nodes (observe (CollapseView.certificate prepared.view))≤nodes (observe state.certificate):=by
    apply count_mono _ _ _ collected.2.1
    change (CutCollect.execute found.cells (CollapseView.ofMachine state done)).state.nextNode≤state.certificate.next
    rw [CutCollect.state_eq,CutLoop.next_node]
    exact Nat.le_refl _
  have cutPeak:=below_count _ _ collected.2.2
  have fixed:=assemble_bound prepared.view prepared.rows ins pivot y T preparedBound
  have repairBound : CertificateRecord.StoreBound repaired.state.certificate:=fixed.1
  have repairPeak:=fixed.2.2
  have resumed:=PaperCertificatePeakGrow.finish succ pred r fuel (T+1) (StoredUpdate.start repaired position T) repairBound
  have resumePeak:=below_count _ _ resumed.2
  intro point member
  change point∈(collect found.cells (CollapseView.ofMachine state done)++assemble prepared.view prepared.rows ins pivot y T)++
    PaperCertificatePeakProgram.finish succ pred r fuel (T+1) (StoredUpdate.start repaired position T) at member
  change bounded point ∧ nodes point≤nodes (observe state.certificate)+
    nodes (observe (LeafCompletion.finish succ pred r fuel (T+1) (StoredUpdate.start repaired position T)).state.base.certificate)+2
  rcases List.mem_append.mp member with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨pointBound,pointCount⟩:=cutPeak point h
      change nodes point≤nodes (observe state.certificate) at pointCount
      exact ⟨pointBound,by omega⟩
    · have checked:=repairPeak point h
      exact ⟨checked.1,by omega⟩
  · have checked:=resumePeak point h
    exact ⟨checked.1,by omega⟩

end DynamicLexBFS.PaperCertificatePeakSource
