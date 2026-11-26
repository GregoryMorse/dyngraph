module
public import PaperWholeSpaceCorrection

@[expose] public section

/-! D4: the actual stored-order caller derives the boundary allocation/held
row bound from OLD invariants and the executed correction charge. The same
computed cutoff and suffix/residue input enter preparation and correction.
No correct next state, visit count, allocation count or space budget is input. -/
namespace DynamicLexBFS.PaperWholeSpaceCorrectionCore
open History Completion CertificateHeap PaperWholeSpacePrepare

theorem normalize_polynomial (size : Nat) :
    40*size+192+256*(90*size+16*(2*size+3)+93+1)≤65536*(size+1) := by
  omega

theorem normalize_bound (n events charge words graphSize : Nat)
    (vertices : n≤graphSize) (nodes : events≤2*graphSize+3)
    (cost : charge≤90*n+16*events+93) (space : words≤40*n+192+256*(charge+1)) :
    words≤65536*(graphSize+1) := by
  have chargeBound : charge≤90*graphSize+16*(2*graphSize+3)+93:=
    Nat.le_trans cost (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left 90 vertices) (Nat.mul_le_mul_left 16 nodes)) 93)
  have spaceBound : 40*n+192+256*(charge+1)≤
      40*graphSize+192+256*(90*graphSize+16*(2*graphSize+3)+93+1):=
    Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 40 vertices) 192)
      (Nat.mul_le_mul_left 256 (Nat.add_le_add_right chargeBound 1))
  exact Nat.le_trans space (Nat.le_trans spaceBound (normalize_polynomial graphSize))

theorem source_bound (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported source) (input : List Nat) (ins : Bool) (pivot y : Nat) :
    PaperWholeSpaceCorrection.words source done T supported input ins pivot y≤
      40*input.length+192+256*((StoredExecutable.correct source done T supported input ins pivot y).charge+1) := by
  let prepared:=StoredExecutable.prepare source done T supported input
  have counts:=PaperWholeSpacePrepareBound.prepared_counts source done T supported input
  have found:=PaperWholeSpacePrepareBound.fringe_counts source done T supported input
  have length : prepared.rows.length≤input.length:=by rw [counts.1];exact found.1
  have members : mass prepared.rows=input.length:=counts.2
  have held : retained input prepared.rows≤40*input.length+64:=by unfold retained;omega
  have allocated:=PaperWholeSpaceBoundaryBound.rebuild_bound prepared.view prepared.partition prepared.rows ins pivot y T
  have paid : (BoundarySeed.rebuild prepared.view prepared.partition prepared.rows ins pivot y T).charge≤
      (StoredExecutable.correct source done T supported input ins pivot y).charge:=by
    change _≤prepared.charge+(BoundarySeed.rebuild prepared.view prepared.partition prepared.rows ins pivot y T).charge+3
    omega
  change retained input prepared.rows+128+PaperWholeSpaceBoundary.rebuildAlloc
    prepared.view prepared.partition prepared.rows ins pivot y T≤_
  omega

theorem bound (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat) (V pre post : List Nat) (source : OrderCore.State Nat)
    (model : OrderCore.Model E r V (pre++pivot::post) source)
    (root : r∈V) (unique : V.Nodup) (closed : Closed E V)
    (target : y∈V) (keep : y∉pre++[pivot]) (changed : E pivot y= !ins)
    (supported : StoredExecutable.Supported source.machine.base) :
    let cutoff:=(source.globalOrder.position pivot).getD 0
    let input:=(StoredEnumeration.build source.globalOrder source.machine pivot (source.registered+1)).input
    PaperWholeSpaceCorrection.words source.machine.base source.machine.done cutoff supported input ins pivot y≤
      65536*(PaperTimeClausesModel.graphSize E V+1) := by
  let kept:=pre++[pivot]
  let T:=pre.length+1
  let input:=(StoredEnumeration.build source.globalOrder source.machine pivot (V.length+1)).input
  obtain ⟨cells,order,shape,base,recorded,doneRep⟩:=model.machine.2
  have enumeration:=StoredEnumeration.build_correct_cost source.globalOrder source.machine pre post pivot
    (run E 1 (pre++pivot::post) (Size.initial r V)) cells order shape (V.length+1)
    model.globalOrder model.machine base recorded
    (StoredEnumeration.recorded_fuel E r V (pre++pivot::post) (interpret cells shape) root recorded)
  have valid : Execution.Valid E r [] 1 (kept++post) (Size.initial r V):=by
    simpa only [kept,List.append_assoc,List.singleton_append] using model.rooted.2.2.2
  have replay : Equiv (interpret cells shape) (run E 1 (kept++post) (Size.initial r V)):=by
    simpa only [kept,List.append_assoc,List.singleton_append] using recorded
  have inputEq : input=post++(fringe (interpret cells shape)).flatten:=enumeration.2.1
  have prefixLength : kept.length=T:=by simp only [kept,T,List.length_append,List.length_singleton]
  have cutMembers:=StoredCutRestore.recorded_members E r V kept post source.machine.base cells order shape
    base root unique valid replay
  rw [StoredCut.cutCells_fringe,←inputEq] at cutMembers
  have cutRemaining:=StoredPrefix.cut_remaining E r V kept post (interpret cells shape)
    root unique (by simp [kept]) valid replay
  have inputLength : input.length=(remaining V kept).length:=
    (congrArg List.length cutMembers).symm.trans cutRemaining.length_eq
  have inputBound : input.length≤V.length:=by rw [inputLength];exact List.length_filter_le _ _
  have active : y∈(fringe (cut T (interpret cells shape))).flatten:=by
    rw [←prefixLength]
    exact cutRemaining.mem_iff.mpr ((mem_remaining V kept y).mpr ⟨target,keep⟩)
  have corrected:=StoredBoundary.correct_cost ins E r pivot y V pre post input source.machine.base source.machine.done
    cells order shape base doneRep root unique model.rooted.2.2.2 recorded inputEq active changed
  have same : StoredExecutable.correct source.machine.base source.machine.done T supported input ins pivot y=
      StoredBoundary.correct source.machine.base source.machine.done shape T base.certificate base.footprint input ins pivot y:=rfl
  have paid : (StoredExecutable.correct source.machine.base source.machine.done T supported input ins pivot y).charge≤
      90*input.length+16*EventCharge.laterEvents T (interpret cells shape)+93:=by
    rw [same];exact corrected.2
  have nodeCount:=(CertificateFootprint.allocated_perm source.machine.base.certificate shape base.certificate base.footprint).length_eq
  have events:=PaperWholeSpacePrepareCore.events_nodes cells T shape
  have nodes:=PaperCertificatePeakBound.model_bound E r V (pre++pivot::post) source model root unique closed
  have vertexBound : V.length≤PaperTimeClausesModel.graphSize E V:=by unfold PaperTimeClausesModel.graphSize;omega
  have actual:=source_bound source.machine.base source.machine.done T supported input ins pivot y
  have eventBound : EventCharge.laterEvents T (interpret cells shape)≤2*PaperTimeClausesModel.graphSize E V+3:=by
    apply Nat.le_trans ?_ nodes
    rw [nodeCount]
    exact events
  have cutoff:=GlobalOrder.pivot_position source.globalOrder pre post pivot model.globalOrder
  dsimp only
  simp only [model.registered,cutoff,Option.getD_some]
  change PaperWholeSpaceCorrection.words source.machine.base source.machine.done T supported input ins pivot y≤_
  exact normalize_bound _ _ _ _ _ (Nat.le_trans inputBound vertexBound) eventBound paid actual

theorem preparation_and_correction (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre post : List Nat) (source : OrderCore.State Nat)
    (model : OrderCore.Model E r V (pre++pivot::post) source)
    (root : r∈V) (unique : V.Nodup) (closed : Closed E V)
    (target : y∈V) (keep : y∉pre++[pivot]) (changed : E pivot y= !ins)
    (supported : StoredExecutable.Supported source.machine.base) :
    let cutoff:=(source.globalOrder.position pivot).getD 0
    let input:=(StoredEnumeration.build source.globalOrder source.machine pivot (source.registered+1)).input
    ∀ point,point∈PaperWholeSpacePrepare.points source.machine.base source.machine.done cutoff supported input →
      point+PaperWholeSpaceCorrection.words source.machine.base source.machine.done cutoff supported input ins pivot y≤
        131072*(PaperTimeClausesModel.graphSize E V+1) := by
  have preparation:=PaperWholeSpacePrepareCore.bound E r pivot V pre post source model root unique closed supported
  have correction:=bound ins E r pivot y V pre post source model root unique closed target keep changed supported
  dsimp only at preparation correction ⊢
  intro point member
  have first:=preparation point member
  omega

end DynamicLexBFS.PaperWholeSpaceCorrectionCore
