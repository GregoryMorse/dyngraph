module
public import PaperWholeSpacePrepare

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Actual continuation and held-row
footprints for cut preparation. The clear-frame count is related to its
executed deterministic charge; the recorded replay derives that charge.
Neither a total-space premise nor an expected-time inference is used. -/
namespace DynamicLexBFS.PaperWholeSpacePrepareBound
open History Completion CertificateHeap PaperWholeSpacePrepare

theorem collect_mass (rows : Rows) (state : CollapseView.State Nat) :
    mass (CutCollect.execute rows state).rows=mass rows := by
  induction rows generalizing state with
  | nil => rfl
  | cons row rest ih =>
    simp only [CutCollect.execute,mass,List.map_cons,List.sum_cons]
    exact congrArg (Nat.add row.2.length) (ih (CollapseView.collapse state row.1).1)

theorem collapse_frames (state : CollapseView.State Nat) (target : Nat) :
    ∀ point,point∈collapseFrames state target → point≤(CollapseView.collapse state target).2+1 := by
  cases found : state.stores.heap target with
  | none =>
    intro point member
    simp only [collapseFrames,found] at member
    have same : point=0:=List.mem_singleton.mp member
    subst point;omega
  | some node =>
    intro point member
    simp only [collapseFrames,found] at member
    rcases List.mem_append.mp member with inside | outside
    · have actual:=PaperWholeSpaceOwnedClear.clear_frames 0 state.nextNode target state.stores point inside
      have cost : (CollapseView.collapse state target).2=
          (CertificateReclaim.clear state.nextNode target state.stores).2+7:=by
        simp only [CollapseView.collapse,CertificateCollapse.collapse,found]
      omega
    · have same:=List.mem_singleton.mp outside
      subst point;omega

theorem collect_bound (frames : Nat) (rows : Rows) (state : CollapseView.State Nat) :
    ∀ point,point∈collectPoints frames rows state →
      collectWords point≤8*frames+16*(rows.length+mass rows+(CutCollect.execute rows state).charge)+64 := by
  induction rows generalizing frames state with
  | nil =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    exact Nat.le_refl _
  | cons row rest ih =>
    rcases row with ⟨target,C⟩
    let next:=(CollapseView.collapse state target).1
    have child:=ih (frames+1) next
    have size : mass ((target,C)::rest)=C.length+mass rest:=rfl
    have charge : (CutCollect.execute ((target,C)::rest) state).charge=
        (CollapseView.collapse state target).2+(CutCollect.execute rest next).charge+6:=rfl
    intro point member
    simp only [collectPoints,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
    rw [List.length_cons,size,charge]
    rcases member with rfl | tail
    · change 8*frames+64≤_
      omega
    · rcases tail with middle | same
      · rcases middle with clearing | recurse
        · obtain ⟨n,actual,same⟩:=List.mem_map.mp clearing
          subst point
          have bound:=collapse_frames state target n actual
          change 8*(frames+1+n)+64≤_
          omega
        · have bound:=child point recurse
          omega
      · subst point
        have length:=(CutCollect.rows_length ((target,C)::rest) state)
        have members:=collect_mass ((target,C)::rest) state
        change 8*frames+8*(CutCollect.execute ((target,C)::rest) state).rows.length+
          8*mass (CutCollect.execute ((target,C)::rest) state).rows+64≤_
        rw [length,members,List.length_cons,size]
        omega

theorem drain_bound (frames : Nat) (input : List Nat) (state : IndexedRefinement.State Nat) :
    ∀ point,point∈drainFrames frames input state → point≤frames+input.length := by
  induction input generalizing frames state with
  | nil =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    exact Nat.le_refl _
  | cons v rest ih =>
    cases found : (IndexedFront.pop state).1 with
    | none =>
      intro point member
      simp only [drainFrames,found,List.mem_singleton] at member
      subst point
      simp only [List.length_cons];omega
    | some pair =>
      have child:=ih (frames+1) (IndexedFront.pop state).2.1
      intro point member
      simp only [drainFrames,found,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
      simp only [List.length_cons]
      rcases member with rfl | tail
      · omega
      · rcases tail with recurse | same
        · have bound:=child point recurse;omega
        · subst point;omega

theorem insert_bound (frames target : Nat) (input : List Nat) (state : IndexedCells.State Nat) :
    ∀ point,point∈insertFrames frames target input state → point≤frames+input.length := by
  induction input generalizing frames state with
  | nil =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    exact Nat.le_refl _
  | cons v rest ih =>
    have child:=ih (frames+1) (IndexedCells.insert state v target).1
    intro point member
    simp only [insertFrames,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
    simp only [List.length_cons]
    rcases member with rfl | tail
    · omega
    · rcases tail with recurse | same
      · have bound:=child point recurse;omega
      · subst point;omega

theorem seed_bound (frames : Nat) (rows : Rows) (state : IndexedRefinement.State Nat) :
    ∀ point,point∈seedFrames frames rows state → point≤frames+rows.length+mass rows+1 := by
  induction rows generalizing frames state with
  | nil =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    change frames≤frames+0+0+1;omega
  | cons row rest ih =>
    rcases row with ⟨slot,C⟩
    have first:=insert_bound (frames+1) slot C state.members
    have child:=ih (frames+1) (IndexedSeed.appendCell state slot C).1
    intro point member
    simp only [seedFrames,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
    have size : mass ((slot,C)::rest)=C.length+mass rest:=rfl
    rw [List.length_cons,size]
    rcases member with rfl | tail
    · omega
    · rcases tail with middle | same
      · rcases middle with inserting | recurse
        · have bound:=first point inserting;omega
        · have bound:=child point recurse;omega
      · subst point;omega

theorem fringe_counts (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported source) (input : List Nat) :
    (StoredExecutable.reconstruct source done T supported input).cells.length≤input.length ∧
      mass (StoredExecutable.reconstruct source done T supported input).cells=input.length := by
  have actual:=PaperWholeSpaceGroups.reconstruct_points (StoredExecutable.forest source T supported)
    (LeafInput.prepare source done input).1
  have length:=PaperWholeSpaceGroups.leaf_input_length source done input
  constructor
  · change (FringeProgram.reconstruct _ _).cells.length≤input.length
    simpa only [length] using actual.1
  · change ((FringeProgram.reconstruct _ _).cells.map (fun row => row.2.length)).sum=input.length
    simpa only [length] using actual.2.1

theorem prepared_counts (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported source) (input : List Nat) :
    (StoredExecutable.prepare source done T supported input).rows.length=
      (StoredExecutable.reconstruct source done T supported input).cells.length ∧
    mass (StoredExecutable.prepare source done T supported input).rows=input.length := by
  exact ⟨CutCollect.rows_length _ _,(collect_mass _ _).trans (fringe_counts source done T supported input).2⟩

theorem bound (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported source) (input : List Nat) :
    ∀ point,point∈points source done T supported input →
      point≤4096*(input.length+(CertificateFootprint.allocated source.certificate).length+1)+
        16*(CutCollect.execute (StoredExecutable.reconstruct source done T supported input).cells
          (CollapseView.ofMachine source done)).charge := by
  let found:=(StoredExecutable.reconstruct source done T supported input).cells
  let view:=CollapseView.ofMachine source done
  let out:=StoredExecutable.prepare source done T supported input
  let held:=retained input found
  let N:=(CertificateFootprint.allocated source.certificate).length
  have counts:=fringe_counts source done T supported input
  have output:=prepared_counts source done T supported input
  have foundLength : found.length≤input.length:=counts.1
  have foundMass : mass found=input.length:=counts.2
  have outLength : out.rows.length≤input.length:=by rw [output.1];exact foundLength
  have outMass : mass out.rows=input.length:=output.2
  have heldBound : held≤40*input.length+64:=by unfold held retained;omega
  intro point member
  change point∈(((PaperWholeSpaceFringe.points source done T supported input).map
      (PaperWholeSpaceFringe.words source done T supported input)++
    (drainFrames 0 input source.partition).map (fun n => held+8*n+64))++
    (collectPoints 0 found view).map (fun p => held+collectWords p))++
    [held+16*out.rows.length+8*mass out.rows+64,
      16*input.length+16*out.rows.length+8*mass out.rows+64] at member
  change point≤4096*(input.length+N+1)+16*(CutCollect.execute found view).charge
  rcases List.mem_append.mp member with before | ending
  · rcases List.mem_append.mp before with before | collecting
    · rcases List.mem_append.mp before with fringe | draining
      · obtain ⟨p,actual,same⟩:=List.mem_map.mp fringe
        subst point
        have actualBound:=PaperWholeSpaceFringeBound.bound source done T supported input p actual
        change PaperWholeSpaceFringe.words source done T supported input p≤_
        omega
      · obtain ⟨p,actual,same⟩:=List.mem_map.mp draining
        subst point
        have actualBound:=drain_bound 0 input source.partition p actual
        omega
    · obtain ⟨p,actual,same⟩:=List.mem_map.mp collecting
      subst point
      have actualBound:=collect_bound 0 found view p actual
      omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ending
    rcases ending with rfl | rfl <;> omega

theorem recorded_charge (E : Nat → Nat → Bool) (r : Nat) (V pre suffix input : List Nat)
    (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model source cells order shape) (doneRep : CertificateLeafMap.Rep done shape)
    (root : r∈V) (unique : V.Nodup)
    (valid : Execution.Valid E r [] 1 (pre++suffix) (Size.initial r V))
    (recorded : Equiv (interpret cells shape) (run E 1 (pre++suffix) (Size.initial r V)))
    (enumerated : input=suffix++(fringe (interpret cells shape)).flatten)
    (supported : StoredExecutable.Supported source) :
    (CutCollect.execute (StoredExecutable.reconstruct source done pre.length supported input).cells
      (CollapseView.ofMachine source done)).charge≤
        56*input.length+16*EventCharge.laterEvents pre.length (interpret cells shape)+6 := by
  obtain ⟨_,_,checked⟩:=CutPending.prepare_correct_cost E r V pre suffix input source done cells order shape
    model doneRep root unique valid recorded enumerated
  have same : StoredExecutable.prepare source done pre.length supported input=
      CutPending.prepare source done shape pre.length model.certificate model.footprint input:=rfl
  have paid : (StoredExecutable.prepare source done pre.length supported input).charge≤
      56*input.length+16*EventCharge.laterEvents pre.length (interpret cells shape)+6:=by
    rw [same];exact checked.charge
  change (StoredExecutable.reconstruct source done pre.length supported input).charge+
    (IndexedDrain.drain input source.partition).2+
    (CutCollect.execute (StoredExecutable.reconstruct source done pre.length supported input).cells
      (CollapseView.ofMachine source done)).charge+4≤_ at paid
  omega

theorem recorded_bound (E : Nat → Nat → Bool) (r : Nat) (V pre suffix input : List Nat)
    (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model source cells order shape) (doneRep : CertificateLeafMap.Rep done shape)
    (root : r∈V) (unique : V.Nodup)
    (valid : Execution.Valid E r [] 1 (pre++suffix) (Size.initial r V))
    (recorded : Equiv (interpret cells shape) (run E 1 (pre++suffix) (Size.initial r V)))
    (enumerated : input=suffix++(fringe (interpret cells shape)).flatten)
    (supported : StoredExecutable.Supported source) :
    ∀ point,point∈points source done pre.length supported input →
      point≤8192*(input.length+(CertificateFootprint.allocated source.certificate).length+
        EventCharge.laterEvents pre.length (interpret cells shape)+1) := by
  have paid:=recorded_charge E r V pre suffix input source done cells order shape model doneRep
    root unique valid recorded enumerated supported
  intro point member
  have actual:=bound source done pre.length supported input point member
  omega

end DynamicLexBFS.PaperWholeSpacePrepareBound
