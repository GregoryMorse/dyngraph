module
public import PaperWholeSpaceCollectPeak
public import PaperBoundaryApplyMean

@[expose] public section

set_option maxHeartbeats 2500000

/-! LEX:lem:correction and LEX:complexity:certificate_space. The observed
boundary event selects the same subtree as the actual query. A split only
forks after the subtree release. Keep both banks through its requests. -/
namespace DynamicLexBFS.PaperWholeSpaceCorrectionPoints
open History CertificateHeap CertificateContext PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperLeafFringeMean

theorem surgery_peak {width : Nat} (bits : Nat) (state : CollapseView.State Nat)
    (partition : IndexedRefinement.State Nat) (cells : Nat → List Nat) (ctx : Context Nat) (fragment : Shape Nat)
    (ins : Bool) (pivot y time : Nat) (event : MemberLists.CellEvent Nat)
    (model : CollapseView.Model state cells (plug ctx fragment))
    (embedded : interpret cells fragment=embed pivot time event) (side : BoundaryLocal.Side ins y event)
    (records live : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records live cc dc (old seed))
    (rep : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (closed : PaperMachineWord.Closed bits (CollapseView.join state partition))
    (doneRep : PaperPositionWordModel.Rep bits live state.stores.done)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (nextRoom : state.nextNode+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (state.nextSlot+2)) (px : pivot<2^bits) (tm : time<2^bits)
    (room : records.length+64<2^(width-2)) (doneRoom : live.length+16<2^(width-2)) :
    ∀ seed, Within (128*(records.length+live.length+64))
      (surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed (old seed)) := by
  have listCorrect := BoundaryLists.edit_correct_cost ins y event
  have members : (MemberLists.contents (BoundaryLists.edit ins y event).1).Perm (vertices (interpret cells fragment)) := by
    rw [listCorrect.1,embedded,embed_vertices]
    exact BoundaryLocal.edit_preserves ins y event side
  have collapsed := CollapseView.collapse_correct_cost state cells ctx fragment _ model members
  have target : root fragment<2^bits := Nat.lt_trans
    (model.stored.bounded (root fragment) ((mem_handles_plug ctx fragment _).mpr (Or.inr (root_member fragment))))
    (by change state.nextNode<2^bits; omega)
  have slot := PaperMemberWordModel.cell_bound bits state.nextSlot closed.slot
  let next := fun seed => (PaperCollapseMean.collapse bits state.nextNode (root fragment) state.nextSlot seed (old seed)).value
  obtain ⟨nr,nd,nc,ndc,returned,post,_⟩ := PaperCollapseMean.collapse_mean bits state.nextNode (root fragment)
    state.nextSlot state.stores records live cc dc old hold ⟨rep.certificate,rep.map,doneRep⟩ closed.certificate
    (by omega) size target slot (by omega) doneRoom
  have grew : nr.length≤records.length+8 := post.certificate_length
  have shrank : nd.length≤live.length := post.done_length
  let middle := (CollapseView.collapse state (root fragment)).1
  have middleRep : PaperMachineWord.Rep bits nr (CollapseView.join middle partition) :=
    ⟨PaperCutMeanDomains.partition_frame bits records nr partition rep.partition size post.frame,
      post.represented.heap,post.represented.cell⟩
  have middleClosed : PaperMachineWord.Closed bits (CollapseView.join middle partition) :=
    ⟨closed.partition,closed.cells,post.heap_closed,
      PaperBoundaryQuery.model_cell_closed bits middle _ _ collapsed.1 (by change state.nextNode<2^bits; omega),
      by change state.nextNode<2^bits; omega,(PaperBoundarySurgeryMean.cell_next bits state.nextSlot slotRoom).2⟩
  intro seed
  unfold surgery
  dsimp only
  apply within_append (within_mono
    (collapse_peak bits state.nextNode (root fragment) state.nextSlot state.stores records live cc dc old hold
      ⟨rep.certificate,rep.map,doneRep⟩ closed.certificate (by omega) size target slot (by omega) doneRoom seed)
    (by omega))
  cases answer : (PaperBoundaryRows.edit ins y event).value with
  | unsplit _ =>
    intro point seen
    change point ∈ [resident (next seed)] at seen
    rw [List.mem_singleton.mp seen]
    have peak := resident_peak seed (next seed) nr nd nc ndc (returned seed) (by omega) (by omega) (by omega)
    omega
  | split _ _ =>
    let client := PaperBoundaryForkMean.program width bits state.nextNode (state.nextSlot+1) (root fragment)
      state.nextSlot pivot time
    have requests : (meaning client nc nr).calls≤30 :=
      (PaperBoundaryForkMean.program_correct (width:=width) bits (root fragment) state.nextSlot pivot time middle
        partition nr nd nc middleRep middleClosed post.represented.done (returned seed).certificate.words
        hw size target slot (by change state.nextNode+2<2^bits; exact nextRoom) slotRoom px tm).2.2.2
    intro point seen
    change point ∈ certificate seed client (next seed) at seen
    have peak := certificate_peak seed (next seed) client nr nd nc ndc (returned seed) (by omega)
      30 requests (by omega) (by omega) point seen
    omega

theorem apply_peak {width : Nat} (bits : Nat) (state : CollapseView.State Nat)
    (partition : IndexedRefinement.State Nat) (cells : Nat → List Nat) (shape : Shape Nat)
    (ins : Bool) (pivot y time : Nat) (A : Nat → Bool) (model : CollapseView.Model state cells shape)
    (classification : BoundaryClassified.Classified pivot time A (interpret cells shape))
    (active : y∈(fringe (interpret cells shape)).flatten) (edge : A y = !ins)
    (records live : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records live cc dc (old seed))
    (rep : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (closed : PaperMachineWord.Closed bits (CollapseView.join state partition))
    (doneRep : PaperPositionWordModel.Rep bits live state.stores.done)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (nextRoom : state.nextNode+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (state.nextSlot+2)) (px : pivot<2^bits) (tm : time<2^bits)
    (room : records.length+64<2^(width-2)) (doneRoom : live.length+16<2^(width-2)) :
    let rows := CutContext.liveCells cells shape
    ∀ seed, Within (128*(records.length+live.length+64))
      (match PaperBoundaryQuery.source state rows pivot y time with
       | none => [resident (old seed)]
       | some ((handle,event),_) => surgery bits state.nextNode state.nextSlot handle ins pivot y time event seed (old seed)) := by
  let rows := CutContext.liveCells cells shape
  obtain ⟨ctx,fragment,event,shaped,embedded,inEvent,member,_,located,_⟩ :=
    BoundaryLocate.locate_correct_cost state cells shape pivot y time A model classification active
  have localModel : CollapseView.Model state cells (plug ctx fragment) := shaped ▸ model
  have side := BoundaryClassified.event_side ins A y event inEvent member edge
  have slots := BoundarySlots.read_correct_cost state cells ctx fragment pivot time event localModel embedded
  have source : PaperBoundaryQuery.source state rows pivot y time=some ((root fragment,event),CertificateHeap.slots fragment) := by
    unfold PaperBoundaryQuery.source
    rw [(PaperBoundaryLocate.locate_refines state rows pivot y time).1,
      show (BoundaryLocate.locate state rows pivot y time).1=some (root fragment,event) from located]
    simp only [Option.map_some,(PaperBoundaryLocate.slots_refines state (root fragment)).1,slots.1]
  dsimp only
  rw [source]
  exact surgery_peak bits state partition cells ctx fragment ins pivot y time event localModel embedded side records live cc dc
    old hold rep closed doneRep hw size nextRoom slotRoom px tm room doneRoom

end DynamicLexBFS.PaperWholeSpaceCorrectionPoints
