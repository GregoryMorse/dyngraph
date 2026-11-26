module
public import PaperHeadMean
public import PaperWholeSpaceClearPeak

@[expose] public section

/-! LEX:complexity:certificate_space. The head phase reads two positions
and, for an active deletion, reads the returned incoming row before
its predecessor scan. Observe exactly the position clients selected
by that branch. The graph and auxiliary tree have their own storage. -/
namespace DynamicLexBFS.PaperHeadMean
open PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperWholeSpaceCorrectionPoints (Within within_append)
open PaperCertificateSpaceModel (dictionaryWords)

def positionPoints {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (incoming : PaperRowWordModel.Native) (seed : PaperAffineHash.Seed width) (old : State) : List Nat :=
  let inspected := PaperTreeReadWord.inspect bits r y seed old.tree.tables
  let tested := test bits ins r x y seed old
  PaperWholeSpaceDictionary.programPoints seed (probe width bits x (inspected.value.1.1.getD r)) old.position ++
    if tested.value.1.1 ∧ !ins then
      let adjacent := PaperRequestProgram.run seed (PaperRowReadWord.program width bits y incoming) tested.value.2.incoming
      PaperWholeSpaceDictionary.programPoints seed
        (PaperPrefixScanWord.scan width bits tested.value.1.2 y adjacent.value.1 none) tested.value.2.position
    else [dictionaryWords tested.value.2.position]

theorem position_points_peak {width : Nat} (bits : Nat) (ins : Bool) (r x y maxRow : Nat)
    (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat)
    (model : CircularIndex.Model state rows)
    (position : PositionStore.Store Nat) (pr edges : List Entry) (ic : Cursor)
    (old : PaperAffineHash.Seed width → State)
    (posHeld : ∀ seed,PaperLinearDictionary.Model seed (old seed).position pr)
    (inHeld : ∀ seed,PaperLinearDictionary.Model seed (old seed).incoming edges)
    (inCursor : ∀ seed,(old seed).incoming.cursor=ic)
    (posRep : PaperPositionWordModel.Rep bits pr position)
    (inRep : PaperRowWordModel.Rep bits edges state) (inClosed : PaperRowWordModel.Closed bits state)
    (hw : 2*bits+2≤width) (yFits : y<2^bits)
    (inRoom : edges.length+2<2^(width-2)) (posRoom : pr.length+2*maxRow+2<2^(width-2))
    (rowBound : (PaperGraphRead.row state y).value.length≤maxRow) :
    ∀ seed, Within (128*(pr.length+2*maxRow+3))
      (positionPoints bits ins r x y (PaperRowWordModel.native state) seed (old seed)) := by
  have row := PaperRowReadWord.mean (width:=width) bits y edges state rows ic (fun seed => (old seed).incoming)
    inHeld inCursor inRep inClosed model hw yFits inRoom
  intro seed
  let inspected := PaperTreeReadWord.inspect bits r y seed (old seed).tree.tables
  let client := probe width bits x (inspected.value.1.1.getD r)
  let checked := test bits ins r x y seed (old seed)
  let probeView := meaning client (old seed).position.cursor pr
  have spec : probeView.records=pr ∧ probeView.calls=2 := ⟨rfl,rfl⟩
  have readRoom : pr.length+probeView.calls<2^(width-2) := by rw [spec.2]; omega
  have got := PaperWholeSpaceDictionaryProgram.correct_space (by omega : 2≤width)
    seed client (old seed).position pr (posHeld seed) readRoom
  have after : PaperLinearDictionary.Model seed checked.value.2.position pr := by
    have post := got.1
    change PaperLinearDictionary.Model seed (PaperRequestProgram.run seed client (old seed).position).value.2 probeView.records at post
    rw [spec.1] at post
    exact post
  change Within _ (PaperWholeSpaceDictionary.programPoints seed client (old seed).position ++
    if checked.value.1.1 ∧ !ins then _ else [dictionaryWords checked.value.2.position])
  apply within_append
  · intro point seen
    have bound := got.2.2 point seen
    change point≤128*(pr.length+probeView.calls+1) at bound
    rw [spec.2] at bound
    omega
  · split
    · let adjacent := PaperRequestProgram.run seed (PaperRowReadWord.program width bits y (PaperRowWordModel.native state))
        checked.value.2.incoming
      have observed : adjacent.value.1=(PaperGraphRead.row state y).value := (row.2.1 seed).2
      let scan := PaperPrefixScanWord.scan width bits checked.value.1.2 y adjacent.value.1 none
      have labels (v) (member : v∈adjacent.value.1) : v<2^bits := by
        rw [observed,←row.1.answer] at member
        exact row.1.values v member
      have scanned := PaperPrefixScanWord.scan_correct (width:=width) bits checked.value.1.2 y adjacent.value.1 none
        pr position checked.value.2.position.cursor posRep hw labels (by intro v eq; cases eq)
      have calls : (meaning scan checked.value.2.position.cursor pr).calls≤2*maxRow := by
        have bound := scanned.2.2.2.2
        change (meaning scan checked.value.2.position.cursor pr).calls≤2*adjacent.value.1.length at bound
        rw [observed] at bound
        omega
      intro point seen
      have bound := PaperWholeSpaceDictionaryProgram.program_bound (by omega : 2≤width) seed scan checked.value.2.position
        pr after (by omega) point seen
      omega
    · intro point seen
      rw [List.mem_singleton.mp seen]
      have room := PaperLinearDictionary.room_bits seed checked.value.2.position pr after (by omega) (by omega)
      have bound := (PaperCertificateSpaceDictionary.bound seed checked.value.2.position pr after (by omega)).1
      omega

end DynamicLexBFS.PaperHeadMean
