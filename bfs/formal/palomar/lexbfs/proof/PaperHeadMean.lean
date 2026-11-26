module
public import PaperActiveSuffixEntry

@[expose] public section

set_option maxRecDepth 2048

/-! D2 / S04.expectation; LEX:thm:complexity, LEX:complexity:probability
and LEX:lem:aux. Execute the head tests and conditional stored predecessor
scan using the existing dictionary clients. No new encoding or dictionary
implementation is introduced. The bounded test reads are paid, including
the default-parent position read. Logical record lists are proof data. -/
namespace DynamicLexBFS.PaperHeadMean
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperTreeWordState PaperTreeCallGrowth

structure State where
  tree : PaperTreeWordState.State
  position : PaperLinearDictionary.State
  incoming : PaperLinearDictionary.State

structure Frame {width : Nat} (bits : Nat) (seed : PaperAffineHash.Seed width)
    (records : Records) (c : Cursors) (positions : List Entry) (pc : Cursor)
    (edges : List Entry) (ic : Cursor) (out : State) (tree : CircularTree.State Nat)
    (bounds : Nat → Option Nat) : Prop where
  tree : Post bits seed records c out.tree tree (fun _ => false) (fun _ => false) bounds
  position : PaperLinearDictionary.Model seed out.position positions
  position_cursor : out.position.cursor=pc
  incoming : PaperLinearDictionary.Model seed out.incoming edges
  incoming_cursor : out.incoming.cursor=ic

def probe (width bits x p : Nat) : Program width (Nat × Nat) :=
  PaperRequestBind.bind (PaperPrefixScanWord.read width bits x) (fun a =>
    PaperRequestBind.bind (PaperPrefixScanWord.read width bits p) (fun b =>
      .halt (a.getD 0,b.getD 0) 128))

theorem probe_meaning {width : Nat} (bits x p : Nat) (positions : List Entry)
    (position : PositionStore.Store Nat) (pc : Cursor)
    (hm : PaperPositionWordModel.Rep bits positions position)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hp : p<2^bits) :
    meaning (probe width bits x p) pc positions=
      ⟨((position x).getD 0,(position p).getD 0),positions,
        PaperLinearPolicy.choose (PaperLinearPolicy.choose pc positions.length) positions.length,256,2⟩ := by
  have a := PaperPrefixScanWord.read_correct bits x positions position pc hm hw hx
  have b := PaperPrefixScanWord.read_correct bits p positions position
    (PaperLinearPolicy.choose pc positions.length) hm hw hp
  simp only [probe,PaperRequestBind.meaning_bind,a,b,meaning]

def testValue (ins : Bool) (r x : Nat) (raw : Option Nat) (real : Bool) (T rank : Nat) : Bool :=
  if ins then match raw with
    | none => true
    | some p => decide (T<if p=r then 1 else rank)
  else decide (raw=some x ∨ (x=r ∧ real=true))

def test {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (seed : PaperAffineHash.Seed width) (old : State) : PaperVerifierMeter.Result ((Bool × Nat) × State) :=
  let inspected := PaperTreeReadWord.inspect bits r y seed old.tree.tables
  let found := run seed (probe width bits x (inspected.value.1.1.getD r)) old.position
  let answer := testValue ins r x inspected.value.1.1 inspected.value.1.2 found.value.1.1 found.value.1.2
  ⟨((answer,found.value.1.1),⟨⟨inspected.value.2,old.tree.side⟩,found.value.2,old.incoming⟩),
    PaperVerifierMeter.units inspected+PaperVerifierMeter.units found+128,0⟩

def sourceTest (ins : Bool) (r x y : Nat) (position : PositionStore.Store Nat)
    (tree : CircularTree.State Nat) : Bool :=
  if ins then CircularHeadTests.insertTest r position ((position x).getD 0) tree y
  else decide (CircularHeadTests.deleteTest r tree x y)

theorem test_value (ins : Bool) (r x y : Nat) (position : PositionStore.Store Nat)
    (tree : CircularTree.State Nat) :
    testValue ins r x (tree.parent y) (CircularTree.rootEdge r tree y)
      ((position x).getD 0) ((position ((tree.parent y).getD r)).getD 0)=
      sourceTest ins r x y position tree := by
  cases ins <;> cases hp : tree.parent y <;>
    simp only [testValue,sourceTest,CircularHeadTests.insertTest,CircularHeadTests.deleteTest,
      Bool.false_eq_true,ite_false,ite_true,hp,Option.getD_some]

theorem test_mean {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (tree : CircularTree.State Nat) (position : PositionStore.Store Nat) (bounds : Nat → Option Nat)
    (records : Records) (c : Cursors) (positions edges : List Entry) (pc ic : Cursor)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Frame bits seed records c positions pc edges ic (old seed) tree bounds)
    (hposition : PaperPositionWordModel.Rep bits positions position)
    (hclosed : Closed bits tree (fun _ => false) (fun _ => false) bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hr : r<2^bits) (hx : x<2^bits) (hy : y<2^bits)
    (hroom : Room width records 1) (proom : positions.length+2<2^(width-2)) :
    let nc := PaperTreeReadWord.inspected c records
    let npc := PaperLinearPolicy.choose (PaperLinearPolicy.choose pc positions.length) positions.length
    (∀ seed,Frame bits seed records nc positions npc edges ic
      (test bits ins r x y seed (old seed)).value.2 tree bounds ∧
      (test bits ins r x y seed (old seed)).value.1=(sourceTest ins r x y position tree,(position x).getD 0)) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (test bits ins r x y seed (old seed)))≤
      16777216*PaperAffineHash.samples width := by
  let anchor := PaperAffineHash.sample width 0 0
  let a := fun seed => PaperTreeReadWord.inspect bits r y seed (old seed).tree.tables
  have ha := PaperTreeReadWord.inspect_correct_mean bits r y tree (fun _ => false) (fun _ => false) bounds
    records c (fun seed => (old seed).tree.tables) (fun seed => (hold seed).tree.dictionaries)
    (fun seed => (hold seed).tree.control) (hold anchor).tree.represented hw hb hr hy hroom
  have hp : (tree.parent y).getD r<2^bits := by
    cases he : tree.parent y with
    | none => exact hr
    | some p =>
      exact hclosed.scalar .parent y p hy he
  let client := probe width bits x ((tree.parent y).getD r)
  have spec := probe_meaning (width:=width) bits x ((tree.parent y).getD r) positions position pc hposition (by omega) hx hp
  have hd := PaperRequestMean.correct_mean (by omega : 2≤width) client (fun seed => (old seed).position)
    pc positions (fun seed => (hold seed).position) (fun seed => (hold seed).position_cursor)
    (by rw [spec];exact proom)
  have execution : ∀ seed,test bits ins r x y seed (old seed)=
      let found := run seed client (old seed).position
      ⟨((sourceTest ins r x y position tree,(position x).getD 0),
        ⟨⟨(a seed).value.2,(old seed).tree.side⟩,found.value.2,(old seed).incoming⟩),
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units found+128,0⟩ := by
    intro seed
    have h := hd.1 seed
    rw [spec] at h
    dsimp only [test]
    have inspected : (a seed).value.1=(tree.parent y,CircularTree.rootEdge r tree y) := (ha.1 seed).2.2
    change (let found := run seed (probe width bits x ((a seed).value.1.1.getD r)) (old seed).position
      ;(⟨((testValue ins r x (a seed).value.1.1 (a seed).value.1.2 found.value.1.1 found.value.1.2,found.value.1.1),
        ⟨⟨(a seed).value.2,(old seed).tree.side⟩,found.value.2,(old seed).incoming⟩),
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units found+128,0⟩ :
        PaperVerifierMeter.Result ((Bool × Nat) × State)))=_
    rw [inspected]
    dsimp only
    change (let found := run seed client (old seed).position; _)=_
    rw [h.2.1,test_value]
  refine ⟨?_,?_⟩
  · intro seed
    have h := hd.1 seed
    rw [spec] at h
    rw [execution seed]
    refine ⟨⟨⟨(ha.1 seed).1,(ha.1 seed).2.1,(hold seed).tree.represented,(hold seed).tree.native⟩,
      h.1,h.2.2,(hold seed).incoming,(hold seed).incoming_cursor⟩,rfl⟩
  · have meanB : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed).position))≤
        1048576*PaperAffineHash.samples width := by
      have h := hd.2
      rw [spec] at h
      exact Nat.le_trans h (Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 256+262144*(2+1)≤1048576))
    have he : (fun seed => PaperVerifierMeter.units (test bits ins r x y seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (run seed client (old seed).position)+128) := by
      funext seed
      exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have h : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤4194304*PaperAffineHash.samples width := ha.2
    omega

def run {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (incomingSide : PaperRowWordModel.Native) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result State :=
  let checked := test bits ins r x y seed old
  let next := checked.value.2
  if checked.value.1.1 then
    if ins then
      let changed := PaperTreeReparentWord.reparent bits r x y seed next.tree.tables next.tree.side
      ⟨⟨changed.value,next.position,next.incoming⟩,PaperVerifierMeter.units checked+PaperVerifierMeter.units changed+128,0⟩
    else
      let adjacent := PaperRequestProgram.run seed (PaperRowReadWord.program width bits y incomingSide) next.incoming
      let cut := PaperTreeEdgeWord.edge bits false r x y seed next.tree.tables next.tree.side
      let found := PaperRequestProgram.run seed (PaperPrefixScanWord.scan width bits checked.value.1.2 y adjacent.value.1 none) next.position
      match found.value.1 with
      | none => ⟨⟨cut.value,found.value.2,adjacent.value.2⟩,
          PaperVerifierMeter.units checked+PaperVerifierMeter.units adjacent+PaperVerifierMeter.units cut+PaperVerifierMeter.units found+256,0⟩
      | some p =>
          let attached := PaperTreeEdgeWord.edge bits true r p y seed cut.value.tables cut.value.side
          let leveled := PaperTreeReadWord.level bits p y seed attached.value.tables attached.value.side
          ⟨⟨leveled.value,found.value.2,adjacent.value.2⟩,
            PaperVerifierMeter.units checked+PaperVerifierMeter.units adjacent+PaperVerifierMeter.units cut+
              PaperVerifierMeter.units found+PaperVerifierMeter.units attached+PaperVerifierMeter.units leveled+256,0⟩
  else ⟨next,PaperVerifierMeter.units checked+64,0⟩

theorem old_facts (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (state : CircularCore.State Nat) (reference : VirtualTree.State Nat) (incoming : CircularIndex.State Nat Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state)
    (hr : CircularTree.Related r state.tree reference) (ht : VirtualTree.Model r reference)
    (hkeep : y∉pre++[x]) (hg : PaperGraphIndex.Rows incoming (fun p v => Dynamic.update false E x y v p)) :
    y≠r ∧ x≠y ∧ reference.present x=true ∧
      (CircularHeadTests.deleteTest r state.tree x y →
        PaperTreeWordSource.EdgePre false r reference x y ∧
        (PaperTreeHeads.scan state.base.core.globalOrder.position
          ((state.base.core.globalOrder.position x).getD 0) y
          (PaperGraphRead.row incoming y).value none).value=none) := by
  let aux := CircularCore.project r state
  have hf : VirtualTree.fields r reference=aux.values := (CircularTree.fields_eq r state.tree reference hr).symm
  have root := HeadFields.root_in_cut E r x V pre post hm.core.core.core.rooted
  refine ⟨(fun he => hkeep (he ▸ root)),?_,?_,?_⟩
  · intro he;exact hkeep (by simp [←he])
  · exact (VirtualCompleted.present_iff E r V (pre++x::post) aux reference hm.core ht hf x).mpr (by simp)
  · intro test
    have logical := (VirtualHeadTests.delete_iff E r x y V (pre++x::post) aux reference hm.core ht hf).mp
      ((CircularHeadTests.delete_iff r state.tree reference x y hr).mp test)
    have parent : VirtualTree.parent r reference y=some x :=
      (congrArg (fun values : AuxFields.State Nat => values.parent y) hf).trans logical
    obtain ⟨rows,hrows,law⟩ := hg
    have he : ∀ p,p∈(PaperGraphRead.row incoming y).value ↔ Dynamic.update false E x y p y=true := by
      intro p;rw [(PaperGraphRead.row_correct_bound incoming rows hrows y).1];exact law y p
    have scanned := DeletionPrefixScan.actual_scan E r x y V pre post aux (PaperGraphRead.row incoming y).value hm.core logical he
    have pivot := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.core.globalOrder
    refine ⟨parent,?_⟩
    rw [(PaperTreeHeads.scan_refines _ _ _ _ none).1,pivot]
    simpa only [aux,CircularCore.project,Option.getD_some] using scanned.1

theorem position_domain (width : Nat) (position : PositionStore.Store Nat) (x : Nat)
    (hx : PaperRowPointerDomain.Pointer width (position x)) : (position x).getD 0<2^width := by
  cases he : position x with
  | none => exact Nat.two_pow_pos width
  | some n => exact hx n he

set_option maxHeartbeats 1000000 in
theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre post : List Nat) (state : CircularCore.State Nat)
    (incoming : CircularIndex.State Nat Nat) (bounds : Nat → Option Nat)
    (records : Records) (c : Cursors) (positions edges : List Entry) (pc ic : Cursor)
    (old : PaperAffineHash.Seed width → State)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hkeep : y∉pre++[x])
    (hg : PaperGraphIndex.Rows incoming (fun p v => Dynamic.update ins E x y v p))
    (hold : ∀ seed,Frame bits seed records c positions pc edges ic (old seed) state.tree bounds)
    (hposition : PaperPositionWordModel.Rep bits positions state.base.core.globalOrder.position)
    (positionWords : ∀ v,v<2^bits → PaperRowPointerDomain.Pointer width (state.base.core.globalOrder.position v))
    (hclosed : Closed bits state.tree (fun _ => false) (fun _ => false) bounds)
    (hedges : PaperRowWordModel.Rep bits edges incoming) (incomingClosed : PaperRowWordModel.Closed bits incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hx : x<2^bits) (hy : y<2^bits)
    (hnextChild : state.tree.children.nextId+4<2^bits) (hnextRoot : state.tree.roots.nextId+2<2^bits)
    (hlevel : (state.tree.level x).getD 0+1<2^bits) (hroom : Room width records 32)
    (proom : positions.length+2*(PaperGraphRead.row incoming y).value.length+4<2^(width-2))
    (iroom : edges.length+2<2^(width-2)) :
    let changed := (PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y incoming).value
    ∃ nr nc npc nic,
      Growth records nr 32 ∧ Closed bits changed (fun _ => false) (fun _ => false) bounds ∧
      (∀ seed,Frame bits seed nr nc positions npc edges nic
        (run bits ins r x y (PaperRowWordModel.native incoming) seed (old seed)).value changed bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (run bits ins r x y (PaperRowWordModel.native incoming) seed (old seed)))≤
        268435456*((PaperGraphRead.row incoming y).value.length+1)*PaperAffineHash.samples width := by
  let position := state.base.core.globalOrder.position
  let anchor := PaperAffineHash.sample width 0 0
  let checked := fun seed => test bits ins r x y seed (old seed)
  let q := fun seed => (checked seed).value.2
  let cq := PaperTreeReadWord.inspected c records
  let pq := PaperLinearPolicy.choose (PaperLinearPolicy.choose pc positions.length) positions.length
  have hq := test_mean bits ins r x y state.tree position bounds records c positions edges pc ic old hold
    hposition hclosed hw hb hroot hx hy (room_mono records (by decide : 1≤32) hroom) (by omega)
  have qframe : ∀ seed,Frame bits seed records cq positions pq edges ic (q seed) state.tree bounds :=
    fun seed => (hq.1 seed).1
  have answer : ∀ seed,(checked seed).value.1=(sourceTest ins r x y position state.tree,(position x).getD 0) :=
    fun seed => (hq.1 seed).2
  obtain ⟨reference,valid,related⟩ := hm.tree
  by_cases selected : sourceTest ins r x y position state.tree=true
  · cases ins with
    | true =>
      have root := HeadFields.root_in_cut E r x V pre post hm.core.core.core.rooted
      have hyr : y≠r := fun he => hkeep (he ▸ root)
      have hxy : x≠y := by intro he;exact hkeep (by simp [←he])
      have fields : VirtualTree.fields r reference=(CircularCore.project r state).values :=
        (CircularTree.fields_eq r state.tree reference related).symm
      have active := (VirtualCompleted.present_iff E r V (pre++x::post) (CircularCore.project r state)
        reference hm.core valid fields x).mpr (by simp)
      let a := fun seed => PaperTreeReparentWord.reparent bits r x y seed (q seed).tree.tables (native state.tree)
      have ha := PaperTreeReparentWord.correct_mean bits r x y state.tree reference (fun _ => false) (fun _ => false)
        bounds records cq (fun seed => (q seed).tree.tables) (fun seed => (qframe seed).tree.dictionaries)
        (fun seed => (qframe seed).tree.control) (qframe anchor).tree.represented hclosed related valid hyr hxy active
        hw hb hroot hx hy hnextChild hnextRoot hlevel hroom
      obtain ⟨nr,nc,growth,closed,_,_,_,postA,meanA⟩ := ha
      have source : (PaperHeadStored.run true r position state.tree x y incoming).value=
          PaperTreeControllerSource.reparent r state.tree x y := by
        simpa only [sourceTest,ite_true] using
          (show (PaperHeadStored.run true r position state.tree x y incoming).value=
            PaperTreeControllerSource.reparent r state.tree x y from by
              simp only [PaperHeadStored.run,PaperTreeHeads.insert,PaperTreeControllerSource.reparent,ite_true,
                show CircularHeadTests.insertTest r position ((position x).getD 0) state.tree y=true from selected])
      have execution : ∀ seed,run bits true r x y (PaperRowWordModel.native incoming) seed (old seed)=
          ⟨⟨(a seed).value,(q seed).position,(q seed).incoming⟩,
            PaperVerifierMeter.units (checked seed)+PaperVerifierMeter.units (a seed)+128,0⟩ := by
        intro seed
        have ht : (test bits true r x y seed (old seed)).value.1=(true,(position x).getD 0) := by
          simpa only [selected] using answer seed
        simp only [run,ht,ite_true]
        change (let changed := PaperTreeReparentWord.reparent bits r x y seed (q seed).tree.tables (q seed).tree.side
          ;(⟨⟨changed.value,(q seed).position,(q seed).incoming⟩,
            PaperVerifierMeter.units (checked seed)+PaperVerifierMeter.units changed+128,0⟩ : PaperVerifierMeter.Result State))=_
        rw [(qframe seed).tree.native]
      refine ⟨nr,nc,pq,ic,growth,?_,?_,?_⟩
      · rw [source];exact closed
      · intro seed;rw [execution seed,source]
        exact ⟨postA seed,(qframe seed).position,(qframe seed).position_cursor,
          (qframe seed).incoming,(qframe seed).incoming_cursor⟩
      · have he : (fun seed => PaperVerifierMeter.units
            (run bits true r x y (PaperRowWordModel.native incoming) seed (old seed)))=
            (fun seed => PaperVerifierMeter.units (checked seed)+PaperVerifierMeter.units (a seed)+128) := by
          funext seed
          exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
        rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
        have h : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (checked seed))≤16777216*PaperAffineHash.samples width := hq.2
        have ha : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤67108864*PaperAffineHash.samples width := meanA
        have large := Nat.mul_le_mul_right (PaperAffineHash.samples width)
          (Nat.mul_le_mul_left 268435456 (by omega : 1≤(PaperGraphRead.row incoming y).value.length+1))
        simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at large ⊢
        omega
    | false =>
      have selectedProp : CircularHeadTests.deleteTest r state.tree x y := of_decide_eq_true selected
      have facts := old_facts E r x y V pre post state reference incoming hm related valid hkeep hg
      have preEdge := (facts.2.2.2 selectedProp).1
      have scanned := (facts.2.2.2 selectedProp).2
      let xs := (PaperGraphRead.row incoming y).value
      obtain ⟨rows,hrows,_⟩ := hg
      let rowClient := PaperRowReadWord.program width bits y (PaperRowWordModel.native incoming)
      let rowSpec := meaning rowClient ic edges
      let adjacent := fun seed => PaperRequestProgram.run seed rowClient (q seed).incoming
      have rowProof := PaperRowReadWord.correct (width:=width) bits y edges incoming rows ic hedges incomingClosed hrows (by omega) hy
      have rowLaw := PaperRequestMean.correct_mean (by omega : 2≤width) rowClient (fun seed => (q seed).incoming)
        ic edges (fun seed => (qframe seed).incoming) (fun seed => (qframe seed).incoming_cursor)
        (by change edges.length+rowSpec.calls<2^(width-2);rw [rowProof.calls];exact iroom)
      have rowAnswer : ∀ seed,(adjacent seed).value.1=xs := fun seed => (rowLaw.1 seed).2.1.trans rowProof.answer
      have rowPost : ∀ seed,PaperLinearDictionary.Model seed (adjacent seed).value.2 edges ∧
          (adjacent seed).value.2.cursor=rowSpec.cursor := by
        intro seed
        have h := rowLaw.1 seed
        rw [rowProof.records] at h
        exact ⟨h.1,h.2.2⟩
      have values : ∀ v,v∈xs → v<2^bits := by
        intro v hv
        exact rowProof.values v (by rw [rowProof.answer];exact hv)
      let cut := fun seed => PaperTreeEdgeWord.edge bits false r x y seed (q seed).tree.tables (native state.tree)
      let cutTree := PaperTreeWordSource.edge false r state.tree x y
      have cutLaw := PaperTreeEdgeWord.correct_mean bits false r x y state.tree reference (fun _ => false) (fun _ => false)
        bounds records cq (fun seed => (q seed).tree.tables) (fun seed => (qframe seed).tree.dictionaries)
        (fun seed => (qframe seed).tree.control) (qframe anchor).tree.represented hclosed related valid preEdge
        hw hb hroot hx hy (by omega) (by omega) (by have h:=hroom.children;omega)
        (by have h:=hroom.roots;omega) (by have h:=hroom.scalar;omega)
      obtain ⟨nr,nc,closed,_,_,postCut,meanCut⟩ := cutLaw
      obtain ⟨childRows,childModel,_⟩ := related.children
      obtain ⟨rootRows,rootModel,_⟩ := related.roots
      have growth12 := edge_growth bits false r x y state.tree childRows rootRows (fun _ => false) (fun _ => false)
        bounds records nr cq anchor (q anchor).tree.tables (qframe anchor).tree.dictionaries (qframe anchor).tree.control
        (qframe anchor).tree.represented hclosed childModel rootModel (postCut anchor).dictionaries hw hroot hx hy
        (by omega) (by omega) (room_mono records (by decide : 12≤32) hroom)
      have growth : Growth records nr 32 := ⟨by have h:=growth12.children;omega,
        by have h:=growth12.roots;omega,by have h:=growth12.scalar;omega⟩
      let scanClient := PaperPrefixScanWord.scan width bits ((position x).getD 0) y xs none
      let scanSpec := meaning scanClient pq positions
      let found := fun seed => PaperRequestProgram.run seed scanClient (q seed).position
      have scanProof := PaperPrefixScanWord.scan_correct (width:=width) bits ((position x).getD 0) y xs none positions position pq
        hposition (by omega) values (by intro n h;cases h)
      have scanLaw := PaperRequestMean.correct_mean (by omega : 2≤width) scanClient (fun seed => (q seed).position)
        pq positions (fun seed => (qframe seed).position) (fun seed => (qframe seed).position_cursor)
        (by
          change positions.length+scanSpec.calls<2^(width-2)
          have h : scanSpec.calls≤2*xs.length := scanProof.2.2.2.2
          dsimp only [xs] at h;omega)
      have foundNone : ∀ seed,(found seed).value.1=none :=
        fun seed => (scanLaw.1 seed).2.1.trans (scanProof.1.trans scanned)
      have scanPost : ∀ seed,PaperLinearDictionary.Model seed (found seed).value.2 positions ∧
          (found seed).value.2.cursor=scanSpec.cursor := by
        intro seed;have h := scanLaw.1 seed;rw [scanProof.2.1] at h;exact ⟨h.1,h.2.2⟩
      have source : (PaperHeadStored.run false r position state.tree x y incoming).value=cutTree := by
        have scanNone : (PaperTreeHeads.scan position ((position x).getD 0) y
            (PaperGraphRead.row incoming y).value none).value=none := scanned
        simp only [PaperHeadStored.run,Bool.false_eq_true,ite_false,ite_eq_left selectedProp,
          PaperTreeHeads.delete]
        rw [scanNone]
        rfl
      have execution : ∀ seed,run bits false r x y (PaperRowWordModel.native incoming) seed (old seed)=
          ⟨⟨(cut seed).value,(found seed).value.2,(adjacent seed).value.2⟩,
            PaperVerifierMeter.units (checked seed)+PaperVerifierMeter.units (adjacent seed)+
              PaperVerifierMeter.units (cut seed)+PaperVerifierMeter.units (found seed)+256,0⟩ := by
        intro seed
        have ht : (test bits false r x y seed (old seed)).value.1=(true,(position x).getD 0) := by
          simpa only [selected] using answer seed
        simp only [run,ht,ite_true,Bool.false_eq_true,ite_false]
        change (let adjacent := adjacent seed
          ;let cut := PaperTreeEdgeWord.edge bits false r x y seed (q seed).tree.tables (q seed).tree.side
          ;let found := PaperRequestProgram.run seed (PaperPrefixScanWord.scan width bits ((position x).getD 0) y adjacent.value.1 none) (q seed).position
          ;(match found.value.1 with
            | none => ⟨⟨cut.value,found.value.2,adjacent.value.2⟩,
                PaperVerifierMeter.units (checked seed)+PaperVerifierMeter.units adjacent+PaperVerifierMeter.units cut+PaperVerifierMeter.units found+256,0⟩
            | some p =>
                let attached := PaperTreeEdgeWord.edge bits true r p y seed cut.value.tables cut.value.side
                let leveled := PaperTreeReadWord.level bits p y seed attached.value.tables attached.value.side
                ⟨⟨leveled.value,found.value.2,adjacent.value.2⟩,
                  PaperVerifierMeter.units (checked seed)+PaperVerifierMeter.units adjacent+PaperVerifierMeter.units cut+
                    PaperVerifierMeter.units found+PaperVerifierMeter.units attached+PaperVerifierMeter.units leveled+256,0⟩)
            : PaperVerifierMeter.Result State)=_
        dsimp only
        rw [(qframe seed).tree.native,rowAnswer seed,foundNone seed]
      refine ⟨nr,nc,scanSpec.cursor,rowSpec.cursor,growth,?_,?_,?_⟩
      · rw [source];exact closed
      · intro seed;rw [execution seed,source]
        exact ⟨postCut seed,(scanPost seed).1,(scanPost seed).2,(rowPost seed).1,(rowPost seed).2⟩
      · have meanRow : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (adjacent seed))≤
            2097152*(xs.length+1)*PaperAffineHash.samples width := by
          have hbound : rowSpec.words+262144*(rowSpec.calls+1)≤2097152*(xs.length+1) := by
            have h1 : rowSpec.words≤1048576*(xs.length+1) := rowProof.words
            have h2 : rowSpec.calls=2 := rowProof.calls
            rw [h2];omega
          exact Nat.le_trans rowLaw.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hbound)
        have meanScan : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (found seed))≤
            1048576*(xs.length+1)*PaperAffineHash.samples width :=
          (PaperPrefixScanWord.scan_mean bits ((position x).getD 0) y xs none positions position pq
            (fun seed => (q seed).position) (fun seed => (qframe seed).position)
            (fun seed => (qframe seed).position_cursor) hposition (by omega) values (by intro n h;cases h)
            positionWords (position_domain width position x (positionWords x hx)) hy (by dsimp only [xs];omega)).2
        have he : (fun seed => PaperVerifierMeter.units
            (run bits false r x y (PaperRowWordModel.native incoming) seed (old seed)))=
            (fun seed => PaperVerifierMeter.units (checked seed)+PaperVerifierMeter.units (adjacent seed)+
              PaperVerifierMeter.units (cut seed)+PaperVerifierMeter.units (found seed)+256) := by
          funext seed
          exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
        rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,
          PaperAffineHash.mean_constant]
        have h : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (checked seed))≤16777216*PaperAffineHash.samples width := hq.2
        have hc : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (cut seed))≤16777216*PaperAffineHash.samples width := meanCut
        have large := Nat.mul_le_mul_right (PaperAffineHash.samples width)
          (Nat.le_mul_of_pos_right 1 (by omega : 0<xs.length+1))
        dsimp only [xs] at meanRow meanScan large
        simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at meanRow meanScan large ⊢
        omega
  · have source : (PaperHeadStored.run ins r position state.tree x y incoming).value=state.tree := by
      cases ins with
      | true =>
        simpa only [sourceTest,ite_true] using
          (show (PaperHeadStored.run true r position state.tree x y incoming).value=state.tree from by
            simp only [PaperHeadStored.run,PaperTreeHeads.insert,ite_true,
              ite_eq_right (show CircularHeadTests.insertTest r position ((position x).getD 0) state.tree y≠true from selected)])
      | false =>
        have hn : ¬CircularHeadTests.deleteTest r state.tree x y := by
          intro h;exact selected (by simp only [sourceTest,Bool.false_eq_true,ite_false,decide_eq_true_eq];exact h)
        simp only [PaperHeadStored.run,Bool.false_eq_true,ite_false,ite_eq_right hn]
    have execution : ∀ seed,run bits ins r x y (PaperRowWordModel.native incoming) seed (old seed)=
        ⟨q seed,PaperVerifierMeter.units (checked seed)+64,0⟩ := by
      intro seed
      have ht : (test bits ins r x y seed (old seed)).value.1=(sourceTest ins r x y position state.tree,(position x).getD 0) := answer seed
      simp only [run,ht,ite_eq_right selected]
      rfl
    refine ⟨records,cq,pq,ic,⟨by omega,by omega,by omega⟩,?_,?_,?_⟩
    · rw [source];exact hclosed
    · intro seed;rw [execution seed,source];exact qframe seed
    · have he : (fun seed => PaperVerifierMeter.units
          (run bits ins r x y (PaperRowWordModel.native incoming) seed (old seed)))=
          (fun seed => PaperVerifierMeter.units (checked seed)+64) := by
        funext seed
        exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
      rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      have h : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (checked seed))≤16777216*PaperAffineHash.samples width := hq.2
      have large := Nat.mul_le_mul_right (PaperAffineHash.samples width)
        (Nat.mul_le_mul_left 268435456 (by omega : 1≤(PaperGraphRead.row incoming y).value.length+1))
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at large ⊢
      omega

def editRun {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (outSide inSide : PaperRowWordModel.Native) (seed : PaperAffineHash.Seed width)
    (outgoing : PaperLinearDictionary.State) (old : State) :
    PaperVerifierMeter.Result (PaperRowWordModel.Native × PaperLinearDictionary.State × State) :=
  let out := PaperRequestProgram.run seed (PaperRowWordProgram.program width bits ins x y outSide) outgoing
  let inc := PaperRequestProgram.run seed (PaperRowWordProgram.program width bits ins y x inSide) old.incoming
  let head := run bits ins r x y inc.value.1 seed {old with incoming := inc.value.2}
  ⟨(out.value.1,out.value.2,head.value),PaperVerifierMeter.units out+PaperVerifierMeter.units inc+
    PaperVerifierMeter.units head+128,0⟩

/-! Produce both edited adjacency representations and the actual head tree
from the OLD graph and table family. The same retained seed is used for the
edits, tests, scan and tree update; no post-edit/post-head representation is
an input. Rank/certificate and later cleanup/boundary clients remain D2. -/
set_option maxHeartbeats 1000000 in
theorem edit_correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre post : List Nat) (state : CircularCore.State Nat)
    (graph : PaperGraphIndex.State Nat) (bounds : Nat → Option Nat)
    (records : Records) (c : Cursors) (positions outEdges inEdges : List Entry) (pc oc ic : Cursor)
    (old : PaperAffineHash.Seed width → State) (oldOut : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hkeep : y∉pre++[x])
    (hg : PaperGraphIndex.Model E graph)
    (hold : ∀ seed,Frame bits seed records c positions pc inEdges ic (old seed) state.tree bounds)
    (hout : ∀ seed,PaperLinearDictionary.Model seed (oldOut seed) outEdges)
    (houtCursor : ∀ seed,(oldOut seed).cursor=oc)
    (hposition : PaperPositionWordModel.Rep bits positions state.base.core.globalOrder.position)
    (positionWords : ∀ v,v<2^bits → PaperRowPointerDomain.Pointer width (state.base.core.globalOrder.position v))
    (hclosed : Closed bits state.tree (fun _ => false) (fun _ => false) bounds)
    (hOutRep : PaperRowWordModel.Rep bits outEdges graph.outgoing) (hOutClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (hInRep : PaperRowWordModel.Rep bits inEdges graph.incoming) (hInClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hx : x<2^bits) (hy : y<2^bits)
    (hnextOut : graph.outgoing.nextId+1<2^bits) (hnextIn : graph.incoming.nextId+1<2^bits)
    (hnextChild : state.tree.children.nextId+4<2^bits) (hnextRoot : state.tree.roots.nextId+2<2^bits)
    (hlevel : (state.tree.level x).getD 0+1<2^bits) (hroom : Room width records 32)
    (proom : positions.length+2*(PaperGraphRead.row (PaperGraphIndex.edit ins graph x y).value.incoming y).value.length+4<2^(width-2))
    (oroom : outEdges.length+6<2^(width-2)) (iroom : inEdges.length+8<2^(width-2)) :
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let changed := (PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree x y edited.incoming).value
    let po := PaperRowWordProgram.program width bits ins x y (PaperRowWordModel.native graph.outgoing)
    let pi := PaperRowWordProgram.program width bits ins y x (PaperRowWordModel.native graph.incoming)
    let outRecords := (meaning po oc outEdges).records
    let inRecords := (meaning pi ic inEdges).records
    ∃ nr nc npc nic,
      PaperGraphIndex.Model (Dynamic.update ins E x y) edited ∧
      PaperRowWordModel.Rep bits outRecords edited.outgoing ∧ PaperRowWordModel.Closed bits edited.outgoing ∧
      PaperRowWordModel.Rep bits inRecords edited.incoming ∧ PaperRowWordModel.Closed bits edited.incoming ∧
      Growth records nr 32 ∧ Closed bits changed (fun _ => false) (fun _ => false) bounds ∧
      (∀ seed,
        let result := (editRun bits ins r x y (PaperRowWordModel.native graph.outgoing)
          (PaperRowWordModel.native graph.incoming) seed (oldOut seed) (old seed)).value
        result.1=PaperRowWordModel.native edited.outgoing ∧
        PaperLinearDictionary.Model seed result.2.1 outRecords ∧
        Frame bits seed nr nc positions npc inRecords nic result.2.2 changed bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (editRun bits ins r x y (PaperRowWordModel.native graph.outgoing)
          (PaperRowWordModel.native graph.incoming) seed (oldOut seed) (old seed)))≤
        1073741824*((PaperGraphRead.row edited.incoming y).value.length+1)*PaperAffineHash.samples width := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let po := PaperRowWordProgram.program width bits ins x y (PaperRowWordModel.native graph.outgoing)
  let pi := PaperRowWordProgram.program width bits ins y x (PaperRowWordModel.native graph.incoming)
  let outSpec := meaning po oc outEdges
  let inSpec := meaning pi ic inEdges
  let a := fun seed => PaperRequestProgram.run seed po (oldOut seed)
  let b := fun seed => PaperRequestProgram.run seed pi (old seed).incoming
  let next := fun seed => {old seed with incoming := (b seed).value.2}
  have edits := PaperRowWordMean.graph_edit_mean bits ins E graph x y outEdges inEdges oc ic oldOut
    (fun seed => (old seed).incoming) hout houtCursor (fun seed => (hold seed).incoming)
    (fun seed => (hold seed).incoming_cursor) hg hOutRep hOutClosed hInRep hInClosed
    (by omega) hx hy hnextOut hnextIn oroom (by omega)
  have inLaw := PaperRequestMean.correct_mean (by omega : 2≤width) pi (fun seed => (old seed).incoming)
    ic inEdges (fun seed => (hold seed).incoming) (fun seed => (hold seed).incoming_cursor)
    (by
      have h : inSpec.calls≤6 := edits.2.2.1.calls
      change inEdges.length+inSpec.calls<2^(width-2)
      omega)
  have inGrowth : inSpec.records.length≤inEdges.length+6 :=
    Nat.le_trans (client_growth pi ic inEdges (hold (PaperAffineHash.sample width 0 0)).incoming.words)
      (Nat.add_le_add_left edits.2.2.1.calls inEdges.length)
  have nextFrame : ∀ seed,Frame bits seed records c positions pc inSpec.records inSpec.cursor (next seed) state.tree bounds := by
    intro seed
    exact ⟨(hold seed).tree,(hold seed).position,(hold seed).position_cursor,
      (inLaw.1 seed).1,(inLaw.1 seed).2.2⟩
  have heads := correct_mean bits ins E r x y V pre post state edited.incoming bounds records c positions inSpec.records
    pc inSpec.cursor next hm hkeep edits.1.2 nextFrame hposition positionWords hclosed edits.2.2.1.represented
    edits.2.2.1.closed hw hb hroot hx hy hnextChild hnextRoot hlevel hroom proom (by omega)
  obtain ⟨nr,nc,npc,nic,growth,closed,postHead,meanHead⟩ := heads
  let head := fun seed => run bits ins r x y (PaperRowWordModel.native edited.incoming) seed (next seed)
  have execution : ∀ seed,editRun bits ins r x y (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) seed (oldOut seed) (old seed)=
      ⟨((a seed).value.1,(a seed).value.2,(head seed).value),
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+PaperVerifierMeter.units (head seed)+128,0⟩ := by
    intro seed
    unfold editRun
    change (let head := run bits ins r x y (b seed).value.1 seed (next seed)
      ;(⟨((a seed).value.1,(a seed).value.2,head.value),
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+PaperVerifierMeter.units head+128,0⟩ :
        PaperVerifierMeter.Result (PaperRowWordModel.Native × PaperLinearDictionary.State × State)))=_
    have hin : (b seed).value.1=PaperRowWordModel.native edited.incoming := (edits.2.2.2.1 seed).2.2.2
    rw [hin]
  refine ⟨nr,nc,npc,nic,edits.1,edits.2.1.represented,edits.2.1.closed,
    edits.2.2.1.represented,edits.2.2.1.closed,growth,closed,?_,?_⟩
  · intro seed
    rw [execution seed]
    exact ⟨(edits.2.2.2.1 seed).2.1,(edits.2.2.2.1 seed).1,postHead seed⟩
  · have he : (fun seed => PaperVerifierMeter.units (editRun bits ins r x y (PaperRowWordModel.native graph.outgoing)
        (PaperRowWordModel.native graph.incoming) seed (oldOut seed) (old seed)))=
        (fun seed => (PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+64)+
          PaperVerifierMeter.units (head seed)+64) := by
      funext seed
      refine (congrArg PaperVerifierMeter.units (execution seed)).trans ?_
      exact (show ∀ a b c : Nat,(a+b+c+128)+0=(a+b+64)+c+64 from by intros;omega) _ _ _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have meanEdits : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+64)≤
        16777216*PaperAffineHash.samples width := edits.2.2.2.2
    have mh : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (head seed))≤
        268435456*((PaperGraphRead.row (PaperGraphIndex.edit ins graph x y).value.incoming y).value.length+1)*PaperAffineHash.samples width := meanHead
    have large := Nat.mul_le_mul_right (PaperAffineHash.samples width)
      (Nat.le_mul_of_pos_right 1 (by omega : 0<(PaperGraphRead.row edited.incoming y).value.length+1))
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at mh large ⊢
    omega

end DynamicLexBFS.PaperHeadMean
