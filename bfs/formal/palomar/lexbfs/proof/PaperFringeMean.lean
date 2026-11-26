module
public import PaperHeadMean
public import PaperPositionWordProgram
public import PaperGroupingWord

@[expose] public section

set_option maxRecDepth 2048

/-! D2 / S04.expectation: LEX:lem:fringe, LEX:lem:events and
LEX:thm:complexity. Reply-driven memo walks on the actual stored certificate,
followed by paid touched-key reset and the existing stable grouping client.
The existing memo/position key interface and grouping interface are reused;
there is no new dictionary implementation. Shapes and record lists are ghosts. -/
namespace DynamicLexBFS.PaperFringeMean
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

def Protected (bits q : Nat) : Prop := ∀ x,x<2^bits → q≠PaperWordKeys.pack bits 3 0 x
def Frame (bits : Nat) (before after : List Entry) := PaperIndexedWordFrame.Keeps (Protected bits) before after
def Closed (bits : Nat) (memo : MemoWalk.Memo) : Prop :=
  ∀ x y,x<2^bits → memo x=some y → y<2^bits

def put (width bits x y : Nat) : Program width Unit :=
  .ask (PaperPositionWordModel.action width bits x (some y)) 64 (fun _ => .halt () 0)

theorem put_spec {width : Nat} (bits x y : Nat) (records : List Entry) (memo : MemoWalk.Memo) (c : Cursor)
    (hm : PaperPositionWordModel.Rep bits records memo) (hc : Closed bits memo)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits) :
    let view := meaning (put width bits x y) c records
    PaperPositionWordModel.Rep bits view.records (MemoWalk.put memo x y) ∧
      Closed bits (MemoWalk.put memo x y) ∧ Frame bits records view.records ∧
      view.words=64 ∧ view.calls=1 := by
  have hv : ∀ n,some y=some n → n<2^width := by
    intro n he;cases he
    exact Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 1≤2) (by omega))
  refine ⟨PaperPositionWordModel.edit_rep bits records memo x (some y) hm hw hx hv,?_,?_,rfl,rfl⟩
  · intro q n hq he
    by_cases h : q=x
    · simp only [MemoWalk.put,ite_eq_left h,Option.some.injEq] at he;subst n;exact hy
    · exact hc q n hq (by simpa only [MemoWalk.put,ite_eq_right h] using he)
  · intro q hq
    exact PaperPositionWordModel.edit_frame bits records x (some y) q hw hx hv (hq x hx)

theorem certificate_frame (bits : Nat) (before after : List Entry) (heap : Heap Nat)
    (hm : PaperCertificateWord.Rep bits before heap) (hf : Frame bits before after) (hs : 7≤2^bits) :
    PaperCertificateWord.Rep bits after heap := by
  intro i f hi hfield
  rw [hf _ (fun x hx => PaperWordKeys.pack_tag_ne bits 7 i f 3 0 x hi (by omega) (Nat.two_pow_pos bits) hx (by decide))]
  exact hm i f hi hfield

theorem machine_frame (bits : Nat) (before after : List Entry) (state : CertificateMachine.State Nat)
    (hm : PaperMachineWord.Rep bits before state) (hf : Frame bits before after) (hs : 7<2^bits) :
    PaperMachineWord.Rep bits after state := by
  have keep (tag owner slot : Nat) (ht : tag≠3) (ho : owner<2^bits) (hv : slot<2^bits) :=
    hf _ (fun x hx => PaperWordKeys.pack_tag_ne bits tag owner slot 3 0 x ho hv (Nat.two_pow_pos bits) hx ht)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,certificate_frame bits before after state.certificate.heap hm.certificate hf (by omega),?_⟩
  · intro dir v hv
    rw [keep _ 1 v (by cases dir <;> decide) (by omega) hv]
    exact hm.partition.members.links dir v hv
  · intro v hv
    rw [keep 6 0 v (by decide) (Nat.two_pow_pos bits) hv];exact hm.partition.members.owner v hv
  · intro dir v hv
    rw [keep _ 0 v (by cases dir <;> decide) (Nat.two_pow_pos bits) hv];exact hm.partition.outer dir v hv
  · intro cell hc
    rw [keep 7 cell 7 (by decide) hc hs];exact hm.map cell hc

theorem walk_support (F : MemoWalk.Forest) (x : Nat) (memo : MemoWalk.Memo) (q : Nat)
    (hq : q∉(MemoWalk.walk F x memo).fresh) : (MemoWalk.walk F x memo).memo q=memo q := by
  induction hx : F.height x using Nat.strongRecOn generalizing x memo with
  | ind height ih =>
    rw [MemoWalk.walk] at hq ⊢
    split
    · rename_i hl
      cases he : memo x with
      | some y => simp only [dite_eq_left hl,he] at hq ⊢
      | none =>
        simp only [dite_eq_left hl,he] at hq ⊢
        have parts : q≠x ∧ q∉(MemoWalk.walk F (F.parent x) memo).fresh := by
          simpa only [List.mem_cons,not_or] using hq
        have tail := ih (F.height (F.parent x)) (by have h:=F.decreases x hl;omega) (F.parent x) memo parts.2 rfl
        simpa only [MemoWalk.put,ite_eq_right parts.1] using tail
    · rfl

theorem batch_support (F : MemoWalk.Forest) (xs : List Nat) (memo : MemoWalk.Memo) (q : Nat)
    (hq : q∉(MemoWalk.batch F xs memo).fresh) : (MemoWalk.batch F xs memo).memo q=memo q := by
  induction xs generalizing memo with
  | nil => rfl
  | cons x xs ih =>
    have parts : q∉(MemoWalk.walk F x memo).fresh ∧
        q∉(MemoWalk.batch F xs (MemoWalk.walk F x memo).memo).fresh := by
      simpa only [MemoWalk.batch,List.mem_append,not_or] using hq
    exact (ih (MemoWalk.walk F x memo).memo parts.2).trans (walk_support F x memo q parts.1)

theorem reset_empty (F : MemoWalk.Forest) (xs : List Nat) :
    (PaperPositionOps.clearLoop (MemoWalk.batch F xs (fun _ => none)).memo
      (MemoWalk.batch F xs (fun _ => none)).fresh).cells=(fun _ => none) := by
  have eq := congrArg Prod.fst (PaperPositionOps.clear_loop_refines
    (MemoWalk.batch F xs (fun _ => none)).memo (MemoWalk.batch F xs (fun _ => none)).fresh)
  funext q
  rw [show (PaperPositionOps.clearLoop (MemoWalk.batch F xs (fun _ => none)).memo
      (MemoWalk.batch F xs (fun _ => none)).fresh).cells=
      (PositionStore.clear (MemoWalk.batch F xs (fun _ => none)).memo
        (MemoWalk.batch F xs (fun _ => none)).fresh).1 from eq,PositionStore.clear_value]
  split
  · rfl
  · rename_i h;exact batch_support F xs (fun _ => none) q h

def walk (width bits T : Nat) : Nat → Nat → Program width (Nat × List Nat)
  | 0,x => .halt (x,[]) 64
  | fuel+1,x => charge 64 (bind (PaperCertificateWord.read width bits x) (fun found =>
      match found with
      | none => .halt (x,[]) 64
      | some node => if T<node.born then
          bind (PaperPrefixScanWord.read width bits x) (fun cached =>
            match cached with
            | some y => .halt (y,[]) 128
            | none => bind (walk width bits T fuel node.parent) (fun out =>
                bind (put width bits x out.1) (fun _ => .halt (out.1,x::out.2) 128)))
        else .halt (x,[]) 64))

structure WalkSpec (bits : Nat) (records : List Entry) (view : View (Nat × List Nat))
    (source : MemoWalk.WalkResult) : Prop where
  answer : view.answer=(source.answer,source.fresh)
  represented : PaperPositionWordModel.Rep bits view.records source.memo
  closed : Closed bits source.memo
  frame : Frame bits records view.records
  bounded : view.answer.1<2^bits
  fresh : ∀ v,v∈view.answer.2 → v<2^bits
  words : view.words≤2048*source.visits
  calls : view.calls≤16*source.visits

theorem query_domains (bits width T x : Nat) (heap : Heap Nat)
    (hc : PaperCertificateWord.Closed bits heap) (hw : 2*bits+4≤width) (hT : T<2^bits) (hx : x<2^bits) :
    T<2^width ∧ x+1<2^width ∧ ∀ node,heap x=some node → node.parent<2^bits ∧ node.born<2^bits := by
  have h := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits+1≤width)
  rw [Nat.pow_succ] at h
  have positive := Nat.two_pow_pos bits
  refine ⟨by omega,by omega,?_⟩
  intro node he
  exact ⟨PaperCertificateWord.field_bound bits _ 1 (hc x node hx he) (by decide),
    PaperCertificateWord.field_bound bits _ 2 (hc x node hx he) (by decide)⟩

theorem source_walk (state : CertificateMachine.State Nat) (T x : Nat)
    (hs : StoredExecutable.Supported state) (memo : MemoWalk.Memo) :
    MemoWalk.walk (StoredExecutable.forest state T hs) x memo=
      match state.certificate.heap x with
      | none => ⟨x,memo,[],1⟩
      | some node => if T<node.born then
          match memo x with
          | some y => ⟨y,memo,[],1⟩
          | none => let z := MemoWalk.walk (StoredExecutable.forest state T hs) node.parent memo
              ⟨z.answer,MemoWalk.put z.memo x z.answer,x::z.fresh,z.visits+1⟩
        else ⟨x,memo,[],1⟩ := by
  rw [MemoWalk.walk]
  cases he : state.certificate.heap x with
  | none => simp only [StoredExecutable.forest,he,Option.any_none,Bool.false_eq_true,dite_false]
  | some node =>
    by_cases ht : T<node.born <;>
      simp only [StoredExecutable.forest,he,Option.any_some,decide_eq_true_eq,ht,dite_true,dite_false,
        ite_true,ite_false,Option.map_some,Option.getD_some]
    all_goals rfl

set_option maxHeartbeats 1000000 in
theorem walk_meaning {width : Nat} (bits T fuel x : Nat) (state : CertificateMachine.State Nat)
    (hs : StoredExecutable.Supported state) (records : List Entry) (c : Cursor) (memo : MemoWalk.Memo)
    (hm : PaperCertificateWord.Rep bits records state.certificate.heap)
    (hc : PaperCertificateWord.Closed bits state.certificate.heap)
    (hmem : PaperPositionWordModel.Rep bits records memo) (hmc : Closed bits memo)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hT : T<2^bits) (hx : x<2^bits) (hfuel : x<fuel) :
    WalkSpec bits records (meaning (walk width bits T fuel x) c records)
      (MemoWalk.walk (StoredExecutable.forest state T hs) x memo) := by
  induction fuel generalizing x records c memo with
  | zero => omega
  | succ fuel ih =>
    have domains := query_domains bits width T x state.certificate.heap hc hw hT hx
    have read := PaperCertificateWord.read_meaning (width:=width) bits x records state.certificate.heap c hm (by omega) (by omega) hx
    let cr := PaperCertificateWord.advance 7 c records.length
    rw [source_walk]
    cases he : state.certificate.heap x with
    | none =>
      simp only [walk,meaning_charge,meaning_bind,read,he,meaning]
      refine ⟨rfl,hmem,hmc,PaperIndexedWordFrame.keeps_refl _ _,hx,?_,?_,?_⟩
      · intro v hv;cases hv
      · change 448+64+64≤2048;decide
      · change 7+0≤16;decide
    | some node =>
      by_cases ht : T<node.born
      · have lookup := PaperPrefixScanWord.read_correct (width:=width) bits x records memo
          (PaperCertificateWord.advance 7 c records.length) hmem (by omega) hx
        let cm := PaperLinearPolicy.choose cr records.length
        cases heMemo : memo x with
        | some y =>
          simp only [walk,meaning_charge,meaning_bind,read,he,ite_eq_left ht,lookup,heMemo,meaning]
          refine ⟨rfl,hmem,hmc,PaperIndexedWordFrame.keeps_refl _ _,hmc x y hx heMemo,?_,?_,?_⟩
          · intro v hv;cases hv
          · change 448+(64+128)+64≤2048;decide
          · change 7+(1+0)≤16;decide
        | none =>
          have hp : node.parent<2^bits := (domains.2.2 node he).1
          have lower : node.parent<x := by
            have h := (StoredExecutable.forest state T hs).decreases x (by simp only [StoredExecutable.forest,he,Option.any_some,decide_eq_true_eq];exact ht)
            simpa only [StoredExecutable.forest,he,Option.map_some,Option.getD_some,id_eq] using h
          let a := meaning (walk width bits T fuel node.parent) cm records
          let z := MemoWalk.walk (StoredExecutable.forest state T hs) node.parent memo
          have tail := ih node.parent records cm memo hm hmem hmc hp (by omega)
          have answerBound : z.answer<2^bits := by
            have eq : a.answer.1=z.answer := congrArg Prod.fst tail.answer
            rw [←eq];exact tail.bounded
          have putSpec := put_spec (width:=width) bits x z.answer a.records z.memo a.cursor tail.represented tail.closed
            (by omega) hx answerBound
          have combined := PaperIndexedWordFrame.keeps_trans (Protected bits) records a.records
            (meaning (put width bits x z.answer) a.cursor a.records).records tail.frame putSpec.2.2.1
          simp only [walk,meaning_charge,meaning_bind,read,he,ite_eq_left ht,lookup,heMemo]
          rw [tail.answer]
          simp only [meaning]
          refine ⟨rfl,putSpec.1,putSpec.2.1,combined,?_,?_,?_,?_⟩
          · exact answerBound
          · intro v hv
            rcases List.mem_cons.mp hv with hv | hv
            · subst v;exact hx
            · apply tail.fresh v;rw [tail.answer];exact hv
          · have wa : a.words≤2048*z.visits := tail.words
            have wb : (meaning (put width bits x z.answer) a.cursor a.records).words=64 := putSpec.2.2.2.1
            change 448+(64+(a.words+((meaning (put width bits x z.answer) a.cursor a.records).words+128)))+64≤2048*(z.visits+1)
            omega
          · have ca : a.calls≤16*z.visits := tail.calls
            have cb : (meaning (put width bits x z.answer) a.cursor a.records).calls=1 := putSpec.2.2.2.2
            change 7+(1+(a.calls+((meaning (put width bits x z.answer) a.cursor a.records).calls+0)))≤16*(z.visits+1)
            omega
      · simp only [walk,meaning_charge,meaning_bind,read,he,ite_eq_right ht,meaning]
        refine ⟨rfl,hmem,hmc,PaperIndexedWordFrame.keeps_refl _ _,hx,?_,?_,?_⟩
        · intro v hv;cases hv
        · change 448+64+64≤2048;decide
        · change 7+0≤16;decide

theorem append_spec (left right : List Nat) :
    (PaperBoundaryRows.append left right).value=left++right ∧
      (PaperBoundaryRows.append left right).words=64*(left.length+1) := by
  induction left with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    simp only [PaperBoundaryRows.append,ih.1,ih.2,List.cons_append,List.length_cons]
    constructor
    · exact True.intro
    · omega

def batch (width bits T : Nat) : List Nat → Program width (List Nat × List Nat)
  | [] => .halt ([],[]) 64
  | x::xs => charge 64 (bind (walk width bits T (x+1) x) (fun a =>
      bind (batch width bits T xs) (fun b =>
        let joined := PaperBoundaryRows.append a.2 b.2
        .halt (a.1::b.1,joined.value) (joined.words+128))))

structure BatchSpec (bits : Nat) (records : List Entry) (view : View (List Nat × List Nat))
    (starts : List Nat) (source : MemoWalk.BatchResult) : Prop where
  answer : view.answer=(source.answers,source.fresh)
  represented : PaperPositionWordModel.Rep bits view.records source.memo
  closed : Closed bits source.memo
  frame : Frame bits records view.records
  bounded : ∀ v,v∈view.answer.1 → v<2^bits
  fresh : ∀ v,v∈view.answer.2 → v<2^bits
  words : view.words≤8192*(source.visits+starts.length+1)
  calls : view.calls≤16*source.visits

set_option maxHeartbeats 1000000 in
theorem batch_meaning {width : Nat} (bits T : Nat) (xs : List Nat) (state : CertificateMachine.State Nat)
    (hs : StoredExecutable.Supported state) (records : List Entry) (c : Cursor) (memo : MemoWalk.Memo)
    (hm : PaperCertificateWord.Rep bits records state.certificate.heap)
    (hc : PaperCertificateWord.Closed bits state.certificate.heap)
    (hmem : PaperPositionWordModel.Rep bits records memo) (hmc : Closed bits memo)
    (hsound : MemoWalk.Sound (StoredExecutable.forest state T hs) memo)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hT : T<2^bits) (hx : ∀ x,x∈xs → x<2^bits) :
    BatchSpec bits records (meaning (batch width bits T xs) c records) xs
      (MemoWalk.batch (StoredExecutable.forest state T hs) xs memo) := by
  induction xs generalizing records c memo with
  | nil =>
    refine ⟨rfl,hmem,hmc,PaperIndexedWordFrame.keeps_refl _ _,?_,?_,?_,?_⟩
    · intro v hv;cases hv
    · intro v hv;cases hv
    · change 64≤8192;decide
    · exact Nat.le_refl 0
  | cons x xs ih =>
    let F := StoredExecutable.forest state T hs
    let z := MemoWalk.walk F x memo
    let rest := MemoWalk.batch F xs z.memo
    let a := meaning (walk width bits T (x+1) x) c records
    have ha := walk_meaning bits T (x+1) x state hs records c memo hm hc hmem hmc hw hsize hT (hx x List.mem_cons_self) (by omega)
    have readOnly := certificate_frame bits records a.records state.certificate.heap hm ha.frame (by omega)
    have source := MemoWalk.walk_correct F x memo hsound
    let b := meaning (batch width bits T xs) a.cursor a.records
    have hb := ih a.records a.cursor z.memo readOnly ha.represented ha.closed source.sound
      (fun v hv => hx v (List.mem_cons_of_mem _ hv))
    let joined := PaperBoundaryRows.append z.fresh rest.fresh
    have joinedSpec := append_spec z.fresh rest.fresh
    have view : meaning (batch width bits T (x::xs)) c records=
        ⟨(z.answer::rest.answers,z.fresh++rest.fresh),b.records,b.cursor,
          a.words+(b.words+(joined.words+128))+64,a.calls+b.calls⟩ := by
      simp only [batch,meaning_charge,meaning_bind]
      rw [ha.answer,hb.answer]
      simp only [meaning]
      change (⟨(z.answer::rest.answers,(PaperBoundaryRows.append z.fresh rest.fresh).value),b.records,b.cursor,
        a.words+(b.words+(joined.words+128))+64,a.calls+b.calls⟩ : View (List Nat × List Nat))=_
      rw [joinedSpec.1]
    rw [view]
    refine ⟨rfl,hb.represented,hb.closed,
      PaperIndexedWordFrame.keeps_trans _ records a.records b.records ha.frame hb.frame,?_,?_,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with hv | hv
      · subst v;have h:=ha.bounded;rw [ha.answer] at h;exact h
      · apply hb.bounded v;rw [hb.answer];exact hv
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · apply ha.fresh v;rw [ha.answer];exact hv
      · apply hb.fresh v;rw [hb.answer];exact hv
    · have w1 : a.words≤2048*z.visits := ha.words
      have w2 : b.words≤8192*(rest.visits+xs.length+1) := hb.words
      have freshCount : z.fresh.length+1=z.visits := source.visits.symm
      have w3 : joined.words=64*(z.fresh.length+1) := joinedSpec.2
      change a.words+(b.words+(joined.words+128))+64≤8192*((z.visits+rest.visits)+(x::xs).length+1)
      simp only [List.length_cons];omega
    · have c1 : a.calls≤16*z.visits := ha.calls
      have c2 : b.calls≤16*rest.visits := hb.calls
      change a.calls+b.calls≤16*(z.visits+rest.visits)
      omega

theorem clear_frame {width : Nat} (bits : Nat) (xs : List Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+2≤width) (hx : ∀ x,x∈xs → x<2^bits) :
    Frame bits records (meaning (PaperPositionWordProgram.clears width bits xs) c records).records := by
  intro q hq
  exact PaperPositionWordProgram.clears_frame bits xs c records q hw hx (fun x h => hq x (hx x h))

def program (width bits T : Nat) (input : List (Nat × Nat)) : Program width (List (Nat × List Nat)) :=
  let starts := PaperFringeReconstruct.second input
  let vertices := PaperFringeReconstruct.first input
  charge (starts.words+vertices.words+64) (bind (batch width bits T starts.value) (fun walked =>
    let paired := PaperFringeReconstruct.pair vertices.value walked.1
    charge (paired.words+64) (bind (PaperPositionWordProgram.clears width bits walked.2) (fun _ =>
      PaperGroupingWord.group width bits paired.value))))

structure Correct (bits : Nat) (view : View (List (Nat × List Nat))) (state : CertificateMachine.State Nat)
    (F : MemoWalk.Forest) (input : List (Nat × Nat)) (visits : Nat) : Prop where
  answer : view.answer=(PaperFringeReconstruct.reconstruct F input).value
  represented : PaperMachineWord.Rep bits view.records state
  reset : PaperPositionWordModel.Rep bits view.records (fun _ => none)
  words : view.words≤131072*(input.length+visits+1)
  calls : view.calls≤64*(input.length+visits+1)

set_option maxHeartbeats 1000000 in
theorem correct {width : Nat} (bits T : Nat) (input : List (Nat × Nat))
    (state : CertificateMachine.State Nat) (hs : StoredExecutable.Supported state)
    (records : List Entry) (c : Cursor) (hm : PaperMachineWord.Rep bits records state)
    (hc : PaperCertificateWord.Closed bits state.certificate.heap)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hT : T<2^bits)
    (hx : ∀ z,z∈input → z.1<2^bits ∧ z.2<2^bits) (hn : input.length<2^bits) :
    Correct bits (meaning (program width bits T input) c records) state (StoredExecutable.forest state T hs) input
      (MemoWalk.batch (StoredExecutable.forest state T hs) (input.map Prod.snd) (fun _ => none)).visits := by
  let F := StoredExecutable.forest state T hs
  let walked := MemoWalk.batch F (input.map Prod.snd) (fun _ => none)
  let a := meaning (batch width bits T (input.map Prod.snd)) c records
  have ha := batch_meaning bits T (input.map Prod.snd) state hs records c (fun _ => none) hm.certificate hc hmem
    (by intro x y hx he;cases he) (by intro x y he;cases he) hw hsize hT
    (by intro x he;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp he;exact (hx z hz).2)
  let b := meaning (PaperPositionWordProgram.clears width bits walked.fresh) a.cursor a.records
  have haFresh : ∀ x,x∈walked.fresh → x<2^bits := by
    intro x he;apply ha.fresh x;rw [ha.answer];exact he
  have hb := PaperPositionWordProgram.clears_meaning (width:=width) bits walked.fresh a.cursor a.records walked.memo
    ha.represented (by omega) haFresh
  have reset : PaperPositionWordModel.Rep bits b.records (fun _ => none) := by
    rw [reset_empty] at hb;exact hb.1
  have frameB := clear_frame (width:=width) bits walked.fresh a.records a.cursor (by omega) haFresh
  have machineA := machine_frame bits records a.records state hm ha.frame hsize
  have machineB := machine_frame bits a.records b.records state machineA frameB hsize
  let pairs := List.zip (input.map Prod.fst) walked.answers
  have pairBounds : ∀ z,z∈pairs → z.2<2^bits ∧ z.1<2^bits := by
    intro z hz
    have members := List.of_mem_zip hz
    refine ⟨?_,?_⟩
    · apply ha.bounded z.2;rw [ha.answer];exact members.2
    · obtain ⟨p,hp,he⟩ := List.mem_map.mp members.1
      rw [←he];exact (hx p hp).1
  have pairCount : pairs.length≤input.length := by
    simp only [pairs,List.length_zip,List.length_map];exact Nat.min_le_left _ _
  let grouped := meaning (PaperGroupingWord.group width bits pairs) b.cursor b.records
  have hg := PaperGroupingWord.group_correct (width:=width) bits pairs b.records b.cursor hw pairBounds (by omega)
  have groupReset : PaperPositionWordModel.Rep bits grouped.records (fun _ => none) := by
    intro x hxb
    rw [hg.2.1 _ ⟨3,0,x,by decide,Nat.two_pow_pos bits,hxb,rfl⟩]
    exact reset x hxb
  have groupMachine := PaperGroupingWordModel.machine_frame bits b.records grouped.records state machineB hg.2.1 hsize
  have starts := PaperFringeReconstruct.second_refines input
  have vertices := PaperFringeReconstruct.first_refines input
  have pair := PaperFringeReconstruct.pair_refines (input.map Prod.fst) walked.answers
  have sameAnswers := (FringeProgram.batch_refines F (input.map Prod.snd) (fun _ => none)).1
  have sourceGroup : (PaperFringeReconstruct.reconstruct F input).value=(PaperRecordingGroups.group pairs).value := by
    simp only [PaperFringeReconstruct.reconstruct,starts.1,vertices.1,
      (PaperFringeWalk.batch_refines F (input.map Prod.snd) (fun _ => none)).1,sameAnswers]
    change (PaperRecordingGroups.group (PaperFringeReconstruct.pair (input.map Prod.fst) walked.answers).value).value=_
    rw [pair.1]
  have view : meaning (program width bits T input) c records=
      ⟨grouped.answer,grouped.records,grouped.cursor,
        a.words+(b.words+grouped.words+(PaperFringeReconstruct.pair (input.map Prod.fst) walked.answers).words+64)+
          ((PaperFringeReconstruct.second input).words+(PaperFringeReconstruct.first input).words+64),
        a.calls+(b.calls+grouped.calls)⟩ := by
    simp only [program,starts.1,vertices.1,meaning_charge,meaning_bind]
    rw [ha.answer,pair.1]
    rfl
  have sound : MemoWalk.Sound F (fun _ => none) := by intro x y he;cases he
  have visits : walked.visits=(input.map Prod.snd).length+walked.fresh.length :=
    (MemoWalk.batch_correct F (input.map Prod.snd) (fun _ => none) sound).visits
  rw [view]
  refine ⟨hg.1.trans sourceGroup.symm,groupMachine,groupReset,?_,?_⟩
  · have w1 : a.words≤8192*(walked.visits+input.length+1) := by simpa only [List.length_map] using ha.words
    have w2 : b.words=12*walked.fresh.length+24 := hb.2.2
    have w3 : grouped.words≤8192*(pairs.length+1) := hg.2.2.1
    have w4 : (PaperFringeReconstruct.pair (input.map Prod.fst) walked.answers).words≤128*input.length+64 := by
      have h:=pair.2;simp only [PaperVerifierMeter.units,List.length_map] at h;omega
    have w5 : (PaperFringeReconstruct.second input).words≤128*input.length+64 := by have h:=starts.2;unfold PaperVerifierMeter.units at h;omega
    have w6 : (PaperFringeReconstruct.first input).words≤128*input.length+64 := by have h:=vertices.2;unfold PaperVerifierMeter.units at h;omega
    change a.words+(b.words+grouped.words+(PaperFringeReconstruct.pair (input.map Prod.fst) walked.answers).words+64)+
      ((PaperFringeReconstruct.second input).words+(PaperFringeReconstruct.first input).words+64)≤131072*(input.length+walked.visits+1)
    have count : walked.fresh.length≤walked.visits := by simp only [List.length_map] at visits;omega
    omega
  · have c1 : a.calls≤16*walked.visits := ha.calls
    have c2 : b.calls=walked.fresh.length := hb.2.1
    have c3 : grouped.calls≤8*(pairs.length+1) := hg.2.2.2.1
    have count : walked.fresh.length≤walked.visits := by simp only [List.length_map] at visits;omega
    change a.calls+(b.calls+grouped.calls)≤64*(input.length+walked.visits+1)
    omega

set_option maxHeartbeats 1000000 in
theorem stored_mean {width : Nat} (bits T : Nat) (input : List (Nat × Nat))
    (state : CertificateMachine.State Nat) (shape : Shape Nat) (cells : Nat → List Nat)
    (hv : CertificateRecord.Valid state.certificate shape) (he : CertificateFootprint.Exact state.certificate shape)
    (hs : StoredExecutable.Supported state) (records : List Entry) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperCertificateWord.Closed bits state.certificate.heap)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hT : T<2^bits)
    (hx : ∀ z,z∈input → z.1<2^bits ∧ z.2<2^bits) (hn : input.length<2^bits)
    (hroom : records.length+256*(input.length+EventCharge.laterEvents T (CertificateHeap.interpret cells shape)+1)<2^(width-2)) :
    let spec := meaning (program width bits T input) c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed (program width bits T input) (old seed)).value.2 spec.records ∧
      (run seed (program width bits T input) (old seed)).value.1=
        (PaperFringeReconstruct.reconstruct (StoredExecutable.forest state T hs) input).value ∧
      (run seed (program width bits T input) (old seed)).value.2.cursor=spec.cursor) ∧
    PaperMachineWord.Rep bits spec.records state ∧ PaperPositionWordModel.Rep bits spec.records (fun _ => none) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed (program width bits T input) (old seed)))≤
      137438953472*(input.length+EventCharge.laterEvents T (CertificateHeap.interpret cells shape)+1)*PaperAffineHash.samples width := by
  have support := StoredExecutable.forest_eq state shape T hv he hs
  have visits := (StoredCertificateWalk.walk_bound state.certificate shape cells T hv he (input.map Prod.snd)).2
  rw [←support] at visits
  simp only [List.length_map] at visits
  have spec := correct (width:=width) bits T input state hs records c hm hc hmem hw hsize hT hx hn
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) (program width bits T input) old c records hd hcur
    (by have h:=spec.calls;omega)
  refine ⟨?_,spec.represented,spec.reset,?_⟩
  · intro seed
    exact ⟨(law.1 seed).1,(law.1 seed).2.1.trans spec.answer,(law.1 seed).2.2⟩
  · have bound : (meaning (program width bits T input) c records).words+
        262144*((meaning (program width bits T input) c records).calls+1)≤
        137438953472*(input.length+EventCharge.laterEvents T (CertificateHeap.interpret cells shape)+1) := by
      have h1:=spec.words;have h2:=spec.calls;omega
    exact Nat.le_trans law.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) bound)

end DynamicLexBFS.PaperFringeMean
