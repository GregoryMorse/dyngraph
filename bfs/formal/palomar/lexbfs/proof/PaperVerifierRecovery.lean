module
public import PaperVerifierMeter

@[expose] public section

/-! Complete record-machine work for reachable-order recovery and a single
specified-time partition query. Collapsed subtrees are gathered once and
accumulator tails avoid repeated concatenation. No dictionary is consulted. -/
namespace DynamicLexBFS.PaperVerifierRecovery
open History PaperVerifierMeter SliceMarks
variable {α : Type}

def append : List α → List α → Result (List α)
  | [],tail => ⟨tail,64,0⟩
  | v::vs,tail =>
      let out := append vs tail
      ⟨v::out.value,out.words+64,out.requests⟩

theorem append_refines (C tail : List α) :
    (append C tail).value=(TreeGather.append C tail).1 ∧
      units (append C tail) ≤ 128*(C.length+1) := by
  induction C with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons v vs ih =>
    refine ⟨?_,?_⟩
    · simp only [append,TreeGather.append,ih.1]
    · simp only [append,units,List.length_cons] at *
      omega

theorem append_requests (C tail : List α) : (append C tail).requests=0 := by
  induction C with
  | nil => rfl
  | cons v vs ih => exact ih

def gather : Tree α → List α → Result (List α)
  | .cell C,tail =>
      let out := append C tail
      ⟨out.value,out.words+64,out.requests⟩
  | .done v _,tail => ⟨v::tail,64,0⟩
  | .branch _ _ _ l r,tail =>
      let right := gather r tail
      let left := gather l right.value
      ⟨left.value,right.words+left.words+64,right.requests+left.requests⟩

theorem gather_refines (h : Tree α) (tail : List α) :
    (gather h tail).value=(TreeGather.collect h tail).1 ∧
      units (gather h tail) ≤ 256*(Size.nodes h+(vertices h).length) := by
  induction h generalizing tail with
  | cell C =>
    have hp := append_refines C tail
    refine ⟨hp.1,?_⟩
    simp only [gather,units,Size.nodes,vertices]
    simp only [units] at hp
    omega
  | done v t => exact ⟨rfl,by change 64 ≤ 512; decide⟩
  | branch k t cache l r ihl ihr =>
    have hr := ihr tail
    have hl := ihl (TreeGather.collect r tail).1
    refine ⟨?_,?_⟩
    · simp only [gather,TreeGather.collect,hr.1,hl.1]
    · simp only [gather,hr.1,units,Size.nodes,vertices,List.length_append]
      simp only [units] at hr hl
      omega

theorem gather_requests (h : Tree α) (tail : List α) : (gather h tail).requests=0 := by
  induction h generalizing tail with
  | cell C => exact append_requests C tail
  | done v t => rfl
  | branch k t cache l r ihl ihr =>
    change (gather r tail).requests+(gather l (gather r tail).value).requests=0
    rw [ihr tail,ihl _]

def fringeCollect (T : Nat) : Tree α → List (List α) → Result (List (List α))
  | .cell C,tail => ⟨if C=[] then tail else C::tail,64,0⟩
  | .done v t,tail => ⟨if T<t then [v]::tail else tail,64,0⟩
  | self@(.branch _ t _ l r),tail =>
      if T<t then
        let members := gather self []
        ⟨if members.value=[] then tail else members.value::tail,members.words+64,members.requests⟩
      else
        let right := fringeCollect T r tail
        let left := fringeCollect T l right.value
        ⟨left.value,right.words+left.words+64,right.requests+left.requests⟩

theorem fringe_refines (T : Nat) (h : Tree α) (tail : List (List α)) :
    (fringeCollect T h tail).value=(FringeOutput.collect T h tail).1 ∧
      units (fringeCollect T h tail) ≤ 512*(Size.nodes h+(vertices h).length) := by
  induction h generalizing tail with
  | cell C => exact ⟨rfl,by simp only [fringeCollect,units,Size.nodes,vertices]; omega⟩
  | done v t => exact ⟨rfl,by change 64 ≤ 1024; decide⟩
  | branch k t cache l r ihl ihr =>
    by_cases ht : T<t
    · have hg := gather_refines (.branch k t cache l r) []
      refine ⟨?_,?_⟩
      · simp only [fringeCollect,FringeOutput.collect,ite_eq_left ht,hg.1]
      · simp only [fringeCollect,ite_eq_left ht,units]
        simp only [units] at hg
        simp only [Size.nodes,vertices,List.length_append] at *
        omega
    · have hr := ihr tail
      have hl := ihl (FringeOutput.collect T r tail).1
      refine ⟨?_,?_⟩
      · simp only [fringeCollect,FringeOutput.collect,ite_eq_right ht,hr.1,hl.1]
      · simp only [fringeCollect,ite_eq_right ht,hr.1,units,Size.nodes,vertices,List.length_append]
        simp only [units] at hr hl
        omega

theorem fringe_requests (T : Nat) (h : Tree α) (tail : List (List α)) :
    (fringeCollect T h tail).requests=0 := by
  induction h generalizing tail with
  | cell C => rfl
  | done v t => rfl
  | branch k t cache l r ihl ihr =>
    by_cases ht : T<t
    · simp only [fringeCollect,ite_eq_left ht]
      exact gather_requests _ _
    · simp only [fringeCollect,ite_eq_right ht]
      rw [ihr tail,ihl _]

def query (T : Nat) (h : Tree α) : Result (List (List α)) :=
  let out := fringeCollect T h []
  ⟨out.value,out.words+64,out.requests⟩

theorem query_correct_words (T : Nat) (h : Tree α) :
    (query T h).value=fringe (cut T h) ∧ units (query T h) ≤ 2048*TreeCompare.weight h := by
  have hf := fringe_refines T h []
  have hs := FringeOutput.query_correct_cost T h
  have hw := StoredSize.payload_bound h
  have hp := TreeCompare.weight_positive h
  refine ⟨hf.1.trans hs.1,?_⟩
  simp only [query,units]
  simp only [units] at hf
  omega

theorem query_requests (T : Nat) (h : Tree α) : (query T h).requests=0 :=
  fringe_requests T h []

def marksCollect : Tree α → List (Mark α) → Result (List (Mark α))
  | .cell _,tail => ⟨tail,64,0⟩
  | self@(.done v t),tail => ⟨⟨v,t,self⟩::tail,64,0⟩
  | self@(.branch (.pop v) t _ _ r),tail =>
      let out := marksCollect r tail
      ⟨⟨v,t,self⟩::out.value,out.words+64,out.requests⟩
  | .branch .root _ _ l r,tail | .branch (.hit _) _ _ l r,tail =>
      let right := marksCollect r tail
      let left := marksCollect l right.value
      ⟨left.value,right.words+left.words+64,right.requests+left.requests⟩

theorem marks_refines (h : Tree α) (tail : List (Mark α)) :
    (marksCollect h tail).value=(SliceMarkProgram.collect h tail).items ∧
      units (marksCollect h tail) ≤ 128*Size.nodes h := by
  induction h generalizing tail with
  | cell C => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | done v t => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | branch k t cache l r ihl ihr =>
    cases k with
    | pop v =>
      have hr := ihr tail
      refine ⟨?_,?_⟩
      · simp only [marksCollect,SliceMarkProgram.collect,hr.1]
      · simp only [marksCollect,units,Size.nodes]
        simp only [units] at hr
        omega
    | root =>
      have hr := ihr tail
      have hl := ihl (SliceMarkProgram.collect r tail).items
      refine ⟨?_,?_⟩
      · simp only [marksCollect,SliceMarkProgram.collect,hr.1,hl.1]
      · simp only [marksCollect,hr.1,units,Size.nodes]
        simp only [units] at hr hl
        omega
    | hit v =>
      have hr := ihr tail
      have hl := ihl (SliceMarkProgram.collect r tail).items
      refine ⟨?_,?_⟩
      · simp only [marksCollect,SliceMarkProgram.collect,hr.1,hl.1]
      · simp only [marksCollect,hr.1,units,Size.nodes]
        simp only [units] at hr hl
        omega

theorem marks_requests (h : Tree α) (tail : List (Mark α)) : (marksCollect h tail).requests=0 := by
  induction h generalizing tail with
  | cell C => rfl
  | done v t => rfl
  | branch k t cache l r ihl ihr =>
    cases k with
    | pop v => exact ihr tail
    | root =>
      change (marksCollect r tail).requests+(marksCollect l (marksCollect r tail).value).requests=0
      rw [ihr tail,ihl _]
    | hit v =>
      change (marksCollect r tail).requests+(marksCollect l (marksCollect r tail).value).requests=0
      rw [ihr tail,ihl _]

def vertexMap : List (Mark α) → Result (List α)
  | [] => ⟨[],64,0⟩
  | m::ms =>
      let tail := vertexMap ms
      ⟨m.vertex::tail.value,tail.words+64,tail.requests⟩

theorem vertex_refines (ms : List (Mark α)) :
    (vertexMap ms).value=(VerifierOrder.vertexMap ms).1 ∧
      units (vertexMap ms) ≤ 128*(ms.length+1) := by
  induction ms with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons m ms ih =>
    refine ⟨?_,?_⟩
    · simp only [vertexMap,VerifierOrder.vertexMap,ih.1]
    · simp only [vertexMap,units,List.length_cons] at *
      omega

theorem vertex_requests (ms : List (Mark α)) : (vertexMap ms).requests=0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih => exact ih

def recover (h : Tree α) : Result (List α) :=
  let collected := marksCollect h []
  let mapped := vertexMap collected.value
  ⟨mapped.value,collected.words+mapped.words+64,collected.requests+mapped.requests⟩

theorem recover_refines (h : Tree α) :
    (recover h).value=(VerifierOrder.recover h).1 ∧ units (recover h) ≤ 512*Size.nodes h := by
  have hc := marks_refines h []
  have hm := vertex_refines (SliceMarkProgram.collect h []).items
  have hitems := congrArg List.length (SliceMarkProgram.collect_items h [])
  simp only [List.length_append,List.length_nil,Nat.add_zero] at hitems
  have he := SliceMarkProgram.collect_emitted h []
  have hb := SliceMarkProgram.collect_counts h []
  have hp : 0 < Size.nodes h := by cases h <;> simp only [Size.nodes] <;> omega
  refine ⟨?_,?_⟩
  · simp only [recover,hc.1,hm.1,VerifierOrder.recover]
  · simp only [recover,hc.1,units]
    simp only [units] at hc hm
    omega

theorem recover_requests (h : Tree α) : (recover h).requests=0 := by
  change (marksCollect h []).requests+(vertexMap (marksCollect h []).value).requests=0
  rw [marks_requests,vertex_requests]

theorem recorded_recoveries [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : Completion.RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    ((recover h).value=order ∧ units (recover h) ≤ 512*Size.nodes h) ∧
    (∀ T, IndexedSplit.Cellwise (query T h).value
      (fringe (run E 1 (order.take T) (Size.initial r V))) ∧
      units (query T h) ≤ 2048*TreeCompare.weight h) := by
  refine ⟨⟨(recover_refines h).1.trans (VerifierOrder.stored_recovery E r V order h hr hn ho he).1,
    (recover_refines h).2⟩,?_⟩
  intro T
  refine ⟨?_,(query_correct_words T h).2⟩
  rw [(query_correct_words T h).1]
  exact VerifierProjection.equivalent_fringe ((cut_equiv T he).trans (VerifierProjection.time_cut E r V order T))

end DynamicLexBFS.PaperVerifierRecovery
