module
public import PaperCleanupJoinMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2 / LEX:lem:levels and LEX:thm:complexity. The actual maintained
level replies choose each boundary branch. Endpoint array reads/writes and
loop control are paid RAM operations, using the existing array primitive law.
No precomputed level sequence or desired boundary list is an execution input. -/
namespace DynamicLexBFS.PaperBoundaryFillMean
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperVerifierMeter

def advance (r prev v left right time : Nat) (state : BoundaryArray.State) : BoundaryArray.State :=
  if decide (v≠r ∧ prev≠r ∧ right≠left) then
    if BoundaryArray.peek state=some (time-1) then state
    else (PaperBoundaryProgram.push state (time-1)).value
  else state

theorem advance_source (r prev v time : Nat) (levels : Nat → Nat) (state : BoundaryArray.State) :
    advance r prev v (levels prev) (levels v) time state=
      (PaperBoundaryProgram.step r levels state prev time v).value := by
  unfold advance
  change (if BoundaryTrace.changeLevel r levels prev v then
    if BoundaryArray.peek state=some (time-1) then state else (PaperBoundaryProgram.push state (time-1)).value
    else state)=_
  by_cases changed : BoundaryTrace.changeLevel r levels prev v=true
  · by_cases duplicate : BoundaryArray.peek state=some (time-1)
    · simp only [PaperBoundaryProgram.step,ite_eq_left changed,ite_eq_left duplicate]
    · simp only [PaperBoundaryProgram.step,ite_eq_left changed,ite_eq_right duplicate]
  · simp only [PaperBoundaryProgram.step,ite_eq_right changed]

theorem advance_work (r prev v time : Nat) (levels : Nat → Nat) (state : BoundaryArray.State) :
    (PaperBoundaryProgram.step r levels state prev time v).words+64≤256 ∧
      (PaperBoundaryProgram.step r levels state prev time v).requests=2 := by
  by_cases changed : BoundaryTrace.changeLevel r levels prev v=true
  · by_cases duplicate : BoundaryArray.peek state=some (time-1)
    · simp only [PaperBoundaryProgram.step,ite_eq_left changed,ite_eq_left duplicate]
      decide
    · simp only [PaperBoundaryProgram.step,ite_eq_left changed,ite_eq_right duplicate,PaperBoundaryProgram.push]
      decide
  · simp only [PaperBoundaryProgram.step,ite_eq_right changed]
    decide

theorem advance_count (r prev v left right time : Nat) (state : BoundaryArray.State) :
    (advance r prev v left right time state).count≤state.count+1 := by
  unfold advance
  split
  · split
    · exact Nat.le_add_right _ _
    · exact Nat.le_refl _
  · exact Nat.le_add_right _ _

def program (width bits r : Nat) : BoundaryArray.State → Nat → Nat → List Nat → Program width BoundaryArray.State
  | state,_,_,[] => .halt state 64
  | state,prev,time,v::vs => charge 256
      (bind (PaperDynamicScalar.read width bits .level prev) (fun left =>
        bind (PaperDynamicScalar.read width bits .level v) (fun right =>
          program width bits r (advance r prev v (left.getD 0) (right.getD 0) time state) v (time+1) vs)))

theorem program_meaning {width : Nat} (bits r prev time : Nat) (xs : List Nat) (state : BoundaryArray.State)
    (tree : CircularTree.State Nat) (visited done : Nat → Bool) (bounds : Nat → Option Nat)
    (records : List Entry) (c : Cursor)
    (hm : PaperDynamicScalar.Rep bits records (PaperDynamicScalar.project tree visited done bounds))
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hp : prev<2^bits) (hx : ∀ v,v∈xs → v<2^bits) :
    let out := meaning (program width bits r state prev time xs) c records
    out.answer=(PaperBoundaryProgram.run r (fun v => (tree.level v).getD 0) state prev time xs).value ∧
      out.records=records ∧ out.words=384*xs.length+64 ∧ out.calls=2*xs.length ∧
      out.answer.count≤state.count+xs.length := by
  induction xs generalizing state prev time c with
  | nil => exact ⟨rfl,rfl,rfl,rfl,Nat.le_refl _⟩
  | cons v vs ih =>
    have hv := hx v List.mem_cons_self
    have left := PaperDynamicScalar.read_correct (width:=width) bits .level prev records
      (PaperDynamicScalar.project tree visited done bounds) c hm hw hb hp
    have right := PaperDynamicScalar.read_correct (width:=width) bits .level v records
      (PaperDynamicScalar.project tree visited done bounds) (PaperLinearPolicy.choose c records.length) hm hw hb hv
    let next := advance r prev v ((tree.level prev).getD 0) ((tree.level v).getD 0) time state
    have tail := ih (state:=next) (prev:=v) (time:=time+1)
      (c:=PaperLinearPolicy.choose (PaperLinearPolicy.choose c records.length) records.length) hv
      (fun u hu => hx u (List.mem_cons_of_mem v hu))
    have step : next=(PaperBoundaryProgram.step r (fun u => (tree.level u).getD 0) state prev time v).value :=
      advance_source r prev v time (fun u => (tree.level u).getD 0) state
    have growth : next.count≤state.count+1 := advance_count r prev v _ _ time state
    dsimp only [next] at tail growth step
    simp only [program,meaning_charge,meaning_bind,left,right,PaperDynamicScalar.project]
    refine ⟨?_,tail.2.1,?_,?_,?_⟩
    · rw [tail.1,step];rfl
    · have h:=tail.2.2.1;simp only [List.length_cons];omega
    · have h:=tail.2.2.2.1;simp only [List.length_cons];omega
    · have h:=tail.2.2.2.2;simp only [List.length_cons];omega

theorem correct_mean {width : Nat} (bits r prev time : Nat) (xs : List Nat) (state : BoundaryArray.State)
    (tree : CircularTree.State Nat) (visited done : Nat → Bool) (bounds : Nat → Option Nat)
    (records : List Entry) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hold : ∀ seed,PaperLinearDictionary.Model seed (old seed) records)
    (control : ∀ seed,(old seed).cursor=c)
    (hm : PaperDynamicScalar.Rep bits records (PaperDynamicScalar.project tree visited done bounds))
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hp : prev<2^bits) (hx : ∀ v,v∈xs → v<2^bits)
    (room : records.length+2*xs.length<2^(width-2)) :
    let client := program width bits r state prev time xs
    let spec := meaning client c records
    spec.answer.count≤state.count+xs.length ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 records ∧
      (run seed client (old seed)).value.2.cursor=spec.cursor ∧
      (run seed client (old seed)).value.1=
        (PaperBoundaryProgram.run r (fun v => (tree.level v).getD 0) state prev time xs).value) ∧
    PaperAffineHash.mean (fun seed => units (run seed client (old seed)))≤
      1048576*(xs.length+1)*PaperAffineHash.samples width := by
  let client := program width bits r state prev time xs
  let spec := meaning client c records
  have view := program_meaning bits r prev time xs state tree visited done bounds records c hm hw hb hp hx
  have executed := PaperRequestMean.correct_mean (by omega : 2≤width) client old c records hold control
    (by rw [view.2.2.2.1];exact room)
  refine ⟨view.2.2.2.2,?_,?_⟩
  · intro seed
    refine ⟨?_,(executed.1 seed).2.2,(executed.1 seed).2.1.trans view.1⟩
    rw [←view.2.1];exact (executed.1 seed).1
  · have scalar : spec.words+262144*(spec.calls+1)≤1048576*(xs.length+1) := by
      have words : spec.words=384*xs.length+64 := view.2.2.1
      have calls : spec.calls=2*xs.length := view.2.2.2.1
      omega
    exact Nat.le_trans executed.2 (Nat.mul_le_mul_right _ scalar)

end DynamicLexBFS.PaperBoundaryFillMean
