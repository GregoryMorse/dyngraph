module
public import PaperOuterModel

@[expose] public section

/-! Actual level-boundary truncation and stitching, including failed peeks,
the reserved first boundary and every resumed suffix vertex. Array accesses
are RAM words; the two level-store queries are indexed requests. -/
namespace DynamicLexBFS.PaperBoundaryProgram
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def push (state : BoundaryArray.State) (value : Nat) : Result BoundaryArray.State :=
  ⟨⟨RankStore.put state.values (state.count+1) (some value),state.count+1⟩,64,0⟩

theorem push_refines (state : BoundaryArray.State) (value : Nat) :
    (push state value).value=(BoundaryArray.push state value).1 ∧ units (push state value) ≤ 128 :=
  ⟨rfl,by change 64 ≤ 128; decide⟩

def pop (state : BoundaryArray.State) : Result BoundaryArray.State :=
  ⟨⟨RankStore.put state.values state.count none,state.count-1⟩,64,0⟩

theorem pop_refines (state : BoundaryArray.State) :
    (pop state).value=(BoundaryArray.pop state).1 ∧ units (pop state) ≤ 128 :=
  ⟨rfl,by change 64 ≤ 128; decide⟩

def loop (T : Nat) : Nat → BoundaryArray.State → Result BoundaryArray.State
  | 0,state => ⟨state,128,0⟩
  | fuel+1,state =>
    if state.count=0 then ⟨state,128,0⟩ else
    match BoundaryArray.peek state with
    | none => ⟨state,128,0⟩
    | some value => if value<T then ⟨state,128,0⟩ else
      let cut := pop state
      let rest := loop T fuel cut.value
      ⟨rest.value,cut.words+rest.words+128,cut.requests+rest.requests⟩

theorem loop_refines (T fuel : Nat) (state : BoundaryArray.State) :
    (loop T fuel state).value=(BoundaryTrim.loop T fuel state).1 ∧
    units (loop T fuel state) ≤ 512*(BoundaryTrim.loop T fuel state).2+64 := by
  induction fuel generalizing state with
  | zero => exact ⟨rfl,by change 128 ≤ 576; decide⟩
  | succ fuel ih =>
    by_cases hc : state.count=0
    · exact ⟨by simp only [loop,BoundaryTrim.loop,ite_eq_left hc],
        by simp only [loop,BoundaryTrim.loop,ite_eq_left hc,units]; omega⟩
    · cases hp : BoundaryArray.peek state with
      | none => exact ⟨by simp only [loop,BoundaryTrim.loop,ite_eq_right hc,hp],
          by simp only [loop,BoundaryTrim.loop,ite_eq_right hc,hp,units]; omega⟩
      | some value =>
        by_cases hv : value<T
        · exact ⟨by simp only [loop,BoundaryTrim.loop,ite_eq_right hc,hp,ite_eq_left hv],
            by simp only [loop,BoundaryTrim.loop,ite_eq_right hc,hp,ite_eq_left hv,units]; omega⟩
        · have hd := pop_refines state
          have ht := ih (BoundaryArray.pop state).1
          refine ⟨by simp only [loop,BoundaryTrim.loop,ite_eq_right hc,hp,ite_eq_right hv,hd.1,ht.1],?_⟩
          simp only [loop,BoundaryTrim.loop,ite_eq_right hc,hp,ite_eq_right hv,hd.1,units]
          simp only [units] at hd ht
          omega

def restore (state : BoundaryArray.State) : Result BoundaryArray.State :=
  if state.count=0 then
    let out := push state 1
    ⟨out.value,out.words+64,out.requests⟩
  else ⟨state,128,0⟩

theorem restore_refines (state : BoundaryArray.State) :
    (restore state).value=(BoundaryTrim.restore state).1 ∧
    units (restore state) ≤ 512*(BoundaryTrim.restore state).2+64 := by
  by_cases hc : state.count=0
  · have h := push_refines state 1
    refine ⟨by simp only [restore,BoundaryTrim.restore,ite_eq_left hc,h.1],?_⟩
    simp only [restore,BoundaryTrim.restore,ite_eq_left hc,units]
    simp only [units] at h
    omega
  · exact ⟨by simp only [restore,BoundaryTrim.restore,ite_eq_right hc],
      by simp only [restore,BoundaryTrim.restore,ite_eq_right hc,units]; omega⟩

def trim (state : BoundaryArray.State) (T : Nat) : Result BoundaryArray.State :=
  let cut := loop T (state.count+1) state
  let ready := restore cut.value
  ⟨ready.value,cut.words+ready.words+64,cut.requests+ready.requests⟩

theorem trim_refines (state : BoundaryArray.State) (T : Nat) :
    (trim state T).value=(BoundaryTrim.trim state T).1 ∧
    units (trim state T) ≤ 2048*((BoundaryTrim.trim state T).2+1) := by
  have hc := loop_refines T (state.count+1) state
  have hr := restore_refines (BoundaryTrim.loop T (state.count+1) state).1
  refine ⟨by simp only [trim,hc.1,hr.1,BoundaryTrim.trim],?_⟩
  simp only [trim,hc.1,BoundaryTrim.trim,units]
  simp only [units] at hc hr
  omega

def step (r : α) (levels : α → Nat) (state : BoundaryArray.State) (prev : α) (time : Nat) (v : α) :
    Result BoundaryArray.State :=
  if BoundaryTrace.changeLevel r levels prev v then
    if BoundaryArray.peek state=some (time-1) then ⟨state,128,2⟩ else
      let grown := push state (time-1)
      ⟨grown.value,grown.words+128,grown.requests+2⟩
  else ⟨state,128,2⟩

theorem step_refines (r : α) (levels : α → Nat) (state : BoundaryArray.State) (prev : α) (time : Nat) (v : α) :
    (step r levels state prev time v).value=(BoundaryAdvance.step r levels state prev time v).1 ∧
    units (step r levels state prev time v) ≤ 128*(BoundaryAdvance.step r levels state prev time v).2 := by
  by_cases hc : BoundaryTrace.changeLevel r levels prev v=true
  · by_cases hp : BoundaryArray.peek state=some (time-1)
    · exact ⟨by simp only [step,BoundaryAdvance.step,ite_eq_left hc,ite_eq_left hp],
        by simp only [step,BoundaryAdvance.step,ite_eq_left hc,ite_eq_left hp,units]; omega⟩
    · have h := push_refines state (time-1)
      refine ⟨by simp only [step,BoundaryAdvance.step,ite_eq_left hc,ite_eq_right hp,h.1],?_⟩
      simp only [step,BoundaryAdvance.step,ite_eq_left hc,ite_eq_right hp,units]
      simp only [units] at h
      omega
  · exact ⟨by simp only [step,BoundaryAdvance.step,ite_eq_right hc],
      by simp only [step,BoundaryAdvance.step,ite_eq_right hc,units]; omega⟩

def run (r : α) (levels : α → Nat) : BoundaryArray.State → α → Nat → List α → Result BoundaryArray.State
  | state,_,_,[] => ⟨state,64,0⟩
  | state,prev,time,v::vs =>
    let changed := step r levels state prev time v
    let rest := run r levels changed.value v (time+1) vs
    ⟨rest.value,changed.words+rest.words+64,changed.requests+rest.requests⟩

theorem run_refines (r : α) (levels : α → Nat) (state : BoundaryArray.State) (prev : α) (time : Nat) (xs : List α) :
    (run r levels state prev time xs).value=(BoundaryResume.run r levels state prev time xs).1 ∧
    units (run r levels state prev time xs) ≤ 512*(BoundaryResume.run r levels state prev time xs).2+64 := by
  induction xs generalizing state prev time with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    have hc := step_refines r levels state prev time v
    have ht := ih (BoundaryAdvance.step r levels state prev time v).1 v (time+1)
    refine ⟨by simp only [run,hc.1,ht.1,BoundaryResume.run],?_⟩
    simp only [run,hc.1,BoundaryResume.run,units]
    simp only [units] at hc ht
    omega

end DynamicLexBFS.PaperBoundaryProgram
