module
public import PaperCutPreparation

@[expose] public section

/-! The retained-prefix visited view needs no prefix copy. A fresh marked
set overrides the old position predicate. Each query uses at most two real
indexed requests, each mark one. These operation laws are derived here. -/
namespace DynamicLexBFS.PaperPrefixView
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def view (position : α → Option Nat) (T : Nat) (marked : α → Bool) (v : α) : Bool :=
  if marked v then true else PrefixVisited.prefixFlag position T v

def read (position : α → Option Nat) (T : Nat) (marked : α → Bool) (v : α) : Result Bool :=
  if marked v then ⟨true,64,1⟩ else
    ⟨match position v with | none => false | some i => decide (i ≤ T),64,2⟩

omit [DecidableEq α] in
theorem read_spec (position : α → Option Nat) (T : Nat) (marked : α → Bool) (v : α) :
    (read position T marked v).value=view position T marked v ∧
      (read position T marked v).words=64 ∧ (read position T marked v).requests ≤ 2 := by
  unfold read view
  cases marked v with
  | false => exact ⟨rfl,rfl,by change 2 ≤ 2; decide⟩
  | true => exact ⟨rfl,rfl,by change 1 ≤ 2; decide⟩

omit [DecidableEq α] in
theorem empty_view (position : α → Option Nat) (T : Nat) :
    view position T (fun _ => false)=PrefixVisited.prefixFlag position T := rfl

def mark (marked : α → Bool) (v : α) : Result (α → Bool) :=
  ⟨IndexedReach.mark marked v,64,1⟩

theorem mark_spec (position : α → Option Nat) (T : Nat) (marked : α → Bool) (v : α) :
    view position T (mark marked v).value=IndexedReach.mark (view position T marked) v ∧
      (mark marked v).words=64 ∧ (mark marked v).requests=1 := by
  refine ⟨?_,rfl,rfl⟩
  funext w
  by_cases he : w=v <;> simp [view,mark,IndexedReach.mark,he]

theorem finish_represents (succ pred : α → List α) (r : α) (fuel time T : Nat)
    (position : α → Option Nat) (state : LeafMachine.State α) (marked : α → Bool)
    (hv : state.visited=view position T marked) :
    ∃ finalMarked, (LeafCompletion.finish succ pred r fuel time state).state.visited=
      view position T finalMarked := by
  induction fuel generalizing time state marked with
  | zero => exact ⟨marked,hv⟩
  | succ fuel ih =>
    cases hf : (IndexedFront.peek state.base.partition).1 with
    | none => exact ⟨marked,by simpa only [LeafCompletion.finish,hf] using hv⟩
    | some pair =>
      rcases pair with ⟨source,v⟩
      by_cases hb : (IndexedReach.test pred r state.visited v).1=true
      · have hs : (LeafMachine.advance succ state source v time).1.visited=
            view position T (mark marked v).value := by
          change IndexedReach.mark state.visited v=_
          rw [hv,← (mark_spec position T marked v).1]
        obtain ⟨finalMarked,hi⟩ := ih (time+1) (LeafMachine.advance succ state source v time).1
          (mark marked v).value hs
        exact ⟨finalMarked,by simpa only [LeafCompletion.finish,hf,ite_eq_left hb] using hi⟩
      · exact ⟨marked,by simpa only [LeafCompletion.finish,hf,ite_eq_right hb] using hv⟩

/-- Conservative operation substitution: replace every abstract indexed
request by a macro with at most 64 scalar/control words and two plain
dictionary requests. This pays for the derived prefix view; other requests
are deliberately overcharged. Internal dictionary time is still separate. -/
def lift {β : Type} (out : Result β) : Result β :=
  ⟨out.value,out.words+64*out.requests,2*out.requests⟩

theorem lift_volume {β : Type} (out : Result β) :
    (lift out).value=out.value ∧ units (lift out) ≤ 66*units out := by
  refine ⟨rfl,?_⟩
  simp only [lift,units]
  omega

end DynamicLexBFS.PaperPrefixView
