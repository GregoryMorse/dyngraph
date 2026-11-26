module
public import PaperFirstHitPass

@[expose] public section

/-! A second traversal of the same fixed stored graph clears scratch.
No full-prefix scan or runtime touched-list is created. Every reset and every
stored-row traversal is charged, including duplicate hits. -/
namespace DynamicLexBFS.PaperFirstHitReset
open PaperVerifierMeter PaperFirstHitPass
variable {α : Type} [DecidableEq α]

def clearKeys : List α → (α → Bool) → Result (α → Bool)
  | [],flags => ⟨flags,64,0⟩
  | v::vs,flags =>
    let rest := clearKeys vs (VirtualTree.writeFlag flags v false)
    ⟨rest.value,rest.words+128,rest.requests+1⟩

theorem clearKeys_value (xs : List α) (flags : α → Bool) (v : α) :
    (clearKeys xs flags).value v=if v∈xs then false else flags v := by
  induction xs generalizing flags with
  | nil => simp only [clearKeys,List.not_mem_nil,ite_false]
  | cons p ps ih =>
    change (clearKeys ps (VirtualTree.writeFlag flags p false)).value v=_
    rw [ih]
    by_cases ht : v∈ps <;> by_cases hp : v=p <;>
      simp [List.mem_cons,VirtualTree.writeFlag,ht,hp]

theorem clearKeys_metrics (xs : List α) (flags : α → Bool) :
    (clearKeys xs flags).words=128*xs.length+64 ∧ (clearKeys xs flags).requests=xs.length := by
  induction xs generalizing flags with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    have ht := ih (VirtualTree.writeFlag flags p false)
    simp only [clearKeys,List.length_cons];omega

def run (graph : CircularIndex.State α α) : List α → State α → Result (State α)
  | [],state => ⟨state,64,0⟩
  | p::ps,state =>
    let adjacent := PaperGraphRead.row graph p
    let cleared := clearKeys adjacent.value state.fields.hit
    let next : State α := ⟨⟨state.fields.tree,cleared.value⟩,VirtualTree.writeFlag state.marked p false⟩
    let rest := run graph ps next
    ⟨rest.value,adjacent.words+cleared.words+rest.words+128,
      adjacent.requests+cleared.requests+rest.requests+1⟩

theorem run_tree (graph : CircularIndex.State α α) (xs : List α) (state : State α) :
    (run graph xs state).value.fields.tree=state.fields.tree := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih => exact ih _

theorem run_marked (graph : CircularIndex.State α α) (xs : List α) (state : State α) (v : α) :
    (run graph xs state).value.marked v=if v∈xs then false else state.marked v := by
  induction xs generalizing state with
  | nil => simp only [run,List.not_mem_nil,ite_false]
  | cons p ps ih =>
    rw [run,ih]
    by_cases ht : v∈ps <;> by_cases hp : v=p <;>
      simp [List.mem_cons,VirtualTree.writeFlag,ht,hp]

omit [DecidableEq α] in
theorem touched_cons (graph : CircularIndex.State α α) (p : α) (ps : List α) (v : α) :
    Touched graph (p::ps) v ↔ v∈neighbors graph p ∨ Touched graph ps v := by
  constructor
  · rintro ⟨q,hq,he⟩
    rcases List.mem_cons.mp hq with hq | hq
    · subst q;exact Or.inl he
    · exact Or.inr ⟨q,hq,he⟩
  · rintro (he | ⟨q,hq,he⟩)
    · exact ⟨p,List.mem_cons_self,he⟩
    · exact ⟨q,List.mem_cons_of_mem _ hq,he⟩

theorem run_hit (graph : CircularIndex.State α α) (xs : List α) (state : State α) (v : α) :
    (run graph xs state).value.fields.hit v=if Touched graph xs v then false else state.fields.hit v := by
  induction xs generalizing state with
  | nil => simp [run,Touched]
  | cons p ps ih =>
    rw [run,ih]
    by_cases ht : Touched graph ps v <;> by_cases hp : v∈(PaperGraphRead.row graph p).value <;>
      simp [clearKeys_value,touched_cons,neighbors,ht,hp]

theorem run_bound (graph : CircularIndex.State α α) (rows : α → List Nat) (hm : CircularIndex.Model graph rows)
    (xs : List α) (state : State α) : units (run graph xs state)≤32768*(volume graph xs+1) := by
  induction xs generalizing state with
  | nil => exact by change 64≤32768;decide
  | cons p ps ih =>
    have hr := PaperGraphRead.row_correct_bound graph rows hm p
    have hrb : units (PaperGraphRead.row graph p)≤8192*((neighbors graph p).length+1) := by
      rw [neighbors,hr.1];exact hr.2
    have hc := clearKeys_metrics (neighbors graph p) state.fields.hit
    have ht := ih ⟨⟨state.fields.tree,(clearKeys (neighbors graph p) state.fields.hit).value⟩,
      VirtualTree.writeFlag state.marked p false⟩
    dsimp only [neighbors] at hrb hc ht
    rw [volume_cons]
    simp only [run,units,neighbors]
    simp only [units] at hrb ht
    rw [hc.1,hc.2]
    omega

end DynamicLexBFS.PaperFirstHitReset
