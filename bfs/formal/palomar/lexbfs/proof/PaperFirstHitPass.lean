module
public import PaperFirstHit
public import PaperGraphRead

@[expose] public section

/-! D1 / S03.cost, S03.maintenance: LEX:thm:complexity, lem:aux and
extra:reclamation. Costed mathematical ADT execution, not Lean evaluation.
Scalar allowances cover fixed-field/control work; dictionary requests are
separate. Stored-row traversal and every suffix/candidate iteration are paid.
No retained-prefix initialization, future invariant or scan count is assumed. -/
namespace DynamicLexBFS.PaperFirstHitPass
open PaperVerifierMeter IndexedCost
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  fields : CircularFirstHit.State α
  marked : α → Bool

def project (position : PositionStore.Store α) (T : Nat) (state : State α) : CircularFirstHitResume.State α :=
  ⟨state.fields,PaperPrefixView.view position T state.marked⟩

def neighbors (graph : CircularIndex.State α α) (p : α) := (PaperGraphRead.row graph p).value
def volume (graph : CircularIndex.State α α) (xs : List α) := mass (fun p => (neighbors graph p).length) xs+xs.length

def candidate (r : α) (position : PositionStore.Store α) (T : Nat) (p v : α) (state : State α) : Result (State α) :=
  let seen := PaperPrefixView.read position T state.marked v
  if seen.value || state.fields.hit v then ⟨state,seen.words+64,seen.requests+1⟩ else
    let fixed := PaperFirstHit.settled r position T state.fields.tree v
    if fixed.value then
      ⟨⟨⟨state.fields.tree,IndexedReach.mark state.fields.hit v⟩,state.marked⟩,
        seen.words+fixed.words+64,seen.requests+fixed.requests+2⟩
    else
      let assigned := PaperTreeEdits.assign r state.fields.tree p v
      ⟨⟨⟨assigned.value,IndexedReach.mark state.fields.hit v⟩,state.marked⟩,
        seen.words+fixed.words+assigned.words+64,seen.requests+fixed.requests+assigned.requests+2⟩

theorem candidate_correct (r : α) (position : PositionStore.Store α) (T : Nat) (p v : α) (state : State α) :
    (candidate r position T p v state).value.fields=
      (PaperFirstHit.step r position T (PaperPrefixView.view position T state.marked) p v state.fields).value ∧
    (candidate r position T p v state).value.marked=state.marked ∧
    units (candidate r position T p v state)≤131072 := by
  have hv := PaperPrefixView.read_spec position T state.marked v
  have hf := PaperFirstHit.settled_refines r position T state.fields.tree v
  have ha := PaperTreeEdits.assign_refines r state.fields.tree p v
  by_cases hs : (PaperPrefixView.view position T state.marked v || state.fields.hit v)=true
  · refine ⟨by simp only [candidate,hv.1,PaperFirstHit.step,ite_eq_left hs],
      by simp only [candidate,hv.1,ite_eq_left hs],?_⟩
    simp only [candidate,hv.1,ite_eq_left hs,units];rw [hv.2.1];have h:=hv.2.2;omega
  · by_cases he : (PaperFirstHit.settled r position T state.fields.tree v).value=true
    · refine ⟨by simp only [candidate,hv.1,PaperFirstHit.step,ite_eq_right hs,ite_eq_left he],
        by simp only [candidate,hv.1,ite_eq_right hs,ite_eq_left he],?_⟩
      simp only [candidate,hv.1,ite_eq_right hs,ite_eq_left he,units]
      rw [hv.2.1];have h:=hv.2.2; simp only [units] at hf;omega
    · refine ⟨by simp only [candidate,hv.1,PaperFirstHit.step,ite_eq_right hs,ite_eq_right he],
        by simp only [candidate,hv.1,ite_eq_right hs,ite_eq_right he],?_⟩
      simp only [candidate,hv.1,ite_eq_right hs,ite_eq_right he,units]
      rw [hv.2.1];have h:=hv.2.2;simp only [units] at hf ha;omega

def row (r : α) (position : PositionStore.Store α) (T : Nat) (p : α) : List α → State α → Result (State α)
  | [],state => ⟨state,64,0⟩
  | v::vs,state =>
    let first := candidate r position T p v state
    let rest := row r position T p vs first.value
    ⟨rest.value,first.words+rest.words+64,first.requests+rest.requests⟩

theorem row_correct (r : α) (position : PositionStore.Store α) (T : Nat) (p : α) (xs : List α) (state : State α) :
    (row r position T p xs state).value.fields=
      (PaperFirstHit.row r position T (PaperPrefixView.view position T state.marked) p xs state.fields).value ∧
    (row r position T p xs state).value.marked=state.marked ∧
    units (row r position T p xs state)≤262144*(xs.length+1) := by
  induction xs generalizing state with
  | nil => exact ⟨rfl,rfl,by change 64≤262144;decide⟩
  | cons v vs ih =>
    have first := candidate_correct r position T p v state
    have tail := ih (candidate r position T p v state).value
    refine ⟨?_,tail.2.1.trans first.2.1,?_⟩
    · simpa only [row,PaperFirstHit.row,first.2.1,first.1] using tail.1
    · simp only [row,units,List.length_cons];simp only [units] at first tail;omega

def run (r : α) (position : PositionStore.Store α) (T : Nat) (graph : CircularIndex.State α α) :
    List α → State α → Result (State α)
  | [],state => ⟨state,64,0⟩
  | p::ps,state =>
    let marked := PaperPrefixView.mark state.marked p
    let adjacent := PaperGraphRead.row graph p
    let first := row r position T p adjacent.value ⟨state.fields,marked.value⟩
    let rest := run r position T graph ps first.value
    ⟨rest.value,marked.words+adjacent.words+first.words+rest.words+128,
      marked.requests+adjacent.requests+first.requests+rest.requests⟩

theorem run_equiv (r : α) (position : PositionStore.Store α) (T : Nat) (graph : CircularIndex.State α α)
    (xs : List α) (state : State α) :
    project position T (run r position T graph xs state).value=
      (PaperFirstHit.run r position T (neighbors graph) xs (project position T state)).value := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih =>
    let initial : State α := ⟨state.fields,(PaperPrefixView.mark state.marked p).value⟩
    let first := row r position T p (neighbors graph p) initial
    have hf := row_correct r position T p (neighbors graph p) initial
    have hm := (PaperPrefixView.mark_spec position T state.marked p).1
    have hn : project position T first.value=
        ⟨(PaperFirstHit.row r position T (IndexedReach.mark (PaperPrefixView.view position T state.marked) p)
          p (neighbors graph p) state.fields).value,IndexedReach.mark (PaperPrefixView.view position T state.marked) p⟩ := by
      change (⟨first.value.fields,PaperPrefixView.view position T first.value.marked⟩ : CircularFirstHitResume.State α)=_
      rw [hf.1,hf.2.1]
      change (⟨(PaperFirstHit.row r position T (PaperPrefixView.view position T (PaperPrefixView.mark state.marked p).value)
        p (neighbors graph p) state.fields).value,PaperPrefixView.view position T (PaperPrefixView.mark state.marked p).value⟩ :
        CircularFirstHitResume.State α)=_
      rw [hm]
    have ht := ih first.value
    rw [hn] at ht
    exact ht

omit [DecidableEq α] in
theorem volume_cons (graph : CircularIndex.State α α) (p : α) (ps : List α) :
    volume graph (p::ps)=(neighbors graph p).length+1+volume graph ps := by
  simp only [volume,mass,List.length_cons];omega

theorem run_bound (r : α) (position : PositionStore.Store α) (T : Nat) (graph : CircularIndex.State α α)
    (rows : α → List Nat) (hm : CircularIndex.Model graph rows) (xs : List α) (state : State α) :
    units (run r position T graph xs state)≤1048576*(volume graph xs+1) := by
  induction xs generalizing state with
  | nil => exact by change 64≤1048576;decide
  | cons p ps ih =>
    let initial : State α := ⟨state.fields,(PaperPrefixView.mark state.marked p).value⟩
    have hr := PaperGraphRead.row_correct_bound graph rows hm p
    have hrb : units (PaperGraphRead.row graph p)≤8192*((neighbors graph p).length+1) := by
      rw [neighbors,hr.1];exact hr.2
    have hf := (row_correct r position T p (neighbors graph p) initial).2.2
    have ht := ih (row r position T p (neighbors graph p) initial).value
    dsimp only [initial,neighbors,PaperPrefixView.mark] at hrb hf ht
    rw [volume_cons]
    simp only [run,units,PaperPrefixView.mark,neighbors]
    simp only [units] at hrb hf ht
    omega

theorem candidate_hit_frame (r : α) (position : PositionStore.Store α) (T : Nat) (p v w : α)
    (state : State α) (hw : w≠v) : (candidate r position T p v state).value.fields.hit w=state.fields.hit w := by
  have hr := (PaperPrefixView.read_spec position T state.marked v).1
  by_cases hs : (PaperPrefixView.view position T state.marked v || state.fields.hit v)=true
  · simp only [candidate,hr,ite_eq_left hs]
  · by_cases hf : (PaperFirstHit.settled r position T state.fields.tree v).value=true
    · simp only [candidate,hr,ite_eq_right hs,ite_eq_left hf,IndexedReach.mark,ite_eq_right hw]
    · simp only [candidate,hr,ite_eq_right hs,ite_eq_right hf,IndexedReach.mark,ite_eq_right hw]

theorem row_hit_frame (r : α) (position : PositionStore.Store α) (T : Nat) (p : α) (xs : List α)
    (state : State α) (v : α) (hv : v∉xs) : (row r position T p xs state).value.fields.hit v=state.fields.hit v := by
  induction xs generalizing state with
  | nil => rfl
  | cons w ws ih =>
    have hn : v≠w ∧ v∉ws := by simpa only [List.mem_cons,not_or] using hv
    exact (ih _ hn.2).trans (candidate_hit_frame r position T p w v state hn.1)

def Touched (graph : CircularIndex.State α α) (xs : List α) (v : α) : Prop :=
  ∃ p,p∈xs ∧ v∈neighbors graph p

instance touchedDecidable (graph : CircularIndex.State α α) (xs : List α) (v : α) : Decidable (Touched graph xs v) :=
  decidable_of_iff (v∈xs.flatMap (neighbors graph)) List.mem_flatMap

theorem run_marked_frame (r : α) (position : PositionStore.Store α) (T : Nat) (graph : CircularIndex.State α α)
    (xs : List α) (state : State α) (v : α) (hv : v∉xs) : (run r position T graph xs state).value.marked v=state.marked v := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih =>
    have hn : v≠p ∧ v∉ps := by simpa only [List.mem_cons,not_or] using hv
    rw [run]
    rw [ih _ hn.2]
    have hm := (row_correct r position T p (PaperGraphRead.row graph p).value
      ⟨state.fields,(PaperPrefixView.mark state.marked p).value⟩).2.1
    exact (congrFun hm v).trans (ite_eq_right hn.1)

theorem run_hit_frame (r : α) (position : PositionStore.Store α) (T : Nat) (graph : CircularIndex.State α α)
    (xs : List α) (state : State α) (v : α) (hv : ¬Touched graph xs v) :
    (run r position T graph xs state).value.fields.hit v=state.fields.hit v := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih =>
    have hp : v∉neighbors graph p := fun he => hv ⟨p,List.mem_cons_self,he⟩
    have ht : ¬Touched graph ps v := fun ⟨q,hq,he⟩ => hv ⟨q,List.mem_cons_of_mem _ hq,he⟩
    exact (ih _ ht).trans (row_hit_frame r position T p (neighbors graph p) _ v hp)

end DynamicLexBFS.PaperFirstHitPass
