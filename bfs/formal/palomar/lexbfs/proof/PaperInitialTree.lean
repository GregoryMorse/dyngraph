module
public import PaperTreeEdits

@[expose] public section

/-! Actual automatic discovery: create root metadata, scan computed pivots
and their outgoing rows, and execute the checked closed reparenting client. -/
namespace DynamicLexBFS.PaperInitialTree
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def initial (r : α) : Result (CircularTree.State α) :=
  let main := PaperChildIndex.initOwner CircularIndex.empty r
  let roots := PaperChildIndex.initOwner CircularIndex.empty r
  ⟨⟨fun _ => none,fun v => if v=r then some 0 else none,
    fun v => decide (v=r),main.value,roots.value⟩,main.words+roots.words+128,main.requests+roots.requests+2⟩

theorem initial_refines (r : α) :
    (initial r).value=(CircularTree.initial r).1 ∧ units (initial r) ≤ 1024 := by
  have hm := PaperChildIndex.init_refines (CircularIndex.empty : CircularIndex.State α α) r
  refine ⟨by simp only [initial,hm.1,CircularTree.initial],?_⟩
  simp only [initial,units]; simp only [units] at hm; omega

def hit (r p w : α) (state : CircularTree.State α) : Result (CircularTree.State α) :=
  if state.present w then ⟨state,64,1⟩ else
    let out := PaperTreeEdits.reparent r state p w
    ⟨out.value,out.words+64,out.requests+1⟩

theorem hit_refines (r p w : α) (state : CircularTree.State α) :
    (hit r p w state).value=(CircularDiscovery.hit r p w state).1 ∧
    units (hit r p w state) ≤ 65536*((CircularDiscovery.hit r p w state).2+1) := by
  by_cases hw : state.present w=true
  · exact ⟨by simp only [hit,CircularDiscovery.hit,ite_eq_left hw],
      by simp only [hit,CircularDiscovery.hit,ite_eq_left hw,units]; omega⟩
  · have h := PaperTreeEdits.reparent_refines r state p w
    refine ⟨by simp only [hit,CircularDiscovery.hit,ite_eq_right hw,h.1],?_⟩
    simp only [hit,CircularDiscovery.hit,ite_eq_right hw,units]; simp only [units] at h; omega

def row (r p : α) : List α → CircularTree.State α → Result (CircularTree.State α)
  | [],state => ⟨state,64,0⟩
  | w::ws,state =>
    let next := hit r p w state
    let tail := row r p ws next.value
    ⟨tail.value,next.words+tail.words+64,next.requests+tail.requests⟩

theorem row_refines (r p : α) (ws : List α) (state : CircularTree.State α) :
    (row r p ws state).value=(CircularDiscoveryRow.run r p ws state).1 ∧
    units (row r p ws state) ≤ 131072*(CircularDiscoveryRow.run r p ws state).2+64 := by
  induction ws generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons w ws ih =>
    have hh := hit_refines r p w state
    have ht := ih (CircularDiscovery.hit r p w state).1
    refine ⟨by simp only [row,hh.1,ht.1,CircularDiscoveryRow.run],?_⟩
    simp only [row,hh.1,CircularDiscoveryRow.run,units]; simp only [units] at hh ht; omega

def run (r : α) (succ : α → List α) : List α → CircularTree.State α → Result (CircularTree.State α)
  | [],state => ⟨state,64,0⟩
  | p::ps,state =>
    let scanned := row r p (succ p) state
    let tail := run r succ ps scanned.value
    ⟨tail.value,scanned.words+tail.words+64,scanned.requests+tail.requests+1⟩

theorem run_refines (r : α) (succ : α → List α) (order : List α) (state : CircularTree.State α) :
    (run r succ order state).value=(CircularDiscoveryRun.run r succ order state).1 ∧
    units (run r succ order state) ≤ 262144*(CircularDiscoveryRun.run r succ order state).2+64 := by
  induction order generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons p ps ih =>
    have hr := row_refines r p (succ p) state
    have ht := ih (CircularDiscoveryRow.run r p (succ p) state).1
    refine ⟨by simp only [run,hr.1,ht.1,CircularDiscoveryRun.run],?_⟩
    simp only [run,hr.1,CircularDiscoveryRun.run,units]; simp only [units] at hr ht; omega

def create (r : α) (succ : α → List α) (order : List α) : Result (CircularTree.State α) :=
  let root := initial r
  let out := run r succ order root.value
  ⟨out.value,root.words+out.words+64,root.requests+out.requests⟩

theorem create_refines (r : α) (succ : α → List α) (order : List α) :
    (create r succ order).value=(CircularTreeInit.create r succ order).1 ∧
    units (create r succ order) ≤ 1048576*((CircularTreeInit.create r succ order).2+1) := by
  have hi := initial_refines r
  have hr := run_refines r succ order (CircularTree.initial r).1
  refine ⟨by simp only [create,hi.1,hr.1,CircularTreeInit.create],?_⟩
  simp only [create,hi.1,CircularTreeInit.create,units]; simp only [units] at hi hr; omega

end DynamicLexBFS.PaperInitialTree
