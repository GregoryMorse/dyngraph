module
public import OrdinaryBFSInsertionSecondExit

@[expose] public section

set_option autoImplicit false

/-! BFS:21–25. Compose the unchanged guard, the first two specialized
sweeps with their own stop tests, and the checked repeated phase. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionEntry
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionWindow
open OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerExit OrdinaryBFSCountedSecond OrdinaryBFSCountedParent
open OrdinaryBFSPostTailRows OrdinaryBFSRowCounts OrdinaryBFSInsertionBounds OrdinaryBFSInsertionSuffix
open OrdinaryBFSInsertionFirstExit OrdinaryBFSInsertionSecondExit Completion
open OrdinaryBFSInsertionLabels OrdinaryBFSInsertionLevelArray
open OrdinaryBFSInsertionOwnerRows
variable {α : Type} [DecidableEq α]

structure ActiveReturn (α : Type) where
  body : OrdinaryBFSParentBody.State α
  sizes : α → Nat
  exit : LevelExit

def fromLayer (out : LayerReturn α) : ActiveReturn α :=
  ⟨out.raw.cursor.body.state,out.raw.sizes,out.exit⟩

def runActive (succ : α → List α) (r : α) (old : State α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (ends : Array Nat) (x y : α) (target fuel : Nat) : Option (ActiveReturn α) := do
  let w ← window old r x target
  let first ← runFirstLayer succ r old tree sizes x y target
  let newNode := (tree.level y).isNone
  let f := first.run.body.state
  let a ← finishLevel ends newNode f.queues.laterPending (target-1) (fromState old w.write) f.numbering
  let firstSizes := afterSizes sizes x (old.parent y)
  if a.action = .keepGoing then
    let second ← runCountedSecond succ r y target (a.first-1) first firstSizes
    let s := second.cursor.body.state
    let b ← finishLevel a.ends newNode s.queues.laterPending target f.numbering s.numbering
    let ret : LayerReturn α := ⟨second,b⟩
    if b.action = .keepGoing then
      (runSuffix succ r newNode fuel (nextFrame ret)).map fromLayer
    else some (fromLayer ret)
  else some ⟨f,firstSizes,a⟩

structure Returned (G : α → α → Bool) (r : α) (old : State α) (write : Nat)
    (out : ActiveReturn α) (done : List α) : Prop where
  stops : out.exit.action ≠ .keepGoing
  last : out.exit.last = done.length
  nonemptyLast : out.exit.first ≤ out.exit.last
  endpoints : EndsAtExit out.exit (done.map (storedLevel out.body.tree))
  coverage : ∀ v, Reachable G r v ↔ v ∈ done
  ready : OrdinaryBFSParentBody.Ready r (fromState old write) done out.body
  labels : Labels G r done out.body.tree
  parentOrder : done.Pairwise (ParentOrder r out.body.tree done)
  sizes : Correct r out.body.tree out.sizes
  rows : ∀ p ∈ done, storedLevel out.body.tree p < out.exit.depth → PrefixRow r out.body.tree done p

theorem run_active_complete (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (stored : ∀ k, ends[k]? = old.ends k) (x y : α) (target fuel : Nat) (V : List α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (inUniverse : ∀ v, Reachable (Dynamic.update true E x y) r v → v ∈ V) (room : V.length+1 ≤ fuel) :
    ∃ out w done, runActive succ r old tree sizes ends x y target fuel = some out ∧
      window old r x target = some w ∧ Returned (Dynamic.update true E x y) r old w.write out done := by
  let newNode := (tree.level y).isNone
  have newFlag := new_flag r old tree linked y
  obtain ⟨w,first,a,firstDone,read,ranFirst,firstFinish,firstSizes,stage⟩ :=
    first_exit_exact E succ r old valid tree linked sizes counts x y target begins (successors y) ends stored newNode newFlag
  by_cases goFirst : a.action = .keepGoing
  · obtain ⟨second,b,done,layer,ranSecond,secondFinish,secondReady,secondLabels,secondOrder,secondSizes,depth,last,
      secondNonempty,secondEndpoints,secondRows,stops,starts⟩ :=
      second_exit_exact E succ r old valid tree linked sizes counts x y target begins successors
        newNode newFlag w first a firstDone read ranFirst stage goFirst
    let ret : LayerReturn α := ⟨second,b⟩
    by_cases goSecond : b.action = .keepGoing
    · have inv := starts goSecond
      have nextDepth : (nextFrame ret).ownerDepth = target+1 := depth
      have bound := Nat.sub_le V.length (done ++ layer).length
      obtain ⟨out,all,running,terminal,finalEnd,nonempty,finalEndpoints,coverage,ready,labels,order,correct,rows⟩ :=
        suffix_stops E r old valid succ x y target
        w.write newNode V begins newFlag successors inUniverse fuel done layer _ (nextFrame ret) inv
        (by omega) (by omega) (by omega)
      refine ⟨fromLayer out,w,all,?_,read,terminal,finalEnd,nonempty,finalEndpoints,coverage,ready,labels,order,correct,
        rows (fun p mem => secondRows p (Or.inl mem))⟩
      simp [runActive,read,ranFirst,←show newNode = (tree.level y).isNone from rfl,
        firstFinish,goFirst,ranSecond,secondFinish,goSecond,ret,running]
    · refine ⟨fromLayer ret,w,done ++ layer,?_,read,goSecond,last,secondNonempty,secondEndpoints,stops goSecond,
        secondReady,secondLabels,secondOrder,secondSizes,fun p mem before => secondRows p (Or.inr ⟨mem,before⟩)⟩
      simp [runActive,read,ranFirst,←show newNode = (tree.level y).isNone from rfl,
        firstFinish,goFirst,ranSecond,secondFinish,goSecond,ret]
  · refine ⟨⟨first.run.body.state,afterSizes sizes x (old.parent y),a⟩,w,firstDone,?_,read,
      goFirst,stage.last,stage.nonemptyLast,stage.endpoints,stage.stops goFirst,stage.ready,stage.labels,
      stage.parentOrder,firstSizes,fun p mem before => stage.rows p mem (by simpa only [stage.depth] using before)⟩
    simp [runActive,read,ranFirst,←show newNode = (tree.level y).isNone from rfl,firstFinish,goFirst]

inductive Result (α : Type) where
  | unchanged
  | repaired (out : ActiveReturn α)

def insert (succ : α → List α) (r : α) (old : State α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (ends : Array Nat) (x y : α) (fuel : Nat) : Option (Result α) :=
  match ArxivBFSInsertionGuard.start (guardState old) x y with
  | .unchanged => some .unchanged
  | .missing => none
  | .sweep target => (runActive succ r old tree sizes ends x y target fuel).map .repaired

theorem insert_terminates (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (stored : ∀ k, ends[k]? = old.ends k) (x y : α) (fuel : Nat) (V : List α)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (inUniverse : ∀ v, Reachable (Dynamic.update true E x y) r v → v ∈ V) (room : V.length+1 ≤ fuel) :
    (insert succ r old tree sizes ends x y fuel = some .unchanged ∧ Valid (Dynamic.update true E x y) r old) ∨
    (∃ out target w done, insert succ r old tree sizes ends x y fuel = some (.repaired out) ∧
      window old r x target = some w ∧ Returned (Dynamic.update true E x y) r old w.write out done) := by
  cases h : ArxivBFSInsertionGuard.start (guardState old) x y with
  | unchanged =>
    exact Or.inl ⟨by simp [insert,h],insert_unchanged E r x y old valid h⟩
  | missing =>
    exact False.elim (guard_defined E r old valid x y h)
  | sweep target =>
    obtain ⟨out,w,done,ran,read,complete⟩ := run_active_complete E succ r old valid tree linked sizes counts ends
      stored x y target fuel V h successors inUniverse room
    exact Or.inr ⟨out,target,w,done,by simp [insert,h,ran],read,complete⟩

end DynamicLexBFS.OrdinaryBFSInsertionEntry
