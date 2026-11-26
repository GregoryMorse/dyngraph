module
public import OrdinaryBFSInsertionBounds
public import OrdinaryBFSInsertionLabels
public import LevelEnds

@[expose] public section

set_option autoImplicit false

/-! BFS:25 and BFS:revised:level_access. A nonempty written layer
retains its new slot and all earlier slots across the real outer
test. A terminal array has no later slots. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionLevelArray
open OrdinaryBFSInsertionBounds OrdinaryBFSInsertionLabels
open OrdinaryBFSFirstLayerMetric OrdinaryBFSSecondWindow

def WrittenEnds (ends : Array Nat) (depth : Nat) (levels : List Nat) : Prop :=
  ∀ k ≤ depth, ends[k]? = LevelEnds.endpoint levels k

structure EndsAtExit (out : LevelExit) (levels : List Nat) : Prop where
  written : WrittenEnds out.ends out.depth levels
  last : out.ends[out.depth]? = some out.last
  terminal : out.action ≠ .keepGoing → ∀ k, out.ends[k]? = LevelEnds.endpoint levels k
  terminalSize : out.action ≠ .keepGoing → out.ends.size = out.depth+1

theorem finish_array_nonempty (ends : Array Nat) (newNode pending : Bool)
    (ownerDepth previousEnd last indexSize readSize : Nat)
    (previous : ownerDepth < ends.size) (nonempty : previousEnd < last)
    (current : (writeEnd ends newNode (ownerDepth+1) last)[ownerDepth+1]? = some last) :
    let action := decideExit newNode pending last indexSize readSize previousEnd
    let result := trim (writeEnd ends newNode (ownerDepth+1) last) (ownerDepth+1) action
    (∀ k ≤ ownerDepth, result[k]? = ends[k]?) ∧ result[ownerDepth+1]? = some last ∧
      (action ≠ .keepGoing → ∀ k > ownerDepth+1, result[k]? = none) := by
  let action := decideExit newNode pending last indexSize readSize previousEnd
  let updated := writeEnd ends newNode (ownerDepth+1) last
  let result := trim updated (ownerDepth+1) action
  have shape : action = .keepGoing ∨ action = .full := by
    dsimp [action,decideExit]
    by_cases need : pending = true ∨ (newNode = true ∧ last ≠ indexSize)
    · rw [ite_eq_left need]
      exact Or.inl rfl
    · rw [ite_eq_right need]
      by_cases full : last = readSize
      · rw [ite_eq_left full]
        exact Or.inr rfl
      · rw [ite_eq_right full,ite_eq_right (Nat.ne_of_gt nonempty)]
        exact Or.inl rfl
  have newCapacity : ownerDepth+1 < updated.size := (Array.getElem?_eq_some_iff.mp current).1
  have retained (k : Nat) (bounded : k ≤ ownerDepth+1) : result[k]? = updated[k]? := by
    change (trim updated (ownerDepth+1) action)[k]? = updated[k]?
    rcases shape with go | done
    · rw [go]
      rfl
    · have below : k < min (ownerDepth+1+1) updated.size := Nat.lt_min.mpr ⟨by omega,by omega⟩
      rw [done,(trim_reads updated (ownerDepth+1) k).1,ite_eq_left below]
  refine ⟨?_,(retained _ (Nat.le_refl _)).trans current,?_⟩
  · intro k prior
    exact (retained k (by omega)).trans (write_keeps_earlier ends newNode _ _ k (by omega) (by omega))
  · intro stops k later
    have done := shape.resolve_left stops
    have beyond : ¬ k < min (ownerDepth+1+1) updated.size := by
      intro within
      have bound := (Nat.lt_min.mp within).1
      omega
    change (trim updated (ownerDepth+1) action)[k]? = none
    rw [done,(trim_reads updated (ownerDepth+1) k).1,ite_eq_right beyond]

theorem earlier_endpoints_append (before later : List Nat) (depth : Nat)
    (laterDepth : ∀ d ∈ later, depth < d) (k : Nat) (small : k ≤ depth) :
    LevelEnds.endpoint (before ++ later) k = LevelEnds.endpoint before k := by
  have absent : k ∉ later := fun mem => Nat.not_lt_of_ge small (laterDepth k mem)
  have empty : later.filter (fun d => decide (d ≤ k)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j found
    have tooLate := laterDepth j found
    have above : ¬ j ≤ k := by omega
    simp [above]
  simp only [LevelEnds.endpoint,List.mem_append,absent,or_false,List.filter_append,empty,List.append_nil]

theorem append_layer_endpoints {α : Type} (before written : List α) (prior now : α → Nat) (depth : Nat)
    (preserve : ∀ v ∈ before, now v = prior v)
    (earlier : ∀ v ∈ before, prior v ≤ depth)
    (lastLayer : ∀ v ∈ written, now v = depth+1)
    (nonempty : written ≠ []) :
    (∀ k ≤ depth, LevelEnds.endpoint ((before ++ written).map now) k =
      LevelEnds.endpoint (before.map prior) k) ∧
    LevelEnds.endpoint ((before ++ written).map now) (depth+1) = some (before ++ written).length := by
  have mapSame : before.map now = before.map prior := by
    apply List.map_congr_left
    exact preserve
  constructor
  · intro k small
    rw [List.map_append,mapSame]
    refine earlier_endpoints_append _ _ depth ?_ k small
    intro d found
    obtain ⟨v,member,rfl⟩ := List.mem_map.mp found
    rw [lastLayer v member]
    exact Nat.lt_succ_self _
  · let labels := (before ++ written).map now
    obtain ⟨v,member⟩ := List.exists_mem_of_ne_nil written nonempty
    have present : depth+1 ∈ labels :=
      List.mem_map.mpr ⟨v,List.mem_append_right _ member,lastLayer v member⟩
    have all : labels.filter (fun d => decide (d ≤ depth+1)) = labels := by
      apply List.filter_eq_self.mpr
      intro j found
      obtain ⟨w,wMem,rfl⟩ := List.mem_map.mp found
      apply decide_eq_true
      rcases List.mem_append.mp wMem with old | born
      · rw [preserve w old]
        exact Nat.le_trans (earlier w old) (Nat.le_succ _)
      · rw [lastLayer w born]
        exact Nat.le_refl _
    change LevelEnds.endpoint labels (depth+1) = some (before ++ written).length
    rw [LevelEnds.endpoint,ite_eq_left present,all]
    simp only [labels,List.length_map]

theorem finish_written_layer {α : Type} (ends : Array Nat) (newNode pending : Bool)
    (depth indexSize readSize : Nat) (before layer : List α) (prior now : α → Nat)
    (stored : WrittenEnds ends depth (before.map prior)) (previous : depth < ends.size)
    (preserve : ∀ v ∈ before, now v = prior v) (earlier : ∀ v ∈ before, prior v ≤ depth)
    (emitted : ∀ v ∈ layer, now v = depth+1) (nonempty : layer ≠ [])
    (current : (writeEnd ends newNode (depth+1) (before ++ layer).length)[depth+1]? =
      some (before ++ layer).length) :
    let last := (before ++ layer).length
    let action := decideExit newNode pending last indexSize readSize before.length
    EndsAtExit ⟨before.length+1,last,depth+1,action,
      trim (writeEnd ends newNode (depth+1) last) (depth+1) action⟩ ((before ++ layer).map now) := by
  let last := (before ++ layer).length
  let action := decideExit newNode pending last indexSize readSize before.length
  let result := trim (writeEnd ends newNode (depth+1) last) (depth+1) action
  have grew : before.length < last := by
    have positive := List.length_pos_iff.mpr nonempty
    simp only [last,List.length_append]
    omega
  obtain ⟨kept,here,beyond⟩ := finish_array_nonempty ends newNode pending depth before.length
    last indexSize readSize previous grew current
  obtain ⟨low,highest⟩ := append_layer_endpoints before layer prior now depth preserve earlier emitted nonempty
  have bounded (v : α) (mem : v ∈ before ++ layer) : now v ≤ depth+1 := by
    rcases List.mem_append.mp mem with old | added
    · rw [preserve v old]
      exact Nat.le_trans (earlier v old) (Nat.le_succ _)
    · rw [emitted v added]
      exact Nat.le_refl _
  have exactWritten : WrittenEnds result (depth+1) ((before ++ layer).map now) := by
    intro k within
    by_cases old : k ≤ depth
    · exact (kept k old).trans ((stored k old).trans (low k old).symm)
    · have eq : k = depth+1 := by omega
      subst k
      exact here.trans highest.symm
  refine ⟨exactWritten,here,?_,?_⟩
  · intro stopped k
    by_cases within : k ≤ depth+1
    · exact exactWritten k within
    · have noLevel : k ∉ (before ++ layer).map now := by
        intro mem
        obtain ⟨v,found,eq⟩ := List.mem_map.mp mem
        exact within (eq ▸ bounded v found)
      simpa only [LevelEnds.endpoint,ite_eq_right noLevel] using beyond stopped k (Nat.lt_of_not_ge within)
  · intro stopped
    have present := (Array.getElem?_eq_some_iff.mp here).1
    have missing := Array.getElem?_eq_none_iff.mp (beyond stopped (depth+2) (by omega))
    change result.size = depth+1+1
    change depth+1 < result.size at present
    change result.size ≤ depth+2 at missing
    omega

theorem stored_levels_bounded {α : Type} [DecidableEq α] (G : α → α → Bool) (r : α)
    (order : List α) (tree : VirtualTree.State α) (labels : Labels G r order tree) (depth : Nat)
    (through : ∀ v ∈ order, ∃ d ≤ depth, AtDistance G r v d) :
    ∀ v ∈ order, storedLevel tree v ≤ depth := by
  intro v mem
  obtain ⟨n,has,metric⟩ := labels.shortest v mem
  obtain ⟨d,bounded,other⟩ := through v mem
  simpa only [storedLevel,has,Option.getD_some,distance_determined G r v n d metric other] using bounded

end DynamicLexBFS.OrdinaryBFSInsertionLevelArray
