module
public import OrdinaryBFSFirstLayerTree

@[expose] public section

set_option autoImplicit false

/-! BFS:34. Query the stored level and follow the actual parent keys.
Writing each vertex at the front of the accumulator emits the route in
root-to-destination order in one pass along the chain. -/
namespace DynamicLexBFS.OrdinaryBFSPathQuery
open OrdinaryBFSState OrdinaryBFSFirstLayerTree ArxivBFSBridge
open Completion (Reachable)
variable {α : Type} [DecidableEq α]

inductive Route (E : α → α → Bool) (r : α) : α → Nat → List α → Prop where
  | root : Route E r r 0 [r]
  | step {p v : α} {n : Nat} {xs : List α} :
      Route E r p n xs → E p v = true → Route E r v (n+1) (xs ++ [v])

omit [DecidableEq α] in
theorem vertices_count (E : α → α → Bool) (r v : α) (d : Nat) (xs : List α)
    (h : Route E r v d xs) : xs.length = d+1 := by
  induction h with
  | root => rfl
  | step _ _ ih => simp [ih]

structure PathWork (α : Type) where
  vertices : Option (List α)
  units : Nat

def follow (parent : α → Option α) (r : α) : Nat → α → List α → Option (PathWork α)
  | 0, v, rest => if v = r then some ⟨some (v::rest),6⟩ else none
  | d+1, v, rest => do
    let p ← parent v
    let path ← follow parent r d p (v::rest)
    return {path with units := path.units+6}

def query (r : α) (tree : VirtualTree.State α) (v : α) : Option (PathWork α) :=
  match tree.level v with
  | none => some ⟨none,4⟩
  | some d => (follow (VirtualTree.parent r tree) r d v []).map fun path =>
      {path with units := path.units+4}

theorem follow_exact (E : α → α → Bool) (r : α) (s : State α) (valid : Valid E r s)
    (d : Nat) (v : α) (member : v ∈ s.order) (label : s.level v = d) (rest : List α) :
    ∃ xs, Route E r v d xs ∧ xs.Nodup ∧ (∀ w ∈ xs, s.level w ≤ d) ∧
      follow s.parent r d v rest = some ⟨some (xs ++ rest),6*(d+1)⟩ := by
  induction d generalizing v rest with
  | zero =>
    have root := zero_only_root E r s.order s.parent s.level valid.view v member label
    subst v
    refine ⟨[r],.root,by simp,?_,by simp [follow]⟩
    intro w here
    have eq : w = r := by simpa using here
    simp [eq,valid.view.root_level]
  | succ d ih =>
    have away : v ≠ r := by
      intro eq
      rw [eq,valid.view.root_level] at label
      omega
    obtain ⟨p,present,edge,parent,level⟩ := valid.view.parents v member away
    have previous : s.level p = d := by omega
    obtain ⟨xs,route,distinct,prefixLevels,ran⟩ := ih p present previous (v::rest)
    have new : v ∉ xs := by
      intro here
      have earlier := prefixLevels v here
      omega
    refine ⟨xs ++ [v],.step route edge,List.nodup_append.mpr ⟨distinct,by simp,?_⟩,?_,?_⟩
    · intro w inPrefix q atEnd same
      have qv : q = v := by simpa using atEnd
      exact new ((same.trans qv) ▸ inPrefix)
    · intro w here
      rcases List.mem_append.mp here with inPrefix | last
      · exact Nat.le_trans (prefixLevels w inPrefix) (Nat.le_succ _)
      · have eq : w = v := by simpa using last
        simp [eq,label]
    · simp [follow,parent,ran,List.append_assoc,Nat.mul_succ]

theorem query_found (E : α → α → Bool) (r v : α) (s : State α) (valid : Valid E r s)
    (tree : VirtualTree.State α) (linked : Linked r s tree) (reached : Reachable E r v) :
    ∃ xs, query r tree v = some ⟨some xs,6*xs.length+4⟩ ∧ xs.Nodup ∧ Route E r v (s.level v) xs ∧
      (∀ k, Metric.Walk E r v k → s.level v ≤ k) := by
  have member := (valid.view.bfs.2.2.1 v).mp reached
  have seen := congrFun linked.levels v
  have label : tree.level v = some (s.level v) := by simpa [guardState,member] using seen
  have parent : VirtualTree.parent r tree = s.parent :=
    congrArg AuxFields.State.parent (linked_fields E r s tree valid linked)
  obtain ⟨xs,route,distinct,_,ran⟩ := follow_exact E r s valid (s.level v) v member rfl []
  refine ⟨xs,?_,distinct,route,(valid.view.shortest v member).2⟩
  have length := vertices_count E r v _ xs route
  simp [query,label,parent,ran,length]

theorem query_missing (E : α → α → Bool) (r v : α) (s : State α) (valid : Valid E r s)
    (tree : VirtualTree.State α) (linked : Linked r s tree) (unreachable : ¬ Reachable E r v) :
    query r tree v = some ⟨none,4⟩ := by
  have missing : v ∉ s.order := fun seen => unreachable ((valid.view.bfs.2.2.1 v).mpr seen)
  have found := congrFun linked.levels v
  have absent : tree.level v = none := by simpa [guardState,missing] using found
  simp [query,absent]

end DynamicLexBFS.OrdinaryBFSPathQuery
