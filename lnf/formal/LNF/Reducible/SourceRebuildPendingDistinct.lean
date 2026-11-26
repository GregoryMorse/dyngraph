module

public import LNF.Reducible.SourceRebuildPendingKeyRows
import LNF.Reducible.SourceWholeRebuildPendingStack

public section

/-! Node uniqueness is about actual pending tuple labels. Freshness comes
    from the executed visited guard; no output uniqueness is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildPendingDistinct (rows : List RebuildPendingRow) : Prop :=
  (rows.map fun row => row.2.1).Nodup

theorem sourceRebuildPendingKeyRows_freshDistinct {rows : List RebuildPendingRow}
    {previous : List Value} {child : Int}
    (initialized : SourceRebuildInitializedKeyRows rows previous)
    (fresh : Value.integer child ∉ previous) :
    child ∉ rows.map (fun row => row.2.1) := by
  intro member
  obtain ⟨row,belongs,equal⟩ := List.mem_map.mp member
  apply fresh
  simpa only [equal] using (initialized row belongs).2

theorem sourceRebuildPendingDistinct_append {rows : List RebuildPendingRow}
    {tuple : Nat} {node : Int} {pre : Value}
    (unique : SourceRebuildPendingDistinct rows)
    (absent : node ∉ rows.map (fun row => row.2.1)) :
    SourceRebuildPendingDistinct (rows ++ [(tuple,node,pre)]) := by
  simp only [SourceRebuildPendingDistinct,List.map_append,List.map_cons,List.map_nil]
  apply List.nodup_append.mpr
  refine ⟨unique,by simp,?_⟩
  intro first member second singleton equal
  have secondEq : second = node := by simpa using singleton
  exact absent ((equal.trans secondEq) ▸ member)

theorem sourceRebuildPendingDistinct_pop {rows prior : List RebuildPendingRow}
    {tuple : Nat} {node : Int} {pre : Value}
    (split : rows = prior ++ [(tuple,node,pre)])
    (unique : SourceRebuildPendingDistinct rows) :
    SourceRebuildPendingDistinct prior ∧ node ∉ prior.map (fun row => row.2.1) := by
  rw [split] at unique
  have parts := List.nodup_append.mp (show
      ((prior.map fun row => row.2.1) ++ [node]).Nodup from by
        simpa only [SourceRebuildPendingDistinct,List.map_append,List.map_cons,List.map_nil] using unique)
  refine ⟨parts.1,?_⟩
  intro member
  exact parts.2.2 node member node (by simp) rfl

theorem sourceRebuildPendingDistinct_descend {rows : List RebuildPendingRow}
    {previous : List Value} {parentTuple childTuple cursor : Nat} {node child : Int}
    (unique : SourceRebuildPendingDistinct rows)
    (activeAbsent : node ∉ rows.map (fun row => row.2.1))
    (initialized : SourceRebuildInitializedKeyRows rows previous)
    (activeVisited : Value.integer node ∈ previous)
    (fresh : Value.integer child ∉ previous) :
    SourceRebuildPendingDistinct
      (rows ++ [(parentTuple,node,.reference cursor),(childTuple,child,.none)]) := by
  have different : child ≠ node := by
    intro equal
    exact fresh (equal ▸ activeVisited)
  have childAbsent := sourceRebuildPendingKeyRows_freshDistinct initialized fresh
  have parentUnique := sourceRebuildPendingDistinct_append (tuple := parentTuple)
    (pre := Value.reference cursor) unique activeAbsent
  have absent : child ∉ (rows ++ [(parentTuple,node,Value.reference cursor)]).map (fun row => row.2.1) := by
    simpa only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,
      not_or] using And.intro childAbsent different
  simpa only [List.append_assoc,List.singleton_append] using
    sourceRebuildPendingDistinct_append (tuple := childTuple) (pre := Value.none) parentUnique absent

theorem sourceRebuildSetupSeed_pendingDistinct {before controls constructed : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before)
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed) :
    ∃ rows, SourceRebuildPendingStack constructed stack rows ∧ SourceRebuildPendingDistinct rows := by
  obtain ⟨tuple,pending⟩ := sourceRebuildSetupSeed_pendingStack live setup seed
  exact ⟨[(tuple,0,.none)],pending,by simp [SourceRebuildPendingDistinct]⟩

end LNF.Reducible.DfsD3
