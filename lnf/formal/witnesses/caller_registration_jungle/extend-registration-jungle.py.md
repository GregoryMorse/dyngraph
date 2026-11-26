import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceRegistrationJungle.lean');s=p.read_text()
s=s.replace('''  refine ⟨{ parent := fun _ => none, pre := pre, post := post,
    interval_valid := valid, pre_injective := ?_, post_injective := ?_,
    interval_laminar := ?_, events_distinct := ?_, parent_strict := ?_,
    spans := ?_, ancestry_intervals := ?_ }, rfl,rfl,rfl⟩''','''  refine ⟨{
    parent := fun _ => none
    pre := pre
    post := post
    interval_valid := valid
    pre_injective := ?_
    post_injective := ?_
    interval_laminar := ?_
    events_distinct := ?_
    parent_strict := ?_
    spans := ?_
    ancestry_intervals := ?_ }, rfl,rfl,rfl⟩''')
extra='''
theorem sourceRedSeqStateRegistration_jungle {V : Type u}
    {origin initialized after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized after)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key) :
    ∃ data vertices, ∃ jungle : Jungle V, ∃ reverse : Nat → Option (Option V),
      DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
      DfsRegistrationSnapshotInvariant data vertices ∧ SourceJointCallerMemory after caller ∧
      (∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key) ∧
      jungle.parent = (fun _ => none) ∧
      (∀ node, data.intervals (label node) = some [.integer (jungle.pre node),.integer (jungle.post node)]) ∧
      (∀ stamp : Nat, data.reverse stamp = encodedClockNode label (reverse stamp)) ∧
      ∃ address order, readAttribute after.heap (.reference caller.dfs.tree) "pred" = some (.reference address) ∧
        after.heap address = some (.dictionary data.parents order) ∧
        (∀ node, readSubscript after.heap (.reference address) (.integer (label node)) =
          some (sourceNodeValue label (jungleSourceParent jungle node))) := by
  have nonzero : ∀ key, key ∈ nodes → key ≠ 0 := by
    intro key member zero
    obtain ⟨node,same⟩ := scope key member
    have bad := injective (same.trans (zero.trans virtualLabel.symm))
    cases bad
  obtain ⟨data,vertices,reads,invariant,memory,coverage,virtual,members,consistent,unique,parentShape,values,clock⟩ :=
    sourceRedSeqStateRegistration_registrationIntervalOrder live (by decide) init nonzero registration
  have exactScope : ∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key := by
    intro key
    rw [members]
    constructor
    · rintro (atRoot | registered)
      · exact ⟨root,rootLabel.trans atRoot.symm⟩
      · exact scope key registered
    · rintro ⟨node,same⟩
      rw [← same]
      exact (covered node).elim Or.inr Or.inl
  obtain ⟨jungle,reverse,parent,intervalRows,reverseRows⟩ :=
    sourceRegistrationIntervals_jungle invariant clock injective virtualLabel exactScope
  obtain ⟨address,order,field,typed,parentRows,rootNil,nilOnlyRoot⟩ :=
    dfsRegistrationSnapshot_semanticParentReads reads invariant parentShape injective virtualLabel
      (fun node => (exactScope _).mpr ⟨node,rfl⟩)
  refine ⟨data,vertices,jungle,reverse,reads,invariant,memory,exactScope,parent,intervalRows,reverseRows,
    address,order,field,typed,?_⟩
  intro node
  cases node with
  | none => simpa [registrationSourceParent,jungleSourceParent] using parentRows none
  | some node => simpa [registrationSourceParent,jungleSourceParent,parent] using parentRows (some node)
'''
s=s.replace('\nend LNF.Reducible.DfsD3',extra+'\nend LNF.Reducible.DfsD3')
p.write_text(s)
