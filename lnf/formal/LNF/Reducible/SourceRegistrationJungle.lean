module

public import LNF.Reducible.SourceCallerRegistrationIntervalOrder
import LNF.Reducible.SourceCallerSeedClockReads
import LNF.Jungle

public section

/-! Structural Jungle from actual registration interval data. This does not
assert Configuration DFS-validity for arbitrary seed edges. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u

theorem registrationStar_reach {V : Type u} (a b : Option V) :
    Reach (parentEdge (fun _ : V => none)) a b ↔ a = none ∨ a = b := by
  constructor
  · intro walk
    induction walk with
    | refl => exact Or.inr rfl
    | @tail middle last history edge ih =>
      obtain ⟨node,lastEq,parentEq⟩ := edge
      exact ih.elim Or.inl (fun same => Or.inl (same.trans parentEq.symm))
  · intro cases
    rcases cases with rfl | rfl
    · cases b with
      | none => exact Reach.refl
      | some node => exact reach_edge ⟨node,rfl,rfl⟩
    · exact Reach.refl

theorem registrationStar_jungle {V : Type u} {pre post : Option V → Nat}
    (valid : ∀ node, pre node < post node)
    (bounds : ∀ node : V, pre none < pre (some node) ∧ post (some node) < post none)
    (disjoint : ∀ a b : V, a ≠ b → post (some a) < pre (some b) ∨ post (some b) < pre (some a)) :
    ∃ jungle : Jungle V, jungle.parent = (fun _ => none) ∧ jungle.pre = pre ∧ jungle.post = post := by
  have containment : ∀ a b, (pre a ≤ pre b ∧ post b ≤ post a) ↔ a = none ∨ a = b := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => simp
      | some b => have h := bounds b; simp; omega
    | some a =>
      cases b with
      | none => have h := bounds a; simp; omega
      | some b =>
        by_cases same : a = b
        · subst b; simp
        · have h := disjoint a b same
          have av := valid (some a)
          have bv := valid (some b)
          simp only [Option.some.injEq, Option.some_ne_none, false_or]
          constructor
          · intro h'; exfalso; omega
          · intro eq; exact False.elim (same eq)
  refine ⟨{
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
    ancestry_intervals := ?_ }, rfl,rfl,rfl⟩
  · intro a b same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => have h := bounds b; exfalso; omega
    | some a =>
      cases b with
      | none => have h := bounds a; exfalso; omega
      | some b =>
        by_cases eq : a = b
        · exact congrArg some eq
        · have h := disjoint a b eq
          have av := valid (some a)
          have bv := valid (some b)
          exfalso; omega
  · intro a b same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => have h := bounds b; exfalso; omega
    | some a =>
      cases b with
      | none => have h := bounds a; exfalso; omega
      | some b =>
        by_cases eq : a = b
        · exact congrArg some eq
        · have h := disjoint a b eq
          have av := valid (some a)
          have bv := valid (some b)
          exfalso; omega
  · intro a b
    by_cases first : a = none ∨ a = b
    · exact Or.inl ((containment a b).mpr first)
    · by_cases second : b = none ∨ b = a
      · exact Or.inr (Or.inl ((containment b a).mpr second))
      · cases a with
        | none => exact False.elim (first (Or.inl rfl))
        | some a =>
          cases b with
          | none => exact False.elim (second (Or.inl rfl))
          | some b =>
            have different : a ≠ b := fun eq => first (Or.inr (congrArg some eq))
            exact Or.inr (Or.inr (disjoint a b different))
  · intro a b same
    cases a with
    | none =>
      cases b with
      | none => have h := valid none; omega
      | some b => have h := bounds b; have v := valid (some b); omega
    | some a =>
      cases b with
      | none => have h := bounds a; have v := valid (some a); omega
      | some b =>
        by_cases eq : a = b
        · subst b; have h := valid (some a); omega
        · have h := disjoint a b eq
          have av := valid (some a)
          have bv := valid (some b)
          omega
  · intro node; exact (bounds node).1
  · intro node; exact (registrationStar_reach none (some node)).mpr (Or.inl rfl)
  · intro a b; exact (registrationStar_reach a b).trans (containment a b).symm

theorem sourceRegistrationIntervals_jungle {V : Type u}
    {data : DfsSnapshotPayload} {vertices : List Int} {label : Option V → Int}
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (shape : SnapshotOrderedClockShape data vertices)
    (injective : Function.Injective label) (virtualLabel : label none = 0)
    (scope : ∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key) :
    ∃ jungle : Jungle V, ∃ reverse : Nat → Option (Option V),
      jungle.parent = (fun _ => none) ∧
      (∀ node, data.intervals (label node) = some [.integer (jungle.pre node),.integer (jungle.post node)]) ∧
      (∀ stamp : Nat, data.reverse stamp = encodedClockNode label (reverse stamp)) := by
  obtain ⟨pre,post,reverse,rows,events⟩ := dfsRegistrationSnapshot_semanticClock invariant shape.1 virtualLabel scope
  obtain ⟨ending,root,endingGt,bounds,disjoint⟩ := shape.2
  have rootRow := rows none
  rw [virtualLabel,root] at rootRow
  have rootEq := Option.some.inj rootRow
  have preRoot := Value.integer.inj (List.cons.inj rootEq).1
  have postRoot := Value.integer.inj (List.cons.inj (List.cons.inj rootEq).2).1
  have nonzero : ∀ node : V, label (some node) ≠ 0 := by
    intro node same
    have bad := injective (same.trans virtualLabel.symm)
    cases bad
  have realBounds : ∀ node : V,
      1 < (pre (some node) : Int) ∧ (pre (some node) : Int) < post (some node) ∧
      (post (some node) : Int) < ending := by
    intro node
    exact bounds _ _ _ (nonzero node) (rows (some node))
  have valid : ∀ node, pre node < post node := by
    intro node
    cases node with
    | none => omega
    | some node => have h := realBounds node; omega
  have enclosed : ∀ node : V, pre none < pre (some node) ∧ post (some node) < post none := by
    intro node
    have h := realBounds node
    omega
  have separate : ∀ a b : V, a ≠ b → post (some a) < pre (some b) ∨ post (some b) < pre (some a) := by
    intro a b different
    have labels : label (some a) ≠ label (some b) := by
      intro same; exact different (Option.some.inj (injective same))
    have h := disjoint _ _ _ _ _ _ (nonzero a) (nonzero b) labels (rows (some a)) (rows (some b))
    omega
  obtain ⟨jungle,parent,preEq,postEq⟩ := registrationStar_jungle valid enclosed separate
  exact ⟨jungle,reverse,parent,by simpa only [preEq,postEq] using rows,events⟩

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

end LNF.Reducible.DfsD3
