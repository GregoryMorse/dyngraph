module
public import SeseCanonicalBlockInterfaces

@[expose] public section

/-! Canonical extraction recovers the supplied entries, exits and internal
graphs. Together with edge reconstruction this gives both structural
directions of the original outer SESE substitution. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

theorem sese_substitution_internal_recovery {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} :
    (fun a b => label a = label b ∧ seseSubstitutionRelation internal label entry exit outer a b) =
      (fun a b => label a = label b ∧ internal a b) := by
  funext a b
  apply propext
  constructor
  · exact fun edge => ⟨edge.1, (sese_substitution_internal edge.1).mp edge.2⟩
  · exact fun edge => ⟨edge.1, (sese_substitution_internal edge.1).mpr edge.2⟩

theorem sese_substitution_canonical_entry {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h : V}
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (rootFiber : ∀ x, label x = label h → x = h)
    (fibers : StrongFibers internal label) (strong : Strong outer) (loopless : ∀ q, ¬ outer q q)
    (flat : Acyclic (deleteVertex outer (label h))) (outerValid : ∀ root, T1T2Collapse outer root)
    (blocks : ∀ q, q ≠ label h → ∀ root,
      T1T2Collapse (attachReturn (inducedRelation internal (fun x => label x = q))
        ⟨exit q, exitIn q⟩ ⟨entry q, entryIn q⟩) root) :
    (everywhereRootSesePartition h vertices complete
      (sese_substitution_strong entryIn exitIn fibers strong loopless)
      (sese_substitution_everywhere vertices complete entryIn exitIn rootFiber fibers strong loopless flat outerValid blocks)).owner =
        (fun x => entry (label x)) := by
  let E := seseSubstitutionRelation internal label entry exit outer
  let globalStrong := sese_substitution_strong entryIn exitIn fibers strong loopless
  let all := sese_substitution_everywhere vertices complete entryIn exitIn rootFiber fibers strong loopless flat outerValid blocks
  let ports := rootSeseInterface h vertices complete globalStrong all
  funext x
  by_cases sameRoot : x = h
  · subst x
    exact (everywhereRootSesePartition h vertices complete globalStrong all).root.trans
      (rootFiber _ (entryIn (label h))).symm
  · have outside : label h ≠ label x := fun equal => sameRoot (rootFiber x equal.symm)
    obtain ⟨a, b, ha, hb, edge, _⟩ := first_entry (S := fun w => label w = label x)
      (globalStrong h (entry (label x))) outside (entryIn (label x))
    have crossing : componentOf (deleteVertex E h) a ≠ componentOf (deleteVertex E h) b := by
      intro equal
      exact ha (((sese_substitution_deleted_scc_iff rootFiber fibers flat).mp (component_eq_iff.mp equal)).trans hb)
    have componentSame : componentOf (deleteVertex E h) b = componentOf (deleteVertex E h) x :=
      component_eq_iff.mpr ((sese_substitution_deleted_scc_iff rootFiber fibers flat).mpr hb)
    have canonical := (ports.enters a b crossing edge).trans (congrArg ports.entry componentSame)
    exact canonical.symm.trans (sese_substitution_entry (label x) a b ha hb edge)

theorem sese_substitution_canonical_exit {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h : V}
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (rootFiber : ∀ x, label x = label h → x = h)
    (fibers : StrongFibers internal label) (strong : Strong outer) (loopless : ∀ q, ¬ outer q q)
    (flat : Acyclic (deleteVertex outer (label h))) (outerValid : ∀ root, T1T2Collapse outer root)
    (blocks : ∀ q, q ≠ label h → ∀ root,
      T1T2Collapse (attachReturn (inducedRelation internal (fun x => label x = q))
        ⟨exit q, exitIn q⟩ ⟨entry q, entryIn q⟩) root) (x : V) :
    (rootSeseInterface h vertices complete
      (sese_substitution_strong entryIn exitIn fibers strong loopless)
      (sese_substitution_everywhere vertices complete entryIn exitIn rootFiber fibers strong loopless flat outerValid blocks)).exit
        (componentOf (deleteVertex (seseSubstitutionRelation internal label entry exit outer) h) x) = exit (label x) := by
  let E := seseSubstitutionRelation internal label entry exit outer
  let globalStrong := sese_substitution_strong entryIn exitIn fibers strong loopless
  let all := sese_substitution_everywhere vertices complete entryIn exitIn rootFiber fibers strong loopless flat outerValid blocks
  let ports := rootSeseInterface h vertices complete globalStrong all
  by_cases sameRoot : x = h
  · subst x
    have original : ports.exit (componentOf (deleteVertex E h) h) = h :=
      deleted_root_component_singleton (sameSCC_symm (component_eq_iff.mp (ports.exitFiber _)))
    exact original.trans (rootFiber _ (exitIn (label h))).symm
  · have outside : label x ≠ label h := fun equal => sameRoot (rootFiber x equal)
    obtain ⟨source, _⟩ := sese_substitution_exit_source entryIn exitIn fibers strong loopless (label x) outside
    obtain ⟨y, out, edge⟩ := source.2
    have crossing : componentOf (deleteVertex E h) (exit (label x)) ≠ componentOf (deleteVertex E h) y := by
      intro equal
      exact out (((sese_substitution_deleted_scc_iff rootFiber fibers flat).mp (component_eq_iff.mp equal)).symm.trans (exitIn _))
    have same : componentOf (deleteVertex E h) (exit (label x)) = componentOf (deleteVertex E h) x :=
      component_eq_iff.mpr ((sese_substitution_deleted_scc_iff rootFiber fibers flat).mpr (exitIn _))
    have recovered := ports.exits (exit (label x)) y crossing edge
    exact ((congrArg ports.exit same).symm.trans recovered.symm)

end ReducibleFlow.Formal

