module
public import RootedPublicationModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The every-root part of the geometry theorem, separate from the rooted
hierarchy/gluing contract. Unpointed partition normal forms and source-SCC
elections belong to the statistics/elections subject, not to this package. -/
structure EverywhereGeometrySpecification : Prop where
  returns : ∀ n (E : Fin n → Fin n → Prop) h, Strong E → T1T2Collapse E h →
    ((∀ root, T1T2Collapse E root) ↔
      (∀ root, T1T2Collapse (rootSkeleton E h) root) ∧ RootReturnCertificates E h)
  sese : ∀ n (E : Fin n → Fin n → Prop) (S : Fin n → Prop) root e outside,
    Strong E → (∀ r, T1T2Collapse E r) →
    EntryHierarchy E (fun _ => True) root →
    HierarchyDescent E (fun _ => True) root S e → ¬S outside →
      ∃ a, ExitSource E S a ∧ ∀ w, ExitSource E S w → w=a
  flat : ∀ n (E : Fin n → Fin n → Prop) h,
    Strong E → Acyclic (deleteVertex E h) →
      ((∀ root, T1T2Collapse E root) ↔ UniqueConeEscapeTargets E h)
  returnDeletion : ∀ n (E : Fin n → Fin n → Prop) r,
    (∀ root, T1T2Collapse E root) →
    Strong (inducedRelation E (fun v => v≠r)) →
      ∀ root, T1T2Collapse (inducedRelation E (fun v => v≠r)) root
  uniqueReturn : ∀ n (E : Fin n → Fin n → Prop) x u v, Strong E →
    (∀ a b, a≠x → b≠x → Reach (inside E (fun w => w≠x)) a b) →
    u≠x → v≠x → u≠v → E u x → E v x →
      ¬T1T2Collapse E u ∨ ¬T1T2Collapse E v

end ReducibleFlow.Statement
