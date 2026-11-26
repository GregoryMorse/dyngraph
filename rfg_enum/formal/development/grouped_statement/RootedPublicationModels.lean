module
public import ProgramPackages
public import GeometryPackages
public import TransferPackages

/-! The complete rooted subject proposed for the first linked registry entry.
The other subjects keep every-root and root-election assertions; no such
assertion is removed from the shared proof corpus by this partition. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Rooted structural characterization, unique SCC-region assembly,
perturbations and the exact quotient/return gluing criteria. -/
structure RootedStructureSpecification : Prop where
  hu : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h →
    (T1T2Collapse E h ↔ HUreducible E h)
  hierarchy : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h →
    (T1T2Collapse E h ↔ EntryHierarchy E (fun _ => True) h)
  regions : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h → T1T2Collapse E h →
    ∃ header, RegionAssembly E h (componentOf E) header
  assembly : ∀ n (E : Fin n → Fin n → Prop) h (I : Type) (label : Fin n → I) header,
    RegionAssembly E h label header → T1T2Collapse E h ∧ ∀ a b, SameSCC E a b ↔ label a=label b
  canonical : ∀ n (E : Fin n → Fin n → Prop) h (I J : Type) (label : Fin n → I) header
    (other : Fin n → J) otherHeader, RegionAssembly E h label header → RegionAssembly E h other otherHeader →
      (∀ a b, label a=label b ↔ other a=other b) ∧ ∀ v, header (label v)=otherHeader (other v)
  deletion : ∀ n (E F : Fin n → Fin n → Prop) h, (∀ u v, F u v → E u v) →
    Flow F h → T1T2Collapse E h → T1T2Collapse F h
  insertion : ∀ n (E : Fin n → Fin n → Prop) h a b, Flow E h → T1T2Collapse E h →
    Dominates E h b a → T1T2Collapse (insertEdge E a b) h
  peel : ∀ n (E : Fin n → Fin n → Prop) (S : Fin n → Prop) (b x : {q // S q}) h,
    (∀ a d, ¬S a → S d → E a d → d=b.val) → Strong E →
    (∀ a d, S a → S d → Reach (inside E S) a d) → ¬S h →
    (∀ u v, S u → ¬S v → E u v → ∀ xs, Path E v xs b.val → h ∈ xs++[b.val]) →
    (T1T2Collapse E x.val ↔ T1T2Collapse (blockRelation E S) none ∧ T1T2Collapse (returnRelation E S b) (some x))
  quotient : ∀ n (E : Fin n → Fin n → Prop) h (Q : Type) (f : Fin n → Q),
    (∀ q, ∃ v, f v=q) → StrongFibers E f → Flow E h → T1T2Collapse E h →
    T1T2Collapse (quotientRelation E f) (f h)
  unquotient : ∀ n (E : Fin n → Fin n → Prop) (S : Fin n → Prop) h b,
    (∀ a d, ¬S a → S d → E a d → d=b) → ¬S h → Flow E h → HUreducible (inside E S) b →
    T1T2Collapse (blockRelation E S) (blockVertex S h) → T1T2Collapse E h

/-- Actual decorated-region populations under cyclic rotation. The phase
count includes every fixed header, and return periods are exact. -/
structure RootedOrbitTransferSpecification : Prop where
  injective : ∀ {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a b : RotationAssignment ell gamma),
    (∀ u v, a.val u=a.val v ↔ b.val u=b.val v) → a=b
  count : ∀ {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat),
    Nat.card (RotationConfiguration ell gamma)=(ell+1)^t*rotationReturnCount gamma
  noHeader : ∀ {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat),
    (∀ i, gamma i≠0) → Nat.card (RotationConfiguration ell gamma)=0
  fixedHeader : ∀ {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat)
    (h : RotationReturnVertices gamma), rotationReturnNext h=h →
    Nat.card (RotationConfiguration ell gamma)=
      (ell+1)^t*Nat.card {i : Fin (t+1) // gamma i=0}*rotationRootedCount gamma h
  period : ∀ {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) period,
    rotationExactPeriod (rotationRegionReturn a) v period →
      rotationExactPeriod rotationNext v.val ((ell+1)*period)

/-- One explicit six-table evaluator gives all four entry-preserving
Burnside families and both distinct-endpoint families, with exact division. -/
structure RootedEquivariantSpecification : Prop where
  fixed : ∀ address, cycleTransition compiledCycleTable address=compiledCycleTable address
  unique : ∀ values : CycleAddress → Int,
    (∀ address, cycleTransition values address=values address) → values=compiledCycleTable
  header : ∀ p, compiledCycleTable (.header p)=(cycleFixedStrong p : Int)
  classes : ∀ kind n (h : Fin n),
    cycleOrbitCount kind n h=compiledCycleNumerator kind (n-1)/(n-1).factorial
  divisible : ∀ kind n, n.factorial ∣ compiledCycleNumerator kind n
  endpoints : ∀ pointed loops n (h t : Fin n), t≠h →
    compiledEndpointNumerator pointed loops (n-2)=endpointOrbitCount pointed loops n h t*(n-2).factorial
  endpointClasses : ∀ pointed loops n (h t : Fin n), t≠h →
    endpointOrbitCount pointed loops n h t=compiledEndpointNumerator pointed loops (n-2)/(n-2).factorial

/-- All principal rooted results together, with a literal costed labeled
program and the same reachable table in both endpoint recurrences. -/
structure RootedPublicationSpecification : Prop where
  identities : IdentitySpecification
  structureTheorem : RootedStructureSpecification
  labeled : ProgramSpecification ∧
    ∃ T F, SinkSpecification programmedReach T ∧ ExitSpecification programmedReach F
  orbitTransfer : RootedOrbitTransferSpecification
  equivariant : RootedEquivariantSpecification

end ReducibleFlow.Statement
