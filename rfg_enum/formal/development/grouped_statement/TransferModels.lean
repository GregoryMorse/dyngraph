module
public import EndpointPackages
public import CyclicOrbitConfigurationCounting

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The actual vertices in t+1 cycles, of lengths (ell+1)*(gamma_i+1). -/
abbrev RotationVertices {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :=
  OrbitCycleVertex ell gamma

/-- Literal residue constructors avoid implicit nonzero-instance proofs in
the types of dependent fibers. -/
def rotationZero (ell : Nat) : Fin (ell+1) := ⟨0,Nat.zero_lt_succ ell⟩

theorem rotation_mod_bound (ell value : Nat) : value%(ell+1)<ell+1 :=
  Nat.mod_lt _ (Nat.zero_lt_succ ell)

def rotationOne (ell : Nat) : Fin (ell+1) :=
  ⟨1%(ell+1),rotation_mod_bound ell 1⟩

theorem rotation_vertex_bound {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationVertices ell gamma) :
    (v.2.val+1)%((ell+1)*(gamma v.1+1))<((ell+1)*(gamma v.1+1)) :=
  Nat.mod_lt _ (Nat.mul_pos (Nat.zero_lt_succ ell) (Nat.zero_lt_succ _))

def rotationNext {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationVertices ell gamma) : RotationVertices ell gamma :=
  ⟨v.1,⟨(v.2.val+1)%((ell+1)*(gamma v.1+1)),
    rotation_vertex_bound v⟩⟩

theorem rotation_origin_bound {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :
    0<(ell+1)*(gamma (rotationZero t)+1) :=
  Nat.mul_pos (Nat.zero_lt_succ ell) (Nat.zero_lt_succ _)

/-- The actual first-cycle origin, separated from the assignment predicate
so its bound proof is not copied into every dependent coercion. -/
def rotationOrigin {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) : RotationVertices ell gamma :=
  ⟨rotationZero t,⟨0,rotation_origin_bound ell gamma⟩⟩

/-- Positions name the actual region fibers. The fiber through the first
cycle's origin is zero; partition injectivity below removes rotational labels. -/
abbrev RotationAssignment {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :=
  {a : RotationVertices ell gamma → Fin (ell+1) //
    (∀ v, a (rotationNext v)=a v+rotationOne ell) ∧
      a (rotationOrigin ell gamma)=rotationZero ell}

abbrev RotationFiber {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (k : Fin (ell+1)) := {v // a.val v=k}

def rotationStep {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (k : Fin (ell+1)) (v : RotationFiber a k) :
    RotationFiber a (k+rotationOne ell) := ⟨rotationNext v.val, by rw [a.property.1,v.property]⟩

/-- Every actual region carries its full graph and header. Covariance is
given on headers and edges, without transport/listing or phase-code oracles. -/
abbrev RotationRegions {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) :=
  {G : (k : Fin (ell+1)) → PointedRegion (RotationFiber a k) // ∀ k,
    (G (k+rotationOne ell)).1=rotationStep a k (G k).1 ∧
    ∀ u v : RotationFiber a k, (G k).2.val u v ↔
      (G (k+rotationOne ell)).2.val (rotationStep a k u) (rotationStep a k v)}

abbrev RotationConfiguration {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :=
  (a : RotationAssignment ell gamma) × RotationRegions a

/-- The induced return permutation has cycle lengths gamma_i+1. -/
abbrev RotationReturnVertices {t : Nat} (gamma : Fin (t+1) → Nat) :=
  ReturnCycleVertex gamma

theorem rotation_return_bound {t : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationReturnVertices gamma) : (v.2.val+1)%(gamma v.1+1)<gamma v.1+1 :=
  Nat.mod_lt _ (Nat.zero_lt_succ _)

def rotationReturnNext {t : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationReturnVertices gamma) : RotationReturnVertices gamma :=
  ⟨v.1,⟨(v.2.val+1)%(gamma v.1+1),rotation_return_bound v⟩⟩

def rotationReturnCount {t : Nat} (gamma : Fin (t+1) → Nat) : Nat :=
  Nat.card {G : PointedRegion (RotationReturnVertices gamma) //
    rotationReturnNext G.1=G.1 ∧ ∀ u v, G.2.val u v ↔
      G.2.val (rotationReturnNext u) (rotationReturnNext v)}

def rotationRootedCount {t : Nat} (gamma : Fin (t+1) → Nat)
    (h : RotationReturnVertices gamma) : Nat :=
  Nat.card {E : RotationReturnVertices gamma → RotationReturnVertices gamma → Prop //
    Strong E ∧ Loopless E ∧ T1T2Collapse E h ∧
      ∀ u v, E u v ↔ E (rotationReturnNext u) (rotationReturnNext v)}

/-- Ordinary forward iteration; no permutation library is hidden in the statement. -/
def rotationIterate {V : Type} (f : V → V) (n : Nat) (v : V) : V :=
  Nat.rec v (fun _ w => f w) n

theorem rotation_position_iterate {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (n : Nat) (v : RotationVertices ell gamma) :
    a.val (rotationIterate rotationNext n v)=a.val v+
      (⟨n%(ell+1),Nat.mod_lt _ (Nat.zero_lt_succ ell)⟩ : Fin (ell+1)) := by
  induction n with
  | zero => simp [rotationIterate]
  | succ n ih =>
    change a.val (rotationNext (rotationIterate rotationNext n v))=_
    have residues : (⟨n%(ell+1),Nat.mod_lt _ (Nat.zero_lt_succ ell)⟩ : Fin (ell+1))+rotationOne ell=
        ⟨(n+1)%(ell+1),Nat.mod_lt _ (Nat.zero_lt_succ ell)⟩ := by
      apply Fin.ext
      change (n%(ell+1)+1%(ell+1))%(ell+1)=(n+1)%(ell+1)
      exact (Nat.add_mod _ _ _).symm
    exact ((a.property.1 _).trans (congrArg (fun x => x+rotationOne ell) ih)).trans
      ((add_assoc _ _ _).trans (congrArg (fun x => a.val v+x) residues))

/-- The return map acts on the actual zero region, not an unrelated state code. -/
def rotationRegionReturn {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) :
    RotationFiber a (rotationZero ell) :=
  ⟨rotationIterate rotationNext (ell+1) v.val,by
    have positions := rotation_position_iterate a (ell+1) v.val
    have zeroMod : (⟨(ell+1)%(ell+1),Nat.mod_lt _ (Nat.zero_lt_succ ell)⟩ : Fin (ell+1))=0 :=
      Fin.ext (Nat.mod_self _)
    exact positions.trans ((congrArg₂ (fun x y : Fin (ell+1) => x+y) v.property zeroMod).trans (Fin.add_zero 0))⟩

def rotationExactPeriod {V : Type} (f : V → V) (v : V) (period : Nat) : Prop :=
  0<period ∧ rotationIterate f period v=v ∧
    ∀ n, 0<n → n<period → rotationIterate f n v≠v

/-- Computational fields fix these proof-bearing constructors completely.
Their bound and membership witnesses have no computational significance. -/
theorem publication_rotation_zero (ell : Nat) : (rotationZero ell).val=0 := rfl

theorem publication_rotation_one (ell : Nat) : (rotationOne ell).val=1%(ell+1) := rfl

theorem publication_rotation_next {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationVertices ell gamma) :
    (rotationNext v).1=v.1 ∧ (rotationNext v).2.val=(v.2.val+1)%((ell+1)*(gamma v.1+1)) := ⟨rfl,rfl⟩

theorem publication_rotation_origin {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :
    (rotationOrigin ell gamma).1=rotationZero t ∧ (rotationOrigin ell gamma).2.val=0 := ⟨rfl,rfl⟩

theorem publication_rotation_step {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (k : Fin (ell+1)) (v : RotationFiber a k) :
    (rotationStep a k v).val=rotationNext v.val := rfl

theorem publication_rotation_return_next {t : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationReturnVertices gamma) :
    (rotationReturnNext v).1=v.1 ∧ (rotationReturnNext v).2.val=(v.2.val+1)%(gamma v.1+1) := ⟨rfl,rfl⟩

theorem publication_rotation_return {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) :
    (rotationRegionReturn a v).val=rotationIterate rotationNext (ell+1) v.val := rfl

end ReducibleFlow.Statement
