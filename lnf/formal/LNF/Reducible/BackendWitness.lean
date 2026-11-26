module

public import LNF.Reducible.JungleWitness
public import LNF.Reducible.DeletionReportedDriver

public section

/-!
Backend dependence of a single update. On the same accepted (HU-reducible) state, two repairs of
the same tree-edge deletion that both satisfy Contract D1-D3 (valid current configuration, the
complete old subtree reported, parents outside it unchanged) can produce different jungles. After
deleting `u -> a` from the chain `u -> a -> b` both repairs are accepted but their loop forests
differ; after deleting `r -> u` from the chain `r -> u -> a -> b` one repair is accepted and the
other rejected. Every validity, contract, execution and verdict clause is kernel-checked.
-/

set_option autoImplicit false
namespace LNF.Reducible.JungleWitness
open LNF ReducibleFlow.Formal
attribute [local instance] vertexForall vertexExists optionForall

/-- the pre-state jungle of the verdict witness: the chain `r -> u -> a -> b` -/
def preParent : Vertex → Option Vertex
  | .u => some .r
  | .a => some .u
  | .b => some .a
  | _ => none

def prePre : Option Vertex → Nat
  | none => 0
  | some .r => 1
  | some .u => 2
  | some .a => 3
  | some .b => 4

def prePost : Option Vertex → Nat
  | none => 9
  | some .r => 8
  | some .u => 7
  | some .a => 6
  | some .b => 5

def preData : IntervalTreeData Vertex where
  parent := preParent
  pre := prePre
  post := prePost
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

def preJungle : Jungle Vertex := preData.toJungle

/-- the pre-state graph: `r -> u` plus `u -> a`, `a -> b`, `b -> a` -/
def preEdge (source target : Vertex) : Bool :=
  if source = .r ∧ target = .u then true else entryEdge source target

def preInput : CollapseInputs Vertex := ⟨vertices, preEdge, preJungle⟩

private theorem valid_of_intervals (I : CollapseInputs Vertex)
    (realTree : ∀ source target, I.jungle.realTreeEdge source target → I.edge source target = true)
    (classes : ∀ source target, I.edge source target = true →
      (I.jungle.pre (some source) ≤ I.jungle.pre (some target) ∧
        I.jungle.post (some target) ≤ I.jungle.post (some source)) ∨
      (I.jungle.pre (some target) ≤ I.jungle.pre (some source) ∧
        I.jungle.post (some source) ≤ I.jungle.post (some target)) ∨
      I.jungle.post (some target) < I.jungle.pre (some source)) : ValidInput I := by
  constructor
  · exact realTree
  · intro source target edge
    rcases edge with ⟨realSource, realTarget, rfl, rfl, real⟩ | ⟨rfl, realTarget, rfl, _⟩
    · rcases classes realSource realTarget real with forward | back | cross
      · exact Or.inl ((I.jungle.ancestry_intervals _ _).mpr forward)
      · exact Or.inr (Or.inl ((I.jungle.ancestry_intervals _ _).mpr back))
      · exact Or.inr (Or.inr cross)
    · exact Or.inl (I.jungle.spans realTarget)

theorem preValid : ValidInput preInput := valid_of_intervals preInput (by decide) (by decide)

private theorem order_of (I : CollapseInputs Vertex) (order : List Vertex)
    (permutation : order.Perm I.vertices)
    (sorted : order.Pairwise (fun lhs rhs => I.jungle.pre (some rhs) ≤ I.jungle.pre (some lhs))) :
    reversePreorder I = order := by
  apply List.Perm.eq_of_pairwise
    (le := fun lhs rhs => I.jungle.pre (some rhs) ≤ I.jungle.pre (some lhs))
  · intro lhs rhs _ _ forward backward
    exact Option.some.inj (I.jungle.pre_injective _ _ (Nat.le_antisymm backward forward))
  · exact reversePreorder_order I
  · exact sorted
  · exact (List.mergeSort_perm I.vertices _).trans permutation.symm

theorem preOrder : reversePreorder preInput = [.b, .a, .u, .r] :=
  order_of preInput _ (by decide) (by decide)

def preOutput : CollapseState Vertex :=
  (collapseStagesFuel preInput [.b, .a, .u, .r] initialState).getD initialState

private theorem some_getD {α : Type} (value : Option α) (fallback : α)
    (hasValue : value.isSome = true) : value = some (value.getD fallback) := by
  cases value with
  | none => contradiction
  | some result => rfl

/-- the actual sorted collapse accepts the pre-state -/
theorem preRun : collapse preInput = some preOutput := by
  rw [collapse, collapseStages_eq_fuel, preOrder]
  exact some_getD _ _ (by decide)

theorem preHU : HUreducible (collapseGraph preInput) none :=
  collapse_success_augmented_hu preInput preValid registered unique preRun

/-- deleting `r -> u` from the pre-state, the chain repair `u -> a -> b` meets the contract -/
theorem chainRepairContract :
    DeletionReportContract preInput accepted .r .u (some [.u, .a, .b]) := by
  refine ⟨rfl, ?_, fun h => absurd h (by simp), fun nodes h => ?_⟩
  · decide
  · cases h
    refine ⟨rfl, fun v => ?_, ?_⟩
    · rw [ancestor_iff_interval]
      revert v
      decide
    · decide

/-- deleting `r -> u` from the pre-state, the repair rooting the cycle at `b` meets the contract -/
theorem cycleRepairContract :
    DeletionReportContract preInput rejected .r .u (some [.u, .a, .b]) := by
  refine ⟨rfl, ?_, fun h => absurd h (by simp), fun nodes h => ?_⟩
  · decide
  · cases h
    refine ⟨rfl, fun v => ?_, ?_⟩
    · rw [ancestor_iff_interval]
      revert v
      decide
    · decide

/-- deleting `u -> a` from the chain `u -> a -> b`, the repair rooting the cycle at `a` meets the
    contract -/
theorem forestARepairContract :
    DeletionReportContract accepted forestA .u .a (some [.a, .b]) := by
  refine ⟨rfl, ?_, fun h => absurd h (by simp), fun nodes h => ?_⟩
  · decide
  · cases h
    refine ⟨rfl, fun v => ?_, ?_⟩
    · rw [ancestor_iff_interval]
      revert v
      decide
    · decide

/-- deleting `u -> a` from the chain `u -> a -> b`, the repair rooting the cycle at `b` meets the
    contract -/
theorem forestBRepairContract :
    DeletionReportContract accepted forestB .u .a (some [.a, .b]) := by
  refine ⟨rfl, ?_, fun h => absurd h (by simp), fun nodes h => ?_⟩
  · decide
  · cases h
    refine ⟨rfl, fun v => ?_, ?_⟩
    · rw [ancestor_iff_interval]
      revert v
      decide
    · decide

/-- Two D1-D3 repairs of the same tree-edge deletion on the same accepted state, one accepted and
    one rejected: the verdict depends on the backend -/
theorem backendVerdictDependence :
    ValidInput preInput ∧ HUreducible (collapseGraph preInput) none ∧
      preInput.edge .r .u = true ∧ preInput.jungle.realTreeEdge .r .u ∧
      DeletionReportContract preInput accepted .r .u (some [.u, .a, .b]) ∧ ValidInput accepted ∧
      DeletionReportContract preInput rejected .r .u (some [.u, .a, .b]) ∧ ValidInput rejected ∧
      HUreducible (collapseGraph accepted) none ∧ ¬ HUreducible (collapseGraph rejected) none :=
  ⟨preValid, preHU, rfl, rfl, chainRepairContract, acceptedValid, cycleRepairContract,
    rejectedValid, acceptedHU, rejectedNotHU⟩

/-- Two D1-D3 repairs of the same tree-edge deletion on the same accepted state, both accepted,
    with different loop forests: the maintained forest depends on the backend -/
theorem backendForestDependence :
    ValidInput accepted ∧ HUreducible (collapseGraph accepted) none ∧
      accepted.edge .u .a = true ∧ accepted.jungle.realTreeEdge .u .a ∧
      DeletionReportContract accepted forestA .u .a (some [.a, .b]) ∧ ValidInput forestA ∧
      DeletionReportContract accepted forestB .u .a (some [.a, .b]) ∧ ValidInput forestB ∧
      collapse forestA = some forestAOutput ∧ collapse forestB = some forestBOutput ∧
      forestAOutput.headers ≠ forestBOutput.headers :=
  ⟨acceptedValid, acceptedHU, rfl, rfl, forestARepairContract, forestAValid, forestBRepairContract,
    forestBValid, forestARun, forestBRun, differentForests⟩

end LNF.Reducible.JungleWitness
