module

public import LNF.Reducible.NaturalLoop

public section

/-!
Acyclic ordinary graphs have no non-self forest and no SELF loops.
The ACTUAL total static collapse returns initialState, including identity
owners, empty headers/bodies and NONHEADER types, for every valid jungle.
No accepted oracle, HU premise or desired empty output is assumed.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- Standard ordinary-graph acyclicity excludes every self edge. -/
theorem acyclic_no_self_edge (I : CollapseInputs V)
    (acyclic : Acyclic (fun a b => I.edge a b = true)) (v : V) :
    I.edge v v = false := by
  apply Bool.eq_false_iff.mpr
  intro edge
  exact acyclic v v edge Reach.refl

/-- An ordinary back edge plus its valid real tree path would form a
directed cycle. No such edge exists in an acyclic ordinary graph. -/
theorem acyclic_no_back_edge (I : CollapseInputs V) (valid : ValidInput I)
    (acyclic : Acyclic (fun a b => I.edge a b = true)) (source head : V)
    (edge : I.edge source head = true) : staticBack I source head = false := by
  apply Bool.eq_false_iff.mpr
  intro back
  have below := ((staticBack_iff I source head).mp back).2
  have tree := tree_path_inside (configurationOfInput I valid) (ancestor_refl I.jungle head) below
  have ordinary : Reach (fun a b => I.edge a b = true) head source :=
    reach_mono (fun _ _ step => step.2.2) tree
  exact acyclic source head edge ordinary

/-- EVERY real raw/lifted static seed is absent, for ANY arriving state,
without an owner/family correctness hypothesis or supplied empty body. -/
theorem acyclic_no_static_seed (I : CollapseInputs V) (valid : ValidInput I)
    (acyclic : Acyclic (fun a b => I.edge a b = true)) (state : CollapseState V) (head key : V) :
    staticSeeds I state head key = false := by
  apply Bool.eq_false_iff.mpr
  intro seeded
  obtain ⟨source, _, edge, different, below, _⟩ := (staticSeeds_iff I state head key).mp seeded
  have absent := acyclic_no_back_edge I valid acyclic source head edge
  have present := (staticBack_iff I source head).mpr ⟨different, below⟩
  rw [absent] at present
  contradiction

/-- A literal static step from initialState is exactly an identity.
Its seed test and SELF/NONHEADER mark are computed from graph acyclicity. -/
theorem acyclic_static_step_initial (I : CollapseInputs V) (valid : ValidInput I)
    (acyclic : Acyclic (fun a b => I.edge a b = true)) (head : V) :
    collapseStep I initialState head = some initialState := by
  have noSeeds : I.vertices.any (staticSeeds I initialState head) = false := by
    apply Bool.eq_false_iff.mpr
    intro seeded
    obtain ⟨key, _, present⟩ := List.any_eq_true.mp seeded
    rw [acyclic_no_static_seed I valid acyclic initialState head key] at present
    contradiction
  have self := acyclic_no_self_edge I acyclic head
  rw [seedless_step I initialState head noSeeds]
  simp [markSeedless, initialState, self]

/-- ANY finite candidate sequence, in ANY order and with repetitions,
returns the exact initial state on an acyclic ordinary graph. -/
theorem acyclic_static_stages_initial (I : CollapseInputs V) (valid : ValidInput I)
    (acyclic : Acyclic (fun a b => I.edge a b = true)) (candidates : List V) :
    collapseStages I candidates initialState = some initialState := by
  induction candidates with
  | nil => rfl
  | cons head rest ih =>
    simp only [collapseStages, acyclic_static_step_initial I valid acyclic head]
    exact ih

/-- The ACTUAL sorted static collapse returns initialState. Jungle choice,
complete/unique registry and accepted current collapse are not premises. -/
theorem acyclic_collapse_initial (I : CollapseInputs V) (valid : ValidInput I)
    (acyclic : Acyclic (fun a b => I.edge a b = true)) :
    collapse I = some initialState :=
  acyclic_static_stages_initial I valid acyclic (reversePreorder I)

/-- Every DAG has EXACTLY empty LNF, all empty collapse bodies, identity
owners and NONHEADER types. Success and all fields of the returned output
are conclusions derived from the literal program, not correctness inputs. -/
theorem acyclic_empty_lnf (I : CollapseInputs V) (valid : ValidInput I)
    (acyclic : Acyclic (fun a b => I.edge a b = true)) :
    ∃ result, collapse I = some result ∧
      (∀ v, result.headers v = none) ∧
      (∀ v, result.bodies v = []) ∧
      (∀ v, result.owner v = v) ∧
      (∀ v, result.types v = .nonheader) := by
  exact ⟨initialState, acyclic_collapse_initial I valid acyclic,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- ALL valid jungles of an acyclic graph, even with differing vertex scan
orders, produce the SAME complete empty collapse state. This proves the
DAG empty-forest half of the dominator-information limitation. The concrete
different-immediate-dominator witness is a separate original obligation. -/
theorem acyclic_jungle_forest_agreement (first second : CollapseInputs V)
    (firstValid : ValidInput first) (secondValid : ValidInput second)
    (firstAcyclic : Acyclic (fun a b => first.edge a b = true))
    (secondAcyclic : Acyclic (fun a b => second.edge a b = true)) :
    collapse first = some initialState ∧ collapse second = some initialState ∧ collapse first = collapse second := by
  have left := acyclic_collapse_initial first firstValid firstAcyclic
  have right := acyclic_collapse_initial second secondValid secondAcyclic
  exact ⟨left, right, left.trans right.symm⟩

/-- Every valid jungle of a DAG is augmented-HU reducible. The actual
back-edge domination criterion is vacuous because graph acyclicity derives
absence of every ordinary back edge, rather than assuming acceptance. -/
theorem acyclic_augmented_hu (I : CollapseInputs V) (valid : ValidInput I)
    (acyclic : Acyclic (fun a b => I.edge a b = true)) :
    HUreducible (collapseGraph I) none := by
  apply back_dominated_augmented_hu I valid
  intro source head edge back
  rw [acyclic_no_back_edge I valid acyclic source head edge] at back
  contradiction

end LNF.Reducible
