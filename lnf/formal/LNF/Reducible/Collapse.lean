module

public import LNF.DFS
public import LNF.Reducible.Collect
import LNF.Reducible.Partition
public import Init.Data.List.Sort.Lemmas

@[expose] public section

/-! Total reference execution of Definition collapse, over real vertices only.
The full static forest/body/dominance consequences are proved in
StaticCorrectness. Dynamic maintenance and Python-oracle refinement remain
separate obligations; correctness is not a field of the executable state. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

inductive LoopType where
  | nonheader | self | reducible
  deriving DecidableEq, Repr

structure CollapseInputs (V : Type u) where
  vertices : List V
  edge : V → V → Bool
  jungle : Jungle V

structure CollapseState (V : Type u) where
  owner : V → V
  headers : V → Option V
  types : V → LoopType
  bodies : V → List V

def initialState : CollapseState V where
  owner := id
  headers := fun _ => none
  types := fun _ => .nonheader
  bodies := fun _ => []

def staticBack (I : CollapseInputs V) (a b : V) : Bool :=
  decide (a ≠ b) && decide (intervalAncestor I.jungle b a)

def staticSeeds (I : CollapseInputs V) (state : CollapseState V) (h k : V) : Bool :=
  I.vertices.any (fun v => I.edge v h && staticBack I v h && decide (state.owner v = k))

def staticCollection (I : CollapseInputs V) (state : CollapseState V) (h : V) : CollectInputs V where
  vertices := I.vertices
  head := h
  edge := I.edge
  back := staticBack I
  lift := state.owner
  eff := fun _ => none
  allowed := fun v => decide (intervalAncestor I.jungle h v)
  seeds := staticSeeds I state h

def captureBody (state : CollapseState V) (h : V) (body : List V) : CollapseState V where
  owner := fun v => if state.owner v = h ∨ state.owner v ∈ body then h else state.owner v
  headers := fun v => if v ∈ body then some h else state.headers v
  types := fun v => if v = h then .reducible else state.types v
  bodies := fun v => if v = h then body else state.bodies v

def markSeedless (I : CollapseInputs V) (state : CollapseState V) (h : V) : CollapseState V where
  owner := state.owner
  headers := state.headers
  types := fun v => if v = h then (if I.edge h h then .self else .nonheader) else state.types v
  bodies := state.bodies

def collapseStep (I : CollapseInputs V) (state : CollapseState V) (h : V) : Option (CollapseState V) :=
  if I.vertices.any (staticSeeds I state h) then
    (collectValidate (staticCollection I state h)).map (captureBody state h)
  else some (markSeedless I state h)

def collapseStages (I : CollapseInputs V) : List V → CollapseState V → Option (CollapseState V)
  | [], state => some state
  | h :: rest, state =>
    match collapseStep I state h with
    | none => none
    | some next => collapseStages I rest next

def reversePreorder (I : CollapseInputs V) : List V :=
  I.vertices.mergeSort (fun a b => decide (I.jungle.pre (some b) ≤ I.jungle.pre (some a)))

def collapse (I : CollapseInputs V) : Option (CollapseState V) :=
  collapseStages I (reversePreorder I) initialState

theorem staticBack_iff (I : CollapseInputs V) (a b : V) :
    staticBack I a b = true ↔ a ≠ b ∧ I.jungle.Anc b a := by
  simp only [staticBack, Bool.and_eq_true, decide_eq_true_eq]
  rw [ancestor_iff_interval]
  rfl

theorem staticSeeds_iff (I : CollapseInputs V) (state : CollapseState V) (h k : V) :
    staticSeeds I state h k = true ↔
      ∃ v, v ∈ I.vertices ∧ I.edge v h = true ∧ v ≠ h ∧
        I.jungle.Anc h v ∧ state.owner v = k := by
  simp [staticSeeds, staticBack_iff, and_assoc]

theorem static_expansion_iff (I : CollapseInputs V) (state : CollapseState V) (h k v : V) :
    expand (staticCollection I state h) k v = true ↔
      k ≠ h ∧ ∃ w, w ∈ I.vertices ∧ I.edge w v = true ∧ w ≠ v ∧
        ¬ (w ≠ v ∧ I.jungle.Anc v w) ∧ state.owner w = k := by
  rw [expand_iff, liftedRead_iff]
  have sentinel : Not ((none : Option V) = some h) := by simp
  simp only [rawCandidate_iff, staticCollection]
  constructor
  · rintro ⟨⟨w, registered, ⟨edge, different, notBack⟩, lifted⟩, excluded⟩
    have notBack' : ¬ (w ≠ v ∧ I.jungle.Anc v w) := by
      intro back
      have classified := (staticBack_iff I w v).mpr back
      rw [notBack] at classified
      contradiction
    exact ⟨excluded.1, w, registered, edge, different, notBack', lifted⟩
  · rintro ⟨excluded, w, registered, edge, different, notBack, lifted⟩
    have unclassified : staticBack I w v = false := Bool.eq_false_iff.mpr
      (fun back => notBack ((staticBack_iff I w v).mp back))
    exact ⟨⟨w, registered, ⟨edge, different, unclassified⟩, lifted⟩, excluded, sentinel⟩

omit [DecidableEq V] in
theorem reversePreorder_registered (I : CollapseInputs V) (v : V) :
    v ∈ reversePreorder I ↔ v ∈ I.vertices := by
  exact List.mem_mergeSort

theorem seedless_step (I : CollapseInputs V) (state : CollapseState V) (h : V)
    (noSeeds : I.vertices.any (staticSeeds I state h) = false) :
    collapseStep I state h = some (markSeedless I state h) := by
  simp [collapseStep, noSeeds]

theorem seedless_frame (I : CollapseInputs V) (state : CollapseState V) (h : V) :
    (markSeedless I state h).owner = state.owner ∧
    (markSeedless I state h).headers = state.headers ∧
    (markSeedless I state h).bodies = state.bodies := ⟨rfl, rfl, rfl⟩

theorem capture_preserves_partition (state : CollapseState V) (h : V) (body : List V)
    (partition : ∀ v, state.owner (state.owner v) = state.owner v)
    (root : state.owner h = h) (v : V) :
    (captureBody state h body).owner ((captureBody state h body).owner v) =
      (captureBody state h body).owner v := by
  let P : Partition V := ⟨state.owner, partition⟩
  exact mergeOwner_idempotent P h body root v

theorem capture_headers_frame (state : CollapseState V) (h : V) (body : List V) (v : V)
    (outside : v ∉ body) : (captureBody state h body).headers v = state.headers v := by
  simp [captureBody, outside]

theorem capture_header_exact (state : CollapseState V) (h : V) (body : List V) (v : V)
    (included : v ∈ body) : (captureBody state h body).headers v = some h := by
  simp [captureBody, included]

omit [DecidableEq V] in
theorem reversePreorder_order (I : CollapseInputs V) :
    (reversePreorder I).Pairwise (fun a b => I.jungle.pre (some b) ≤ I.jungle.pre (some a)) := by
  have trans : ∀ a b c : V,
      decide (I.jungle.pre (some b) ≤ I.jungle.pre (some a)) = true →
      decide (I.jungle.pre (some c) ≤ I.jungle.pre (some b)) = true →
      decide (I.jungle.pre (some c) ≤ I.jungle.pre (some a)) = true := by
    intro a b c ab bc
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true bc) (of_decide_eq_true ab))
  have total : ∀ a b : V,
      (decide (I.jungle.pre (some b) ≤ I.jungle.pre (some a)) ||
        decide (I.jungle.pre (some a) ≤ I.jungle.pre (some b))) = true := by
    intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Nat.le_total _ _
  have ordered := List.pairwise_mergeSort trans total I.vertices
  exact ordered.imp (fun relation => of_decide_eq_true relation)

theorem static_body_representatives (I : CollapseInputs V) (state : CollapseState V) (h : V)
    (registered : ∀ v, v ∈ I.vertices)
    (partition : ∀ v, state.owner (state.owner v) = state.owner v)
    {body : List V} (success : collectValidate (staticCollection I state h) = some body)
    {k : V} (included : k ∈ body) : state.owner k = k := by
  have closure := (collected_body_exact (staticCollection I state h) registered success k).mp included
  apply closure_least (P := fun v => state.owner v = v) ?_ ?_ closure
  · intro v seed
    obtain ⟨w, _, _, _, _, same⟩ := (staticSeeds_iff I state h v).mp seed
    rw [← same]
    exact partition w
  · intro v u edge _
    obtain ⟨_, w, _, _, _, _, same⟩ := (static_expansion_iff I state h v u).mp edge
    rw [← same]
    exact partition w

theorem static_body_excludes_header (I : CollapseInputs V) (state : CollapseState V) (h : V)
    (registered : ∀ v, v ∈ I.vertices)
    (freshOwner : ∀ v, state.owner v = h → v = h)
    {body : List V} (success : collectValidate (staticCollection I state h) = some body) :
    h ∉ body := by
  intro included
  have closure := (collected_body_exact (staticCollection I state h) registered success h).mp included
  have different : h ≠ h := by
    apply closure_least (P := fun v => v ≠ h) ?_ ?_ closure
    · intro v seed same
      obtain ⟨w, _, _, differentW, _, owner⟩ := (staticSeeds_iff I state h v).mp seed
      exact differentW (freshOwner w (owner.trans same))
    · intro v u edge _
      exact ((static_expansion_iff I state h v u).mp edge).1
  exact different rfl

theorem static_body_subtree (I : CollapseInputs V) (state : CollapseState V) (h : V)
    (registered : ∀ v, v ∈ I.vertices)
    {body : List V} (success : collectValidate (staticCollection I state h) = some body)
    {k : V} (included : k ∈ body) : I.jungle.Anc h k := by
  have allowed := collected_body_allowed (staticCollection I state h) registered success included
  have interval : intervalAncestor I.jungle h k := of_decide_eq_true allowed
  exact (ancestor_iff_interval I.jungle h k).mpr interval

theorem capture_group_subtree (J : Jungle V) (state : CollapseState V) (h : V) (body : List V)
    (oldSubtree : ∀ v, J.Anc (state.owner v) v)
    (bodySubtree : ∀ v, v ∈ body → J.Anc h v) (v : V) :
    J.Anc ((captureBody state h body).owner v) v := by
  by_cases captured : state.owner v = h ∨ state.owner v ∈ body
  · change J.Anc (if state.owner v = h ∨ state.owner v ∈ body then h else state.owner v) v
    rw [if_pos captured]
    rcases captured with atHead | inBody
    · have old := oldSubtree v
      rwa [atHead] at old
    · exact ancestor_trans (bodySubtree _ inBody) (oldSubtree v)
  · change J.Anc (if state.owner v = h ∨ state.owner v ∈ body then h else state.owner v) v
    rw [if_neg captured]
    exact oldSubtree v

end LNF.Reducible