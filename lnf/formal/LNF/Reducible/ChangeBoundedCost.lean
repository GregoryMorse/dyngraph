module

public import LNF.Reducible.ItemizedCost
import LNF.Reducible.CrossCommit
public import LNF.Reducible.InsertionNonTreeDriver

public section

/-!
L13 (paper claim `red:prop:cb`, the insertion side): the change-bounded non-tree paths, charged in the
`ItemizedCost` model.

* `climbSteps` is the number of header traversals of the actual `findLoopHead` loop (it mirrors the
  recursion and `climbSteps_run` ties it to the operational `ClimbRun`); a lift costs
  `climbSteps + 1` inspections and, in a maintained state, at most `d`.
* `collectWork` charges the actual source collector: one pop per body element and, per scanned
  non-back predecessor, one read plus one lift.  `collectWork_le`: at most
  `|body| + (d+1) E(body)` where `E` counts the scanned predecessors.
* `back_cross_collect_cost`: the accepted back/cross insertion costs the source lift plus
  `collectWork` of the collected delta, at most `d + |δ| + (d+1) E(δ)`, with the scanned
  predecessors bounded by the in-degrees of the current graph.
* `nonTreeCharge_le`: every non-tree fast path (self, forward, loop-free cross target, source already a
  member of the header) costs at most `d + 2`.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u}

/-! ### Lift cost -/

/-- Header traversals of `findLoopHead` (one per `ClimbRun.step`). -/
@[expose] def climbSteps (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (x head : V) : Nat :=
  match _current : headers x with
  | none => 0
  | some p => if intervalAncestor J p head then 0 else climbSteps J headers strict p head + 1
termination_by J.pre (some x)
decreasing_by exact strict x p _current

theorem climbSteps_run (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (x head : V) :
    ClimbRun J headers head x (findLoopHead J headers strict x head) (climbSteps J headers strict x head) := by
  cases current : headers x with
  | none =>
    have e : climbSteps J headers strict x head = 0 := by rw [climbSteps, current]
    rw [e, findLoopHead_none J headers strict x head current]
    exact ClimbRun.stop (Or.inl current)
  | some p =>
    by_cases contains : intervalAncestor J p head
    · have e : climbSteps J headers strict x head = 0 := by
        rw [climbSteps, current]
        simp only [if_pos contains]
      rw [e, findLoopHead_stop J headers strict x head p current contains]
      exact ClimbRun.stop (Or.inr ⟨p, current, contains⟩)
    · have e : climbSteps J headers strict x head = climbSteps J headers strict p head + 1 := by
        rw [climbSteps, current]
        simp only [if_neg contains]
      rw [e, findLoopHead_step J headers strict x head p current contains]
      exact ClimbRun.step current contains (climbSteps_run J headers strict p head)
termination_by J.pre (some x)
decreasing_by exact strict x p current

/-- A lift charges its traversals plus the final stop inspection. -/
@[expose] def liftCost (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (head x : V) : Nat := climbSteps J headers strict x head + 1

/-- Every lift of a committed (nested) header table costs at most `d`. -/
theorem liftCost_le_depth (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (links : ∀ node parent, headers node = some parent → J.Anc parent node ∧ parent ≠ node)
    (vertices : List V) (registered : ∀ node, node ∈ vertices) (head x : V) :
    liftCost J headers strict head x ≤ jungleDepth J vertices :=
  Nat.le_trans (climbRun_inspections_le_depth links (climbSteps_run J headers strict x head))
    (parentDepth_le_jungleDepth J vertices (registered x))

/-! ### The collector -/

variable [DecidableEq V]

/-- The scanned (non-back, non-loop) predecessors of `v`. -/
@[expose] def collectPreds (C : CollectInputs V) (v : V) : List V :=
  C.vertices.filter (fun w => rawCandidate C w v)

/-- Actual charge of the source collector over its popped `body`: one pop per element, and per
scanned predecessor one read plus one lift of cost `lc`. -/
@[expose] def collectWork (C : CollectInputs V) (lc : V → Nat) (body : List V) : Nat :=
  vertexWeightSum (fun v => 1 + vertexWeightSum (fun w => 1 + lc w) (collectPreds C v)) body

def collectScans (C : CollectInputs V) (body : List V) : Nat :=
  vertexWeightSum (fun v => (collectPreds C v).length) body

omit [DecidableEq V] in
theorem sum_lift_le (lc : V → Nat) (L : Nat) (h : ∀ w, lc w ≤ L) (l : List V) :
    vertexWeightSum (fun w => 1 + lc w) l ≤ (L + 1) * l.length := by
  induction l with
  | nil => simp [vertexWeightSum]
  | cons a rest ih =>
    rw [vertexWeightSum_cons, List.length_cons, Nat.mul_succ]
    have := h a
    omega

theorem collectWork_le (C : CollectInputs V) (lc : V → Nat) (L : Nat) (h : ∀ w, lc w ≤ L)
    (body : List V) : collectWork C lc body ≤ body.length + (L + 1) * collectScans C body := by
  induction body with
  | nil => simp [collectWork, collectScans, vertexWeightSum]
  | cons v rest ih =>
    unfold collectWork collectScans at *
    rw [vertexWeightSum_cons, vertexWeightSum_cons, List.length_cons, Nat.mul_add]
    have := sum_lift_le lc L h (collectPreds C v)
    omega

theorem collectPreds_length_le_inDegree (C : CollectInputs V) (I : CollapseInputs V)
    (vertices : C.vertices = I.vertices) (edge : ∀ w v, C.edge w v = I.edge w v) (v : V) :
    (collectPreds C v).length ≤ inDegree I v := by
  unfold collectPreds inDegree
  rw [vertices, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro w _ raw
  simp only [rawCandidate, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at raw
  rw [← edge]
  exact raw.1.1

theorem collectScans_le_degreeWork (C : CollectInputs V) (I : CollapseInputs V)
    (vertices : C.vertices = I.vertices) (edge : ∀ w v, C.edge w v = I.edge w v) (body : List V) :
    collectScans C body ≤ degreeWork I body := by
  unfold collectScans degreeWork vertexWeightSum
  induction body with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (collectPreds_length_le_inDegree C I vertices edge v) ih

/-- **Accepted back or cross insertion, `red:prop:cb` (ii).**  The source collector of the actual
maintained back (or cross) branch, with a body `δ` it popped once each: the source lift plus the
collector charge is at most `d + |δ| + (d+1) E(δ)`, where `E(δ)` is the in-degree sum of `δ` in the
current graph. -/
theorem back_collect_cost (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) (body : List V) :
    let C := maintainedBackSourceCollection I registered unique state forest source head
    let strict := maintained_strict_headers I registered unique state forest
    let lc := liftCost I.jungle state.headers strict head
    liftCost I.jungle state.headers strict head source + collectWork C lc body ≤
      jungleDepth I.jungle I.vertices + body.length +
        (jungleDepth I.jungle I.vertices + 1) * degreeWork (withBackEdge I source head true) body := by
  intro C strict lc
  have links : ∀ node parent, state.headers node = some parent → I.jungle.Anc parent node ∧ parent ≠ node :=
    fun v p link => maintained_empty_proper I registered unique state forest v p link
  have lcLe : ∀ w, lc w ≤ jungleDepth I.jungle I.vertices :=
    fun w => liftCost_le_depth I.jungle state.headers strict links I.vertices registered head w
  have src := lcLe source
  have work := collectWork_le C lc _ lcLe body
  have scans := collectScans_le_degreeWork C (withBackEdge I source head true) rfl (fun _ _ => rfl) body
  have mul := Nat.mul_le_mul_left (jungleDepth I.jungle I.vertices + 1) scans
  show lc source + collectWork C lc body ≤ _
  omega

/-- The cross branch's collection has the same cost bound (its graph is the current graph with
the cross edge). -/
theorem cross_collect_cost (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source target head : V) (body : List V) :
    let C := maintainedCrossSourceCollection I registered unique state forest source target head
    let strict := maintained_strict_headers I registered unique state forest
    let lc := liftCost I.jungle state.headers strict head
    liftCost I.jungle state.headers strict head source + collectWork C lc body ≤
      jungleDepth I.jungle I.vertices + body.length +
        (jungleDepth I.jungle I.vertices + 1) * degreeWork (withBackEdge I source target true) body := by
  intro C strict lc
  have links : ∀ node parent, state.headers node = some parent → I.jungle.Anc parent node ∧ parent ≠ node :=
    fun v p link => maintained_empty_proper I registered unique state forest v p link
  have lcLe : ∀ w, lc w ≤ jungleDepth I.jungle I.vertices :=
    fun w => liftCost_le_depth I.jungle state.headers strict links I.vertices registered head w
  have src := lcLe source
  have work := collectWork_le C lc _ lcLe body
  have scans := collectScans_le_degreeWork C (withBackEdge I source target true) rfl (fun _ _ => rfl) body
  have mul := Nat.mul_le_mul_left (jungleDepth I.jungle I.vertices + 1) scans
  show lc source + collectWork C lc body ≤ _
  omega

/-! ### Fast paths -/

/-- Charged cost of the classification and early guards of the non-tree insertion dispatcher:
classification and the interval tests are `O(1)` header/interval reads; a back or cross edge pays the
lift of its source (which is the whole cost when the lifted source is already a member). -/
def nonTreeCharge (I : CollapseInputs V) (headers : V → Option V) (strict : StrictHeaders I.jungle headers)
    (source target : V) : Nat :=
  match classify I.jungle source target with
  | .self => 1
  | .tree => 0
  | .forward => 2
  | .back => 1 + liftCost I.jungle headers strict target source
  | .cross =>
    match headers target with
    | none => 2
    | some head => 2 + liftCost I.jungle headers strict head source

/-- **Fast paths, `red:prop:cb` (i).**  Self, forward, loop-free-target cross, and every back or cross
edge whose lifted source is already a member cost at most `d + 2`. -/
theorem nonTreeCharge_le (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source target : V) :
    nonTreeCharge I state.headers (maintained_strict_headers I registered unique state forest) source target ≤
      jungleDepth I.jungle I.vertices + 2 := by
  have links : ∀ node parent, state.headers node = some parent → I.jungle.Anc parent node ∧ parent ≠ node :=
    fun v p link => maintained_empty_proper I registered unique state forest v p link
  unfold nonTreeCharge
  split
  · omega
  · omega
  · omega
  · have := liftCost_le_depth I.jungle state.headers (maintained_strict_headers I registered unique state forest)
      links I.vertices registered target source
    omega
  · split
    · omega
    · rename_i head _
      have := liftCost_le_depth I.jungle state.headers (maintained_strict_headers I registered unique state forest)
        links I.vertices registered head source
      omega

/-! ### The paper form `(1 + E(δ)) d` -/

omit [DecidableEq V] in
theorem climbRun_ne_head {J : Jungle V} {headers : V → Option V} {head x result : V} {n : Nat}
    (run : ClimbRun J headers head x result n) (different : x ≠ head) : result ≠ head := by
  induction run with
  | stop _ => exact different
  | @step v p result n link continues _ ih =>
    apply ih
    intro same
    apply continues
    rw [same]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

omit [DecidableEq V] in
theorem findLoopHead_ne_head (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (x head : V) (different : x ≠ head) : findLoopHead J headers strict x head ≠ head :=
  climbRun_ne_head (climbSteps_run J headers strict x head) different

theorem body_length_le_degree (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (head : V) (body : List V)
    (below : ∀ v, v ∈ body → I.jungle.Anc head v ∧ head ≠ v) :
    body.length ≤ degreeWork I body := by
  have bound := vertexWeightSum_mono (fun _ => 1) (inDegree I) body (fun v member =>
    proper_descendant_inDegree_positive I valid registered head v (below v member).1 (below v member).2)
  rw [vertexWeightSum_one] at bound
  exact bound

/-- **Accepted back insertion in the paper's form**: `O((1 + E(δ)) d)`; here at most
`(d + 2)(1 + E(δ))`, where `δ` is the collected body (the changed set by `collect_delta_exact`). -/
theorem back_collect_cost_paper (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) (valid : ValidInput (withBackEdge I source head true)) (different : source ≠ head)
    (body : List V) (collected : collectValidate
      (maintainedBackSourceCollection I registered unique state forest source head) = some body) :
    let strict := maintained_strict_headers I registered unique state forest
    liftCost I.jungle state.headers strict head source +
        collectWork (maintainedBackSourceCollection I registered unique state forest source head)
          (liftCost I.jungle state.headers strict head) body ≤
      (jungleDepth I.jungle I.vertices + 2) * (1 + degreeWork (withBackEdge I source head true) body) := by
  intro strict
  have cost := back_collect_cost I registered unique state forest source head body
  have noSelf : (maintainedBackSourceCollection I registered unique state forest source head).seeds
      (maintainedBackSourceCollection I registered unique state forest source head).head = false := by
    have lift : findLoopHead I.jungle state.headers strict source head ≠ head :=
      findLoopHead_ne_head I.jungle state.headers strict source head different
    show decide (findLoopHead I.jungle state.headers strict source head = head) = false
    simp [lift]
  have excludes := collected_body_excludes_head _ registered noSelf collected
  have below : ∀ v, v ∈ body → I.jungle.Anc head v ∧ head ≠ v := by
    intro v member
    refine ⟨(ancestor_iff_interval I.jungle head v).mpr
      (of_decide_eq_true (collected_body_allowed _ registered collected member)), ?_⟩
    intro same
    subst same
    exact excludes member
  have len := body_length_le_degree (withBackEdge I source head true) valid registered head body below
  dsimp only at cost
  have e : (jungleDepth I.jungle I.vertices + 2) * (1 + degreeWork (withBackEdge I source head true) body) =
      (jungleDepth I.jungle I.vertices + 2) + (jungleDepth I.jungle I.vertices + 2) *
        degreeWork (withBackEdge I source head true) body := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [e]
  have e2 : (jungleDepth I.jungle I.vertices + 2) * degreeWork (withBackEdge I source head true) body =
      (jungleDepth I.jungle I.vertices + 1) * degreeWork (withBackEdge I source head true) body +
        degreeWork (withBackEdge I source head true) body := by
    rw [Nat.add_mul (jungleDepth I.jungle I.vertices + 1) 1, Nat.one_mul]
  omega

end LNF.Reducible
