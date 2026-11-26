module

public import LNF.Reducible.LoopMachine
public import LNF.Reducible.Canonical
import LNF.Reducible.Completeness
public import LNF.Reducible.Types

public section

/-! Tarjan's loop procedure as a program, and its agreement with the maintained static forest
(round M06, `red:inline:forest_agreement`, part 1).

`do_tarjan_loops` (`lnf_offline.py`), read as pseudo-code:

```
loopParent[v] = 0, type[v] = NONHEADER, lp = union-find on the vertices
for w in reverse preorder:
    loopBody = ∅;  worklist = { lp.find(y) | y ∈ pred[w], back(y, w) }
    if w ∈ worklist: worklist.remove(w); type[w] = SELF
    if worklist ≠ ∅: type[w] = REDUCIBLE
    while worklist ≠ ∅:
        x = worklist.pop(); loopBody.add(x)
        for z ∈ pred[x], z ≠ x, not back(z, x):
            z' = lp.find(z)
            if not isAncestor(w, z'): raise Irreducible
            if z' ∉ loopBody ∧ z' ≠ w ∧ z' ∉ worklist: worklist.add(z')
    for z ∈ loopBody: loopParent[z] = w; lp.union(w, z)
```

* `TStage` is one iteration of the header loop, `TStages` the loop over a header order, `tarjanLoops` the program
  (reverse preorder of the real vertices, initial state `tInit`).  The union-find structure is abstract (`find`:
  after the union all members of the merged sets find `w`); the inner worklist loop is the generic `Loop` of
  `LoopMachine` in which *every pop order* is allowed.
* **Agreement.**  If the maintained static program `collapse` accepts (equivalently the input is reducible), every
  run of Tarjan's program accepts, in every pop order, with exactly the maintained forest: representatives,
  loop-parent array and types (`tarjan_agrees_collapse`); and a run exists.  On reducible reachable inputs
  (`ValidInput`, `JReducible`) the loop-parent forest has exactly the natural-loop members and the types are the
  exact static types (`tarjan_forest_agreement`).  Tarjan's `raise` therefore never fires on accepted inputs; the
  converse (every raise is a rejection of `collapse`) is `tstage_raise_rejects`. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF Classical

universe u
variable {V : Type u} [DecidableEq V]

/-- The state of Tarjan's program: union-find representatives (abstract `find`), the loop-parent array
(`none` is the paper's `0`), and the type array. -/
structure TState (V : Type u) where
  find : V → V
  parent : V → Option V
  typ : V → LoopType

/-- The state of the maintained static program, forgetting the stored body lists. -/
@[expose] def tProj (s : CollapseState V) : TState V := ⟨s.owner, s.headers, s.types⟩

/-- `loopParent = 0`, `type = NONHEADER`, `find = id`. -/
@[expose] def tInit : TState V := ⟨id, fun _ => none, fun _ => .nonheader⟩

theorem tProj_initial : tProj (initialState : CollapseState V) = tInit := rfl

/-- A predecessor `z` of `x` that the scan does not skip (`z ≠ x`, not a back edge). -/
@[expose] def tScan (I : CollapseInputs V) (x z : V) : Prop :=
  I.edge z x = true ∧ z ≠ x ∧ staticBack I z x = false

/-- `do_isBackEdge(y, h)`, which also holds for a self-loop. -/
@[expose] def pyBack (I : CollapseInputs V) (y h : V) : Prop := y = h ∨ staticBack I y h = true

/-- `isAncestor(h, k)`. -/
@[expose] def tDesc (I : CollapseInputs V) (h k : V) : Prop := intervalAncestor I.jungle h k = true

/-- The initial worklist: the representatives of the back-edge predecessors of `h`, without `h` itself. -/
@[expose] def tSeeds (I : CollapseInputs V) (s : TState V) (h k : V) : Prop :=
  k ≠ h ∧ ∃ y, I.edge y h = true ∧ pyBack I y h ∧ s.find y = k

/-- `h ∈ worklist` initially: the header is the representative of one of its back-edge predecessors. -/
@[expose] def tSelf (I : CollapseInputs V) (s : TState V) (h : V) : Prop :=
  ∃ y, I.edge y h = true ∧ pyBack I y h ∧ s.find y = h

/-- The state after the iteration for `h`, with `B` the final loop body: the union sets of the body representatives
find `h`, the body representatives get loop parent `h`, and `h` gets its type. -/
@[expose] noncomputable def tNext (I : CollapseInputs V) (s : TState V) (h : V) (B : V → Prop) : TState V where
  find := fun v => if s.find v = h ∨ B (s.find v) then h else s.find v
  parent := fun v => if B v then some h else s.parent v
  typ := fun v => if v = h then
      (if ∃ k, tSeeds I s h k then LoopType.reducible
        else if tSelf I s h then LoopType.self else s.typ h)
    else s.typ v

/-- The initial loop state: worklist = enqueued set = the seeds, nothing recorded. -/
@[expose] def tLoopInit (I : CollapseInputs V) (s : TState V) (h : V) : LS V :=
  ⟨tSeeds I s h, tSeeds I s h, fun _ => False, False⟩

/-- One iteration of the header loop (`r = none`: `raise Irreducible`). -/
@[expose] def TStage (I : CollapseInputs V) (s : TState V) (h : V) (r : Option (TState V)) : Prop :=
  ∃ rr, Loop (tScan I) s.find (tDesc I h) h true (tLoopInit I s h) rr ∧
    r = rr.map (fun L => tNext I s h L.P)

/-- The header loop over a header order. -/
@[expose] def TStages (I : CollapseInputs V) : List V → TState V → Option (TState V) → Prop
  | [], s, r => r = some s
  | h :: rest, s, r => ∃ r1, TStage I s h r1 ∧
      (match r1 with
        | none => r = none
        | some s' => TStages I rest s' r)

/-- **`do_tarjan_loops`**: the header loop over the reverse preorder of the real vertices. -/
@[expose] def tarjanLoops (I : CollapseInputs V) (r : Option (TState V)) : Prop :=
  TStages I (reversePreorder I) tInit r

/-! ### Bridging lemmas -/

theorem tclosure_congr {step1 step2 : V → V → Prop} {sd1 sd2 : V → Prop}
    (hs : ∀ a b, step1 a b ↔ step2 a b) (hd : ∀ a, sd1 a ↔ sd2 a) {k : V} :
    PredClosure step1 sd1 k ↔ PredClosure step2 sd2 k :=
  ⟨closure_mono (fun a b h => (hs a b).mp h) (fun a h => (hd a).mp h),
   closure_mono (fun a b h => (hs a b).mpr h) (fun a h => (hd a).mpr h)⟩

theorem closure_of_empty {step : V → V → Prop} {sd : V → Prop} (empty : ∀ k, ¬ sd k) {v : V}
    (m : PredClosure step sd v) : False := by
  induction m with
  | seed h => exact empty _ h
  | pred _ _ ih => exact ih

/-- The scan of Tarjan's program is the expansion of the static collection. -/
theorem tstep_iff (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) (state : CollapseState V)
    (h k x : V) :
    LStep (tScan I) state.owner h k x ↔ expand (staticCollection I state h) k x = true := by
  rw [static_expansion_iff]
  constructor
  · rintro ⟨hk, z, ⟨e, ne, nb⟩, hf⟩
    refine ⟨hk, z, registered z, e, ne, ?_, hf⟩
    rintro ⟨_, anc⟩
    have := (staticBack_iff I z x).mpr ⟨ne, anc⟩
    rw [nb] at this
    exact Bool.false_ne_true this
  · rintro ⟨hk, z, _, e, ne, nb, hf⟩
    refine ⟨hk, z, ⟨e, ne, ?_⟩, hf⟩
    cases hb : staticBack I z x
    · rfl
    · exact absurd ((staticBack_iff I z x).mp hb) nb

/-- On a fresh header, Tarjan's seeds are the static seeds. -/
theorem tseeds_iff (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) (state : CollapseState V)
    (h : V) (root : state.owner h = h) (freshOwner : ∀ v, state.owner v = h → v = h) (k : V) :
    tSeeds I (tProj state) h k ↔ staticSeeds I state h k = true := by
  rw [staticSeeds_iff]
  constructor
  · rintro ⟨hk, y, e, hb, hf⟩
    rcases hb with hyh | hb
    · rw [hyh] at hf
      exact absurd (root.symm.trans hf) hk.symm
    · obtain ⟨ne, anc⟩ := (staticBack_iff I y h).mp hb
      exact ⟨y, registered y, e, ne, anc, hf⟩
  · rintro ⟨v, _, e, ne, anc, hf⟩
    refine ⟨?_, v, e, Or.inr ((staticBack_iff I v h).mpr ⟨ne, anc⟩), hf⟩
    intro hk
    exact ne (freshOwner v (hf.trans hk))

theorem tself_iff (I : CollapseInputs V) (state : CollapseState V) (h : V) (root : state.owner h = h)
    (freshOwner : ∀ v, state.owner v = h → v = h) :
    tSelf I (tProj state) h ↔ I.edge h h = true := by
  constructor
  · rintro ⟨y, e, _, hf⟩
    have : y = h := freshOwner y hf
    rw [this] at e
    exact e
  · intro e
    exact ⟨h, e, Or.inl rfl, root⟩

/-- The state after a successful seeded iteration is the maintained capture. -/
theorem tNext_capture (I : CollapseInputs V) (state : CollapseState V) (h : V) (body : List V)
    (seeded : ∃ k, tSeeds I (tProj state) h k) {B : V → Prop} (hB : ∀ k, B k ↔ k ∈ body) :
    tNext I (tProj state) h B = tProj (captureBody state h body) := by
  have hB' : B = fun k => k ∈ body := funext (fun k => propext (hB k))
  subst hB'
  have seeded' : ∃ k, tSeeds I (⟨state.owner, state.headers, state.types⟩ : TState V) h k := seeded
  simp only [tNext, tProj, captureBody, TState.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext v
    by_cases c : state.owner v = h ∨ state.owner v ∈ body
    · simp [c]
    · simp [c]
  · funext v
    by_cases c : v ∈ body
    · simp [c]
    · simp [c]
  · funext v
    by_cases c : v = h
    · simp [c, seeded']
    · simp [c]

/-- The state after a seedless iteration is the maintained `markSeedless`. -/
theorem tNext_seedless (I : CollapseInputs V) (state : CollapseState V) (h : V)
    (empty : ∀ k, ¬ tSeeds I (tProj state) h k) (root : state.owner h = h)
    (freshOwner : ∀ v, state.owner v = h → v = h) (untouched : state.types h = .nonheader)
    {B : V → Prop} (hB : ∀ k, ¬ B k) :
    tNext I (tProj state) h B = tProj (markSeedless I state h) := by
  have hB' : B = fun _ => False := funext (fun k => propext ⟨hB k, False.elim⟩)
  subst hB'
  have noseed : ¬ ∃ k, tSeeds I (⟨state.owner, state.headers, state.types⟩ : TState V) h k :=
    fun ⟨k, hk⟩ => empty k hk
  simp only [tNext, tProj, markSeedless, TState.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext v
    by_cases c : state.owner v = h
    · simp [c]
    · simp [c]
  · funext v
    simp
  · funext v
    by_cases c : v = h
    · have si := tself_iff I state h root freshOwner
      by_cases e : I.edge h h = true
      · have t : tSelf I (⟨state.owner, state.headers, state.types⟩ : TState V) h := si.mpr e
        simp [c, noseed, t, e]
      · have t : ¬ tSelf I (⟨state.owner, state.headers, state.types⟩ : TState V) h := fun t => e (si.mp t)
        simp [c, noseed, t, e, untouched]
    · simp [c]

/-! ### One iteration agrees with the maintained step -/

/-- **One iteration of Tarjan's header loop is the maintained collapse step.**  If `collapseStep` accepts, every run
of the iteration (every pop order) accepts with exactly the maintained next state, and a run exists. -/
theorem tStage_sim (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) (processed : List V)
    (state next : CollapseState V) (h : V) (structureInv : StageInvariant I.jungle processed state)
    (types : TypeInvariant processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (executed : collapseStep I state h = some next) :
    (∃ r, TStage I (tProj state) h r) ∧ ∀ r, TStage I (tProj state) h r → r = some (tProj next) := by
  have root := stage_header_root I.jungle processed state structureInv h previous
  have fresh := stage_header_unprocessed I.jungle processed h previous
  have freshOwner := stage_fresh_owner I.jungle processed state structureInv h fresh
  have sdIff := tseeds_iff I registered state h root freshOwner
  have clIff : ∀ k, LClosure (tScan I) state.owner h (tSeeds I (tProj state) h) k ↔
      PredClosure (fun a b => expand (staticCollection I state h) a b = true)
        (fun a => (staticCollection I state h).seeds a = true) k :=
    fun k => tclosure_congr (tstep_iff I registered state h) sdIff
  have inv0 : LInv (tScan I) state.owner h (tSeeds I (tProj state) h) (tLoopInit I (tProj state) h) :=
    linv_init (fun _ => False) False
  by_cases seeded : I.vertices.any (staticSeeds I state h) = true
  · rw [collapseStep, if_pos seeded] at executed
    cases collected : collectValidate (staticCollection I state h) with
    | none => simp [collected] at executed
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at executed
      obtain ⟨_, bodyEq, allowedAll⟩ := (collect_success (staticCollection I state h) registered body).mp collected
      have memBody : ∀ k, k ∈ body ↔ LClosure (tScan I) state.owner h (tSeeds I (tProj state) h) k := by
        intro k
        rw [bodyEq]
        exact (worklist_exact_registered (expand (staticCollection I state h)) I.vertices registered
          (staticCollection I state h).seeds k).trans (clIff k).symm
      have good : LGood (tScan I) state.owner (tDesc I h) h (tSeeds I (tProj state) h) := by
        intro x hx z hz
        have xb : x ∈ body := (memBody x).mpr hx
        have := allowedAll x xb z ((rawCandidate_iff (staticCollection I state h) z x).mpr
          ⟨hz.1, hz.2.1, hz.2.2⟩)
        simpa [staticCollection, tDesc] using this
      have hseeded : ∃ k, tSeeds I (tProj state) h k := by
        obtain ⟨k, _, sk⟩ := List.any_eq_true.mp seeded
        exact ⟨k, (sdIff k).mpr sk⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨L, run⟩ := loop_exists good registered true _ (tLoopInit I (tProj state) h) inv0 (Nat.le_refl _)
        exact ⟨_, some L, run, rfl⟩
      · rintro r ⟨rr, run, hr⟩
        obtain ⟨L, e, hP, _, _⟩ := loop_result good run inv0
        subst e
        rw [hr, ← executed]
        simp only [Option.map_some, Option.some.injEq]
        exact tNext_capture I state h body hseeded (fun k => (hP k).trans (memBody k).symm)
  · rw [collapseStep, if_neg seeded] at executed
    have nextEq : markSeedless I state h = next := Option.some.inj executed
    have empty : ∀ k, ¬ tSeeds I (tProj state) h k := by
      intro k hk
      exact seeded (List.any_eq_true.mpr ⟨k, registered k, (sdIff k).mp hk⟩)
    have good : LGood (tScan I) state.owner (tDesc I h) h (tSeeds I (tProj state) h) := by
      intro x hx
      exact (closure_of_empty empty hx).elim
    refine ⟨?_, ?_⟩
    · obtain ⟨L, run⟩ := loop_exists good registered true _ (tLoopInit I (tProj state) h) inv0 (Nat.le_refl _)
      exact ⟨_, some L, run, rfl⟩
    · rintro r ⟨rr, run, hr⟩
      obtain ⟨L, e, hP, _, _⟩ := loop_result good run inv0
      subst e
      rw [hr, ← nextEq]
      simp only [Option.map_some]
      exact congrArg some (tNext_seedless I state h empty root freshOwner (types.untouched h fresh)
        (fun k hk => closure_of_empty empty ((hP k).mp hk)))

/-! ### The whole program -/

/-- **Tarjan's program simulates the maintained program.**  If `collapseStages` accepts over a header order, every
run of Tarjan's header loop accepts with exactly the maintained final state (forgetting stored bodies), and a run
exists. -/
theorem tStages_sim (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) (order processed : List V)
    (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (types : TypeInvariant processed state) (success : collapseStages I order state = some finalState) :
    (∃ r, TStages I order (tProj state) r) ∧
      ∀ r, TStages I order (tProj state) r → r = some (tProj finalState) := by
  induction order generalizing processed state with
  | nil =>
    have same : state = finalState := Option.some.inj success
    subst same
    exact ⟨⟨_, rfl⟩, fun r hr => hr⟩
  | cons h rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated h List.mem_cons_self
    cases executed : collapseStep I state h with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have nextStructure := collapseStep_invariant I registered processed state next h structureInv previous executed
      have nextMembers := collapseStep_member_invariant I registered processed state next h structureInv members
        previous executed
      have nextTypes := collapseStep_type_invariant I registered processed state next h members types previous
        executed
      have nextSeparated : ∀ v, v ∈ rest → ∀ p, p ∈ h :: processed →
          I.jungle.pre (some v) < I.jungle.pre (some p) := by
        intro v inRest p inPast
        rcases List.mem_cons.mp inPast with atHead | old
        · subst p
          exact sorted.1 v inRest
        · exact separated v (List.mem_cons_of_mem h inRest) p old
      have nextSuccess : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      obtain ⟨stageEx, stageUnique⟩ := tStage_sim I registered processed state next h structureInv types previous
        executed
      obtain ⟨restEx, restUnique⟩ := ih (h :: processed) next sorted.2 nextSeparated nextStructure nextMembers
        nextTypes nextSuccess
      refine ⟨?_, ?_⟩
      · obtain ⟨r1, hr1⟩ := stageEx
        have e1 := stageUnique r1 hr1
        subst e1
        obtain ⟨r, hr⟩ := restEx
        exact ⟨r, _, hr1, hr⟩
      · rintro r ⟨r1, hr1, hr⟩
        have e1 := stageUnique r1 hr1
        subst e1
        exact restUnique r hr

/-- **`tarjan_agrees_collapse`.**  When the maintained static program accepts (the input is reducible), Tarjan's
program accepts in every pop order, and returns exactly the maintained representatives, loop-parent array and types;
and a run exists. -/
theorem tarjan_agrees_collapse (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {finalState : CollapseState V} (success : collapse I = some finalState) :
    (∃ r, tarjanLoops I r) ∧ ∀ r, tarjanLoops I r → r = some (tProj finalState) := by
  have separated : ∀ h, h ∈ reversePreorder I → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h _ p absent
    exact False.elim (List.not_mem_nil absent)
  exact tStages_sim I registered (reversePreorder I) [] initialState finalState
    (reversePreorder_strict I unique) separated (initial_stage_invariant I.jungle) initial_member_invariant
    initial_type_invariant success

/-- The exact static type of `h`, stated through the loop-parent array: `REDUCIBLE` iff some vertex has loop parent
`h`, otherwise `SELF` iff `h` has a self-loop, otherwise `NONHEADER`. -/
theorem collapse_types_by_parent (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {finalState : CollapseState V} (success : collapse I = some finalState) (h : V) :
    finalState.types h = if (∃ v, finalState.headers v = some h) then LoopType.reducible
      else if I.edge h h = true then LoopType.self else LoopType.nonheader := by
  rw [collapse_types_exact I registered unique success h]
  have iff : (finalState.bodies h).isEmpty = true ↔ ¬ ∃ v, finalState.headers v = some h := by
    rw [List.isEmpty_iff]
    constructor
    · intro emp ⟨v, hv⟩
      have := (collapse_direct_members_exact I registered unique success h v).mpr hv
      rw [emp] at this
      exact List.not_mem_nil this
    · intro none
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      exact none ⟨v, (collapse_direct_members_exact I registered unique success h v).mp hv⟩
  by_cases hb : ∃ v, finalState.headers v = some h
  · have : (finalState.bodies h).isEmpty = false :=
      Bool.eq_false_iff.mpr (fun t => iff.mp t hb)
    simp [this, hb]
  · have : (finalState.bodies h).isEmpty = true := iff.mpr hb
    simp [this, hb]

/-- Every run of Tarjan's program returns the maintained state: the set of runs is exactly `{some (tProj final)}`. -/
theorem tarjan_run_iff (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {finalState : CollapseState V} (success : collapse I = some finalState) (r : Option (TState V)) :
    tarjanLoops I r ↔ r = some (tProj finalState) := by
  obtain ⟨ex, un⟩ := tarjan_agrees_collapse I registered unique success
  refine ⟨un r, ?_⟩
  rintro rfl
  obtain ⟨r0, h0⟩ := ex
  have := un r0 h0
  rw [this] at h0
  exact h0

/-- **The forest returned by Tarjan's program on a reducible input.**  On a valid reducible input (the maintained
program accepts, i.e. `JReducible`; by `j_reducible_iff_augmented_hu` this is reducibility of the augmented graph),
every run of Tarjan's program returns one state `s`, and its loop-parent forest has exactly the natural-loop
members and its types are the exact static types. -/
theorem tarjan_forest_agreement (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup) (reducible : JReducible I) :
    ∃ s : TState V, (∀ r, tarjanLoops I r ↔ r = some s) ∧
      (∀ head v, TransitiveMembers s.parent head v ↔ NaturalMembers I head v) ∧
      (∀ h, s.typ h = if (∃ v, s.parent v = some h) then LoopType.reducible
        else if I.edge h h = true then LoopType.self else LoopType.nonheader) := by
  obtain ⟨finalState, success⟩ := reducible
  exact ⟨tProj finalState, tarjan_run_iff I registered unique success,
    fun head v => collapse_members_iff_natural I valid registered unique success head v,
    fun h => collapse_types_by_parent I registered unique success h⟩

/-- **Every `raise` of Tarjan's program is a rejection of the maintained program**: if an iteration raises
`Irreducible`, then `collapseStep` for that header is `none` (the maintained validation rejects). -/
theorem tstage_raise_rejects (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) (processed : List V)
    (state : CollapseState V) (h : V) (structureInv : StageInvariant I.jungle processed state)
    (types : TypeInvariant processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (raised : TStage I (tProj state) h none) : collapseStep I state h = none := by
  cases executed : collapseStep I state h with
  | none => rfl
  | some next =>
    obtain ⟨_, un⟩ := tStage_sim I registered processed state next h structureInv types previous executed
    have := un none raised
    exact absurd this (by simp)

end LNF.Reducible
