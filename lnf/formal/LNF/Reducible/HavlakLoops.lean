module

public import LNF.Reducible.TarjanLoops

@[expose] public section

/-! Havlak's loop procedure as a program, and its agreement with the maintained static forest and with Tarjan's
program (round M06, `red:inline:forest_agreement`, part 2).

`havlak_loops` (`lnf_offline.py`), read as pseudo-code:

```
header[v] = 0, type[v] = NONHEADER, djs = union-find
nonBackPreds[x] = { y ∈ pred[x] | not back(y, x) }
for w in reverse preorder:
    p = ∅
    for v ∈ pred[w] with back(v, w):  if v ≠ w: p.add(djs.find(v))  else: type[w] = SELF
    worklist = copy(p);  if p ≠ ∅: type[w] = REDUCIBLE
    while worklist ≠ ∅:
        x = worklist.pop()
        for y ∈ nonBackPreds[x]:
            y' = djs.find(y)
            if not isAncestor(w, y'):  type[w] = IRREDUCIBLE;  nonBackPreds[w].add(y')
            elif y' ∉ p ∧ y' ≠ w:     p.add(y'); worklist.add(y')
    for x ∈ p: header[x] = w; djs.union(w, x)
```

It is the generic `Loop` of `LoopMachine` with `strict = false` (a non-descendant representative is recorded in
`N`/`irr` instead of raising) over the maintained relation `nonBackPreds`.  Model note: the entries added to
`nonBackPreds[w]` during the iteration for `w` are committed when the iteration ends; they can only be scanned inside
that iteration if `w` itself were popped, which never happens for a fresh header (`w` is never enqueued).

**Agreement** (`havlak_agrees_collapse`): when the maintained static program accepts, every run of Havlak's program
(every pop order) returns the maintained representatives, header array and types, *never takes the irreducible
branch* (`nonBackPreds` is left unchanged and no type is `IRREDUCIBLE`), and a run exists.  With
`tarjan_agrees_collapse` this gives `havlak_tarjan_agree`: on reducible inputs the two procedures return the same
forest, the paper's "coincides with Havlak's forest on reducible inputs". -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF Classical

universe u
variable {V : Type u} [DecidableEq V]

/-- Havlak's types: the three static types and `IRREDUCIBLE`. -/
inductive HType where
  | nonheader | self | reducible | irreducible
  deriving DecidableEq, Repr

def LoopType.toH : LoopType → HType
  | .nonheader => .nonheader
  | .self => .self
  | .reducible => .reducible

@[simp] theorem toH_nonheader : LoopType.nonheader.toH = HType.nonheader := rfl
@[simp] theorem toH_self : LoopType.self.toH = HType.self := rfl
@[simp] theorem toH_reducible : LoopType.reducible.toH = HType.reducible := rfl

/-- The state of Havlak's program: representatives, header array, types, and `nonBackPreds`
(`nbp x y` : `y ∈ nonBackPreds[x]`). -/
structure HState (V : Type u) where
  find : V → V
  parent : V → Option V
  typ : V → HType
  nbp : V → V → Prop

/-- The state of the maintained static program, in Havlak's representation; `nonBackPreds` is the filtered
predecessor relation. -/
def hProj (I : CollapseInputs V) (s : CollapseState V) : HState V :=
  ⟨s.owner, s.headers, fun v => (s.types v).toH, tScan I⟩

def hInit (I : CollapseInputs V) : HState V :=
  ⟨id, fun _ => none, fun _ => .nonheader, tScan I⟩

theorem hProj_initial (I : CollapseInputs V) : hProj I (initialState : CollapseState V) = hInit I := rfl

/-- `p`: the representatives of the proper back-edge predecessors of `h`. -/
def hSeeds (I : CollapseInputs V) (s : HState V) (h k : V) : Prop :=
  ∃ y, I.edge y h = true ∧ staticBack I y h = true ∧ s.find y = k

def hLoopInit (I : CollapseInputs V) (s : HState V) (h : V) : LS V :=
  ⟨hSeeds I s h, hSeeds I s h, fun _ => False, False⟩

/-- The state after the iteration for `h` with final loop state `L`: `P` is the body `p`; the type is
`IRREDUCIBLE` on an irreducible event, else `REDUCIBLE` if `p ≠ ∅`, else `SELF` for a self-loop; the new
`nonBackPreds[h]` entries are committed. -/
noncomputable def hNext (I : CollapseInputs V) (s : HState V) (h : V) (L : LS V) : HState V where
  find := fun v => if s.find v = h ∨ L.P (s.find v) then h else s.find v
  parent := fun v => if L.P v then some h else s.parent v
  typ := fun v => if v = h then
      (if L.irr then HType.irreducible
        else if ∃ k, hSeeds I s h k then HType.reducible
        else if I.edge h h = true then HType.self else s.typ h)
    else s.typ v
  nbp := fun x y => s.nbp x y ∨ (x = h ∧ L.N y)

/-- One iteration of Havlak's header loop. -/
def HStage (I : CollapseInputs V) (s : HState V) (h : V) (r : HState V) : Prop :=
  ∃ L, Loop s.nbp s.find (tDesc I h) h false (hLoopInit I s h) (some L) ∧ r = hNext I s h L

def HStages (I : CollapseInputs V) : List V → HState V → HState V → Prop
  | [], s, r => r = s
  | h :: rest, s, r => ∃ s', HStage I s h s' ∧ HStages I rest s' r

/-- **`havlak_loops`**: the header loop over the reverse preorder of the real vertices. -/
def havlakLoops (I : CollapseInputs V) (r : HState V) : Prop :=
  HStages I (reversePreorder I) (hInit I) r

theorem hseeds_iff (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) (state : CollapseState V)
    (h k : V) : hSeeds I (hProj I state) h k ↔ staticSeeds I state h k = true := by
  rw [staticSeeds_iff]
  constructor
  · rintro ⟨y, e, hb, hf⟩
    obtain ⟨ne, anc⟩ := (staticBack_iff I y h).mp hb
    exact ⟨y, registered y, e, ne, anc, hf⟩
  · rintro ⟨v, _, e, ne, anc, hf⟩
    exact ⟨v, e, (staticBack_iff I v h).mpr ⟨ne, anc⟩, hf⟩

theorem hNext_capture (I : CollapseInputs V) (state : CollapseState V) (h : V) (body : List V)
    (seeded : ∃ k, hSeeds I (hProj I state) h k) {L : LS V} (hP : ∀ k, L.P k ↔ k ∈ body)
    (hN : ∀ k, ¬ L.N k) (hI : ¬ L.irr) :
    hNext I (hProj I state) h L = hProj I (captureBody state h body) := by
  obtain ⟨W, P, N, irr⟩ := L
  have hP' : P = fun k => k ∈ body := funext (fun k => propext (hP k))
  have hN' : N = fun _ => False := funext (fun k => propext ⟨hN k, False.elim⟩)
  have hI' : irr = False := propext ⟨hI, False.elim⟩
  subst hP' hN' hI'
  have seeded' : ∃ k, hSeeds I (⟨state.owner, state.headers, fun v => (state.types v).toH, tScan I⟩ : HState V) h k :=
    seeded
  simp only [hNext, hProj, captureBody, HState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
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
  · funext x
    funext y
    apply propext
    simp

theorem hNext_seedless (I : CollapseInputs V) (state : CollapseState V) (h : V)
    (empty : ∀ k, ¬ hSeeds I (hProj I state) h k) (untouched : state.types h = .nonheader)
    {L : LS V} (hP : ∀ k, ¬ L.P k) (hN : ∀ k, ¬ L.N k) (hI : ¬ L.irr) :
    hNext I (hProj I state) h L = hProj I (markSeedless I state h) := by
  obtain ⟨W, P, N, irr⟩ := L
  have hP' : P = fun _ => False := funext (fun k => propext ⟨hP k, False.elim⟩)
  have hN' : N = fun _ => False := funext (fun k => propext ⟨hN k, False.elim⟩)
  have hI' : irr = False := propext ⟨hI, False.elim⟩
  subst hP' hN' hI'
  have noseed : ¬ ∃ k, hSeeds I (⟨state.owner, state.headers, fun v => (state.types v).toH, tScan I⟩ : HState V) h k :=
    fun ⟨k, hk⟩ => empty k hk
  simp only [hNext, hProj, markSeedless, HState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext v
    by_cases c : state.owner v = h
    · simp [c]
    · simp [c]
  · funext v
    simp
  · funext v
    by_cases c : v = h
    · by_cases e : I.edge h h = true
      · simp [c, noseed, e]
      · simp [c, noseed, e, untouched]
    · simp [c]
  · funext x
    funext y
    apply propext
    simp

/-- **One iteration of Havlak's header loop is the maintained collapse step**, and never takes the irreducible
branch: if `collapseStep` accepts, every run of the iteration ends in the maintained next state, and a run exists. -/
theorem hStage_sim (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) (processed : List V)
    (state next : CollapseState V) (h : V) (structureInv : StageInvariant I.jungle processed state)
    (types : TypeInvariant processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (executed : collapseStep I state h = some next) :
    (∃ r, HStage I (hProj I state) h r) ∧ ∀ r, HStage I (hProj I state) h r → r = hProj I next := by
  have root := stage_header_root I.jungle processed state structureInv h previous
  have fresh := stage_header_unprocessed I.jungle processed h previous
  have sdIff := hseeds_iff I registered state h
  have clIff : ∀ k, LClosure (tScan I) state.owner h (hSeeds I (hProj I state) h) k ↔
      PredClosure (fun a b => expand (staticCollection I state h) a b = true)
        (fun a => (staticCollection I state h).seeds a = true) k :=
    fun k => tclosure_congr (tstep_iff I registered state h) sdIff
  have inv0 : LInv (tScan I) state.owner h (hSeeds I (hProj I state) h) (hLoopInit I (hProj I state) h) :=
    linv_init (fun _ => False) False
  by_cases seeded : I.vertices.any (staticSeeds I state h) = true
  · rw [collapseStep, if_pos seeded] at executed
    cases collected : collectValidate (staticCollection I state h) with
    | none => simp [collected] at executed
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at executed
      obtain ⟨_, bodyEq, allowedAll⟩ := (collect_success (staticCollection I state h) registered body).mp collected
      have memBody : ∀ k, k ∈ body ↔ LClosure (tScan I) state.owner h (hSeeds I (hProj I state) h) k := by
        intro k
        rw [bodyEq]
        exact (worklist_exact_registered (expand (staticCollection I state h)) I.vertices registered
          (staticCollection I state h).seeds k).trans (clIff k).symm
      have good : LGood (tScan I) state.owner (tDesc I h) h (hSeeds I (hProj I state) h) := by
        intro x hx z hz
        have xb : x ∈ body := (memBody x).mpr hx
        have := allowedAll x xb z ((rawCandidate_iff (staticCollection I state h) z x).mpr
          ⟨hz.1, hz.2.1, hz.2.2⟩)
        simpa [staticCollection, tDesc] using this
      have hseeded : ∃ k, hSeeds I (hProj I state) h k := by
        obtain ⟨k, _, sk⟩ := List.any_eq_true.mp seeded
        exact ⟨k, (sdIff k).mpr sk⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨L, run⟩ := loop_exists good registered false _ (hLoopInit I (hProj I state) h) inv0 (Nat.le_refl _)
        exact ⟨_, L, run, rfl⟩
      · rintro r ⟨L, run, hr⟩
        obtain ⟨L', e, hP, hN, hI⟩ := loop_result good run inv0
        have e' : L' = L := Option.some.inj e.symm
        subst e'
        rw [hr, ← executed]
        exact hNext_capture I state h body hseeded (fun k => (hP k).trans (memBody k).symm)
          (fun k hk => (hN k).mp hk) (fun hi => hI.mp hi)
  · rw [collapseStep, if_neg seeded] at executed
    have nextEq : markSeedless I state h = next := Option.some.inj executed
    have empty : ∀ k, ¬ hSeeds I (hProj I state) h k := by
      intro k hk
      exact seeded (List.any_eq_true.mpr ⟨k, registered k, (sdIff k).mp hk⟩)
    have good : LGood (tScan I) state.owner (tDesc I h) h (hSeeds I (hProj I state) h) := by
      intro x hx
      exact (closure_of_empty empty hx).elim
    refine ⟨?_, ?_⟩
    · obtain ⟨L, run⟩ := loop_exists good registered false _ (hLoopInit I (hProj I state) h) inv0 (Nat.le_refl _)
      exact ⟨_, L, run, rfl⟩
    · rintro r ⟨L, run, hr⟩
      obtain ⟨L', e, hP, hN, hI⟩ := loop_result good run inv0
      have e' : L' = L := Option.some.inj e.symm
      subst e'
      rw [hr, ← nextEq]
      exact hNext_seedless I state h empty (types.untouched h fresh)
        (fun k hk => closure_of_empty empty ((hP k).mp hk)) (fun k hk => (hN k).mp hk) (fun hi => hI.mp hi)

/-- **Havlak's program simulates the maintained program** over a header order. -/
theorem hStages_sim (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) (order processed : List V)
    (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (types : TypeInvariant processed state) (success : collapseStages I order state = some finalState) :
    (∃ r, HStages I order (hProj I state) r) ∧
      ∀ r, HStages I order (hProj I state) r → r = hProj I finalState := by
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
      obtain ⟨stageEx, stageUnique⟩ := hStage_sim I registered processed state next h structureInv types previous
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

/-- **`havlak_agrees_collapse`.**  When the maintained static program accepts (the input is reducible), Havlak's
program, in every pop order, returns exactly the maintained representatives, header array and types (translated to
Havlak's type set), with `nonBackPreds` unchanged — the irreducible branch is never taken; and a run exists. -/
theorem havlak_agrees_collapse (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {finalState : CollapseState V} (success : collapse I = some finalState) :
    (∃ r, havlakLoops I r) ∧ ∀ r, havlakLoops I r → r = hProj I finalState := by
  have separated : ∀ h, h ∈ reversePreorder I → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h _ p absent
    exact False.elim (List.not_mem_nil absent)
  exact hStages_sim I registered (reversePreorder I) [] initialState finalState
    (reversePreorder_strict I unique) separated (initial_stage_invariant I.jungle) initial_member_invariant
    initial_type_invariant success

/-- **Tarjan and Havlak return the same forest on reducible inputs.**  On a valid reducible input every run of
Tarjan's program returns a state `s` and every run of Havlak's returns a state `r` with the same representatives,
the same loop-parent (header) array, and types related by `toH`; no vertex is `IRREDUCIBLE` and `nonBackPreds` is the
original relation. -/
theorem havlak_tarjan_agree (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (reducible : JReducible I) :
    ∃ (s : TState V) (r : HState V), (∀ q, tarjanLoops I q ↔ q = some s) ∧ (∀ q, havlakLoops I q ↔ q = r) ∧
      r.find = s.find ∧ r.parent = s.parent ∧ (∀ v, r.typ v = (s.typ v).toH) ∧
      (∀ v, r.typ v ≠ HType.irreducible) ∧ r.nbp = tScan I := by
  obtain ⟨finalState, success⟩ := reducible
  obtain ⟨tex, tun⟩ := tarjan_agrees_collapse I registered unique success
  obtain ⟨hex, hun⟩ := havlak_agrees_collapse I registered unique success
  refine ⟨tProj finalState, hProj I finalState, fun q => ⟨tun q, ?_⟩, fun q => ⟨hun q, ?_⟩,
    rfl, rfl, fun v => rfl, ?_, rfl⟩
  · rintro rfl
    obtain ⟨r0, h0⟩ := tex
    have := tun r0 h0
    rw [this] at h0
    exact h0
  · rintro rfl
    obtain ⟨r0, h0⟩ := hex
    have := hun r0 h0
    rw [this] at h0
    exact h0
  · intro v
    show (finalState.types v).toH ≠ HType.irreducible
    cases finalState.types v <;> simp [LoopType.toH]

end LNF.Reducible
