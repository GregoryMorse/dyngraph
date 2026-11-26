module

public import LNF.Irreducible.Kappa

public section

/-! The guarded worklist loop of the insertion dispatch (`lem:kappa`, termination and the claim
bound).  `emit v` is the list of keys a pop of `v` pushes (static during a level by
`lem:kappa`(ii)-(iii)).  A popped vertex that is already claimed is skipped; otherwise it is
claimed and its keys are pushed.  The claimed set of any terminal run is the least set containing
the seeds and closed under `emit`, claims are distinct, and a terminal run exists whenever the key
universe is finite. -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- Least set containing the seeds and closed under `emit`. -/
inductive Lfp (seeds : List Nat) (emit : Nat → List Nat) : Nat → Prop
  | seed {v : Nat} : v ∈ seeds → Lfp seeds emit v
  | next {v w : Nat} : Lfp seeds emit v → w ∈ emit v → Lfp seeds emit w

/-- Growing the seed list only grows the closure. -/
theorem Lfp.mono {seeds seeds' : List Nat} {emit : Nat → List Nat}
    (sub : ∀ v ∈ seeds, v ∈ seeds') {v : Nat} (h : Lfp seeds emit v) : Lfp seeds' emit v := by
  induction h with
  | seed mem => exact Lfp.seed (sub _ mem)
  | next _ mem ih => exact Lfp.next ih mem

/-- **Redundant extra seeds never change the closure.** If every extra seed is already in the
closure of the original seeds, seeding with both together gives the same closure as seeding with
the original seeds alone. This is exactly what justifies using a bigger, more convenient seed
list (such as `loopPreds`) in place of a single seed whenever its extra elements are already
reachable from that one seed. -/
theorem Lfp.seeds_redundant {seeds extra : List Nat} {emit : Nat → List Nat}
    (sub : ∀ t ∈ extra, Lfp seeds emit t) {v : Nat} :
    Lfp (seeds ++ extra) emit v ↔ Lfp seeds emit v := by
  constructor
  · intro h
    induction h with
    | seed mem =>
      rcases List.mem_append.mp mem with hs | he
      · exact Lfp.seed hs
      · exact sub _ he
    | next _ mem ih => exact Lfp.next ih mem
  · exact Lfp.mono (fun v mem => List.mem_append.mpr (Or.inl mem))

/-- **Two seed lists give the same closure whenever each is already inside the other's.** This
is the general form behind `Lfp.seeds_redundant`, used directly when neither seed list is
literally a sublist of the other (e.g. comparing an idealized singleton seed against the real
dispatch's `loopPreds`, which already contains that singleton as its own head). -/
theorem Lfp.seeds_equiv {seeds1 seeds2 : List Nat} {emit : Nat → List Nat}
    (h1 : ∀ t ∈ seeds2, Lfp seeds1 emit t) (h2 : ∀ t ∈ seeds1, Lfp seeds2 emit t) {z : Nat} :
    Lfp seeds1 emit z ↔ Lfp seeds2 emit z := by
  constructor
  · intro hz
    induction hz with
    | seed mem => exact h2 _ mem
    | next _ mem ih => exact Lfp.next ih mem
  · intro hz
    induction hz with
    | seed mem => exact h1 _ mem
    | next _ mem ih => exact Lfp.next ih mem

/-- One iteration of the loop on `(worklist, claimed)`. -/
inductive LoopStep (emit : Nat → List Nat) : List Nat × List Nat → List Nat × List Nat → Prop
  | skip {v : Nat} {ws cl : List Nat} : v ∈ cl → LoopStep emit (v :: ws, cl) (ws, cl)
  | claim {v : Nat} {ws cl : List Nat} : v ∉ cl →
      LoopStep emit (v :: ws, cl) (emit v ++ ws, v :: cl)

/-- Iterated loop steps. -/
inductive Run (emit : Nat → List Nat) : List Nat × List Nat → List Nat × List Nat → Prop
  | refl (s : List Nat × List Nat) : Run emit s s
  | head {s t u : List Nat × List Nat} : LoopStep emit s t → Run emit t u → Run emit s u

section
variable {seeds : List Nat} {emit : Nat → List Nat}

/-- Loop invariant. -/
structure LoopInv (seeds : List Nat) (emit : Nat → List Nat) (ws cl : List Nat) : Prop where
  clL : ∀ v ∈ cl, Lfp seeds emit v
  wsL : ∀ v ∈ ws, Lfp seeds emit v
  closed : ∀ v ∈ cl, ∀ w ∈ emit v, w ∈ cl ∨ w ∈ ws
  seeded : ∀ s ∈ seeds, s ∈ cl ∨ s ∈ ws
  nodup : cl.Nodup

theorem LoopInv.init : LoopInv seeds emit seeds [] :=
  ⟨by simp, fun v hv => Lfp.seed hv, by simp, fun s hs => Or.inr hs, List.nodup_nil⟩

theorem LoopInv.step {ws cl ws' cl' : List Nat} (I : LoopInv seeds emit ws cl)
    (s : LoopStep emit (ws, cl) (ws', cl')) : LoopInv seeds emit ws' cl' := by
  cases s with
  | @skip v ws0 cl0 hv =>
    refine ⟨I.clL, fun w hw => I.wsL w (List.mem_cons_of_mem _ hw), ?_, ?_, I.nodup⟩
    · intro a ha b hb
      rcases I.closed a ha b hb with c | c
      · exact Or.inl c
      · rcases List.mem_cons.mp c with e | c
        · rw [e]; exact Or.inl hv
        · exact Or.inr c
    · intro a ha
      rcases I.seeded a ha with c | c
      · exact Or.inl c
      · rcases List.mem_cons.mp c with e | c
        · rw [e]; exact Or.inl hv
        · exact Or.inr c
  | @claim v ws0 cl0 hv =>
    have vL : Lfp seeds emit v := I.wsL v (List.mem_cons_self ..)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with e | c
      · rw [e]; exact vL
      · exact I.clL a c
    · intro a ha
      rcases List.mem_append.mp ha with c | c
      · exact Lfp.next vL c
      · exact I.wsL a (List.mem_cons_of_mem _ c)
    · intro a ha b hb
      rcases List.mem_cons.mp ha with e | c
      · rw [e] at hb
        exact Or.inr (List.mem_append_left _ hb)
      · rcases I.closed a c b hb with d | d
        · exact Or.inl (List.mem_cons_of_mem _ d)
        · rcases List.mem_cons.mp d with e | d
          · rw [e]; exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr (List.mem_append_right _ d)
    · intro a ha
      rcases I.seeded a ha with c | c
      · exact Or.inl (List.mem_cons_of_mem _ c)
      · rcases List.mem_cons.mp c with e | c
        · rw [e]; exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr (List.mem_append_right _ c)
    · exact List.nodup_cons.mpr ⟨hv, I.nodup⟩

theorem LoopInv.run {ws cl ws' cl' : List Nat} (I : LoopInv seeds emit ws cl)
    (r : Run emit (ws, cl) (ws', cl')) : LoopInv seeds emit ws' cl' := by
  generalize hs : (ws, cl) = s at r
  generalize ht : (ws', cl') = t at r
  induction r generalizing ws cl with
  | refl _ => cases hs; cases ht; exact I
  | head st _ ih => cases hs; exact ih (I.step st) rfl ht

/-- At a terminal state the claimed set is the least closed set. -/
theorem LoopInv.terminal {cl : List Nat} (I : LoopInv seeds emit [] cl) :
    ∀ v, v ∈ cl ↔ Lfp seeds emit v := by
  intro v
  refine ⟨I.clL v, fun l => ?_⟩
  induction l with
  | seed hs => rcases I.seeded _ hs with c | c; exact c; simp at c
  | next _ hw ih =>
    rcases I.closed _ ih _ hw with c | c
    · exact c
    · simp at c

end

/-- Unclaimed members of a key universe (with multiplicity). -/
@[expose] def pending (cl : List Nat) : List Nat → Nat
  | [] => 0
  | a :: U => (if a ∈ cl then 0 else 1) + pending cl U

theorem pending_le (cl : List Nat) (v : Nat) (U : List Nat) :
    pending (v :: cl) U ≤ pending cl U := by
  induction U with
  | nil => simp [pending]
  | cons a U ih =>
    simp only [pending, List.mem_cons]
    by_cases h1 : a ∈ cl <;> by_cases h2 : a = v <;> simp [h1, h2] <;> omega

theorem pending_lt (cl : List Nat) {v : Nat} (U : List Nat) (hU : v ∈ U) (hc : v ∉ cl) :
    pending (v :: cl) U < pending cl U := by
  induction U with
  | nil => simp at hU
  | cons a U ih =>
    by_cases ha : a = v
    · subst ha
      have := pending_le cl a U
      simp only [pending, List.mem_cons, true_or, if_true, hc, if_false]
      omega
    · have hU' : v ∈ U := by
        rcases List.mem_cons.mp hU with e | h
        · exact absurd e.symm ha
        · exact h
      have := ih hU'
      simp only [pending, List.mem_cons, ha, false_or]
      by_cases h1 : a ∈ cl <;> simp [h1] <;> omega

/-- A terminal run exists when every pushed key lies in the finite universe `U`. -/
theorem loop_terminates {U : List Nat} {emit : Nat → List Nat}
    (closedU : ∀ v, ∀ w ∈ emit v, w ∈ U) :
    ∀ k ws cl, pending cl U = k → (∀ v ∈ ws, v ∈ U) →
      ∃ cl', Run emit (ws, cl) ([], cl') := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro ws
    induction ws with
    | nil => intro cl _ _; exact ⟨cl, Run.refl _⟩
    | cons v ws ihw =>
      intro cl hk hU
      by_cases hv : v ∈ cl
      · obtain ⟨cl', r⟩ := ihw cl hk (fun w hw => hU w (List.mem_cons_of_mem _ hw))
        exact ⟨cl', Run.head (LoopStep.skip hv) r⟩
      · have lt := pending_lt cl U (hU v (List.mem_cons_self ..)) hv
        obtain ⟨cl', r⟩ := ih _ (hk ▸ lt) (emit v ++ ws) (v :: cl) rfl (by
          intro w hw
          rcases List.mem_append.mp hw with c | c
          · exact closedU v w c
          · exact hU w (List.mem_cons_of_mem _ c))
        exact ⟨cl', Run.head (LoopStep.claim hv) r⟩

/-- The guarded loop terminates from the seeds and commits exactly the least closed set, each
vertex claimed once. -/
theorem loop_exact {U seeds : List Nat} {emit : Nat → List Nat}
    (closedU : ∀ v, ∀ w ∈ emit v, w ∈ U) (seedsU : ∀ s ∈ seeds, s ∈ U) :
    ∃ cl, Run emit (seeds, []) ([], cl) ∧ cl.Nodup ∧ (∀ v, v ∈ cl ↔ Lfp seeds emit v) := by
  obtain ⟨cl, r⟩ := loop_terminates closedU _ seeds [] rfl seedsU
  have I := (LoopInv.init (seeds := seeds) (emit := emit)).run r
  exact ⟨cl, r, I.nodup, I.terminal⟩

/-- Cross-level disjointness: a vertex claimed at `head` is never a stop point at a level whose
head is not below `head`... precisely, at any `head'` that `head` is not an ancestor of. -/
theorem claimed_not_stop (anc : Nat → Nat → Bool) {head head' v : Nat} (M : Nat → Option Nat)
    (claimed : M v = some head) (na : anc head head' = false) : ¬ StopAt anc head' M v := by
  intro s
  have := s head claimed
  rw [na] at this
  cases this

end LNF.Irreducible
