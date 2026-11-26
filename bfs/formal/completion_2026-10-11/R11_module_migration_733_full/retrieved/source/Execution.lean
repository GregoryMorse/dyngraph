module
public import Dynamic
public import Partition

@[expose] public section


/-! Legal front selections on the functional recorded tree. This connects
the history equivalence to executable replay validity and proves validity
of the common prefix through the changed arc's tail. Completion/auxiliary
maps of the Python implementation are not assumed to have been verified.
-/
namespace DynamicLexBFS.Execution
open History
variable {α : Type} [DecidableEq α]

def Reached (E : α → α → Bool) (root : α) (seen : List α) (v : α) : Prop :=
  v = root ∨ ∃ p, p ∈ seen ∧ E p v = true

def Valid (E : α → α → Bool) (root : α) : List α → Nat → List α → Tree α → Prop
  | _, _, [], _ => True
  | seen, t, v :: vs, h => Partition.Front v (fringe h) ∧ Reached E root seen v ∧
      Valid E root (seen ++ [v]) (t+1) vs (step E v t h)

omit [DecidableEq α] in
theorem equivalent_empty_fringe {h h' : Tree α} (he : Equiv h h') : fringe h = [] ↔ fringe h' = [] := by
  induction he with
  | @cell C D hp =>
    have hi := perm_nil_iff hp
    by_cases hc : C = []
    · have hd := hi.mp hc; simp [fringe, hc, hd]
    · have hd : D ≠ [] := fun hh => hc (hi.mpr hh); simp [fringe, hc, hd]
  | done _ _ => rfl
  | branch _ _ ihl ihr => simp only [fringe, List.append_eq_nil_iff, ihl, ihr]

omit [DecidableEq α] in
theorem equivalent_front (v : α) {h h' : Tree α} (he : Equiv h h') :
    Partition.Front v (fringe h) ↔ Partition.Front v (fringe h') := by
  induction he with
  | cell hp =>
    change Partition.Front v (Partition.nonempty _) ↔ Partition.Front v (Partition.nonempty _)
    simpa only [Partition.front_nonempty] using hp.mem_iff (a := v)
  | done _ _ => rfl
  | branch hl _ ihl ihr =>
    simp only [fringe, Partition.front_append, ihl, ihr, equivalent_empty_fringe hl]

/-- Every legal sequence remains legal across full history equivalence. -/
theorem valid_equiv (E : α → α → Bool) (root : α) (seen : List α) (t : Nat)
    (vs : List α) {h h' : Tree α} (he : Equiv h h') :
    Valid E root seen t vs h ↔ Valid E root seen t vs h' := by
  induction vs generalizing seen t h h' with
  | nil => rfl
  | cons v vs ih =>
    have hs := refine_equiv v t (E v) (pop_equiv v t he)
    change Equiv (step E v t h) (step E v t h') at hs
    simp only [Valid, equivalent_front v he, ih (seen ++ [v]) (t+1) hs]

theorem reached_before_tail (ins : Bool) (E : α → α → Bool) (root x y v : α)
    (seen : List α) (hx : x ∉ seen) :
    Reached E root seen v ↔ Reached (Dynamic.update ins E x y) root seen v := by
  have hs : ∀ p ∈ seen, Dynamic.update ins E x y p = E p := by
    intro p hp
    exact Dynamic.unchanged_tail ins E x y p (fun he => hx (he ▸ hp))
  constructor <;> intro h <;> rcases h with hr | ⟨p, hp, he⟩
  · exact Or.inl hr
  · exact Or.inr ⟨p, hp, by simpa only [hs p hp] using he⟩
  · exact Or.inl hr
  · exact Or.inr ⟨p, hp, by simpa only [hs p hp] using he⟩

/-- Includes the selection of x itself, before its changed refinement. -/
theorem valid_through_tail (ins : Bool) (E : α → α → Bool) (root x y : α)
    (pre seen : List α) (t : Nat) (h : Tree α) (hx : x ∉ pre) (hs : x ∉ seen)
    (hv : Valid E root seen t (pre ++ [x]) h) :
    Valid (Dynamic.update ins E x y) root seen t (pre ++ [x]) h := by
  induction pre generalizing seen t h with
  | nil =>
    exact ⟨hv.1, (reached_before_tail ins E root x y x seen hs).mp hv.2.1, True.intro⟩
  | cons p ps ih =>
    have hpx : p ≠ x := by intro he; subst p; exact hx (by simp)
    have hps : x ∉ ps := fun hm => hx (by simp [hm])
    have hseen : x ∉ seen ++ [p] := by simp [hs, Ne.symm hpx]
    have hstep : step E p t h = step (Dynamic.update ins E x y) p t h := by
      simp only [step, Dynamic.unchanged_tail ins E x y p hpx]
    refine ⟨hv.1, (reached_before_tail ins E root x y p seen hs).mp hv.2.1, ?_⟩
    rw [← hstep]
    exact ih (seen ++ [p]) (t+1) _ hps hseen hv.2.2

/-- Recover and correct a completed cached history before choosing any new
suffix. Its allowed continuations coincide with a fresh corrected boundary. -/
theorem repaired_boundary_validity (ins : Bool) (E : α → α → Bool) (root x y : α)
    (T t : Nat) (ht : T < t) (base : Tree α) (hb : Bounded T base)
    (hn : (vertices base).Nodup) (ha : E x y = !ins)
    (seen oldSuffix newSuffix : List α) :
    Valid (Dynamic.update ins E x y) root seen (t+1) newSuffix
      (Dynamic.amend ins x y t (cut t (run E (t+1) oldSuffix (step E x t base)))) ↔
    Valid (Dynamic.update ins E x y) root seen (t+1) newSuffix
      (step (Dynamic.update ins E x y) x t base) := by
  have hbounded := step_bounded t t (Nat.le_refl t) E x base (bounded_mono T t (by omega) base hb)
  have hcut := recover_prefix t E oldSuffix (step E x t base) hbounded
  have he := (Dynamic.amend_equiv ins x y t hcut).trans
    (Dynamic.corrected_step ins E x y T t ht base hb hn ha)
  exact valid_equiv _ _ _ _ _ he

end DynamicLexBFS.Execution
