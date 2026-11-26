module
public import Std

@[expose] public section


/-! Finite, chronological label comparison and the directed four-point law.
Vertices are indexed by positions in the proposed order. The adjacency
function is arbitrary, so the statements allow directed arcs and loops.
Root-firstness and exact reachable-set coverage are separate obligations.
-/
namespace DynamicLexBFS.Order

/-- Compare the first n bits, with position zero most significant. -/
def better : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0, _, _ => false
  | n + 1, A, B =>
      if A 0 == B 0 then better n (fun i => A (i+1)) (fun i => B (i+1))
      else A 0

/-- Every bit favouring A has an earlier bit favouring B. -/
def Protected (n : Nat) (A B : Nat → Bool) : Prop :=
  ∀ c, c < n → A c = true → B c = false →
    ∃ d, d < c ∧ B d = true ∧ A d = false

theorem equal_head_protected (n : Nat) (A B : Nat → Bool) (h : A 0 = B 0) :
    Protected (n+1) A B ↔ Protected n (fun i => A (i+1)) (fun i => B (i+1)) := by
  constructor
  · intro hp c hc ha hb
    obtain ⟨d, hd, hdb, hda⟩ := hp (c+1) (by omega) ha hb
    have hn : d ≠ 0 := by intro hz; subst d; simp_all
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact ⟨k, by omega, hdb, hda⟩
  · intro hp c hc ha hb
    have hn : c ≠ 0 := by intro hz; subst c; simp_all
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨d, hd, hdb, hda⟩ := hp k (by omega) ha hb
    exact ⟨d+1, by omega, hdb, hda⟩

theorem not_better_iff_protected (n : Nat) (A B : Nat → Bool) :
    better n A B = false ↔ Protected n A B := by
  induction n generalizing A B with
  | zero => simp [better, Protected]
  | succ n ih =>
    cases ha : A 0 <;> cases hb : B 0
    · simpa [better, ha, hb] using
        (ih (fun i => A (i+1)) (fun i => B (i+1))).trans
          (equal_head_protected n A B (by simp [ha, hb])).symm
    · have hp : Protected (n+1) A B := by
        intro c _ hac _
        refine ⟨0, ?_, hb, ha⟩
        have hn : c ≠ 0 := by intro hz; subst c; simp_all
        omega
      simp [better, ha, hb, hp]
    · have hn : ¬ Protected (n+1) A B := by
        intro h
        obtain ⟨d, hd, _, _⟩ := h 0 (by omega) ha hb
        omega
      simp [better, ha, hb, hn]
    · simpa [better, ha, hb] using
        (ih (fun i => A (i+1)) (fun i => B (i+1))).trans
          (equal_head_protected n A B (by simp [ha, hb])).symm

/-- The selected position b has maximal chronological label among later a. -/
def LabelValid (E : Nat → Nat → Bool) (n : Nat) : Prop :=
  ∀ b a, b < a → a < n →
    better b (fun c => E c a) (fun c => E c b) = false

def FourPoint (E : Nat → Nat → Bool) (n : Nat) : Prop :=
  ∀ a b c, c < b → b < a → a < n → E c a = true → E c b = false →
    ∃ d, d < c ∧ E d b = true ∧ E d a = false

/-- The comparison part of manuscript thm:replay, for every finite size. -/
theorem label_valid_iff_four_point (E : Nat → Nat → Bool) (n : Nat) :
    LabelValid E n ↔ FourPoint E n := by
  constructor
  · intro h a b c hcb hba han hca hcb'
    exact (not_better_iff_protected b _ _).mp (h b a hba han) c hcb hca hcb'
  · intro h b a hba han
    apply (not_better_iff_protected b _ _).mpr
    exact fun c hcb hca hcb' => h a b c hcb hba han hca hcb'

end DynamicLexBFS.Order
