module
public import CellwiseReplay

@[expose] public section


/-! Reachability tests scan incoming neighbors and read an indexed seen
store. The selected charge counts a lookup/loop unit per predecessor;
no scan of the retained prefix is executed. -/
namespace DynamicLexBFS.IndexedReach
variable {α : Type} [DecidableEq α]

def Seen (store : α → Bool) (seen : List α) := ∀ v, store v = true ↔ v ∈ seen

def mark (store : α → Bool) (v : α) : α → Bool := fun w => if w = v then true else store w

theorem mark_seen (store : α → Bool) (seen : List α) (v : α) (hs : Seen store seen) :
    Seen (mark store v) (seen ++ [v]) := by
  intro w
  by_cases hw : w = v <;> simp [mark,hw,hs w]

def scan (store : α → Bool) : List α → Bool × Nat
  | [] => (false,0)
  | p :: ps => if store p then (true,2) else
      let rest := scan store ps
      (rest.1,rest.2+2)

omit [DecidableEq α] in
theorem scan_correct_cost (store : α → Bool) (ps : List α) :
    ((scan store ps).1 = true ↔ ∃ p ∈ ps, store p = true) ∧
      (scan store ps).2 ≤ 2 * ps.length := by
  induction ps with
  | nil => simp [scan]
  | cons p ps ih =>
    cases he : store p with
    | true =>
      constructor
      · simp [scan,he]
      · simp only [scan,he,ite_true,List.length_cons]
        omega
    | false =>
      refine ⟨?_,?_⟩
      · simpa [scan,he] using ih.1
      · simp only [scan,he,Bool.false_eq_true,ite_false,List.length_cons]
        have h := ih.2
        omega

def test (pred : α → List α) (r : α) (store : α → Bool) (v : α) : Bool × Nat :=
  if v = r then (true,1) else
    let result := scan store (pred v)
    (result.1,result.2+2)

theorem test_correct_cost (E : α → α → Bool) (pred : α → List α) (r : α)
    (store : α → Bool) (seen : List α) (v : α)
    (hp : ∀ p, p ∈ pred v ↔ E p v = true) (hs : Seen store seen) :
    ((test pred r store v).1 = true ↔ Execution.Reached E r seen v) ∧
      (test pred r store v).2 ≤ 2 * (pred v).length + 2 := by
  by_cases hv : v = r
  · simp [test,hv,Execution.Reached]
  · have hc := scan_correct_cost store (pred v)
    refine ⟨?_,?_⟩
    · have he : (test pred r store v).1 = (scan store (pred v)).1 := by simp [test,hv]
      rw [he,hc.1]
      constructor
      · rintro ⟨p,hp',hs'⟩
        exact Or.inr ⟨p,(hs p).mp hs',(hp p).mp hp'⟩
      · rintro (hr | ⟨p,hs',hp'⟩)
        · exact False.elim (hv hr)
        · exact ⟨p,(hp p).mpr hp',(hs p).mpr hs'⟩
    · simp only [test,ite_eq_right hv]
      have h := hc.2
      omega

end DynamicLexBFS.IndexedReach
