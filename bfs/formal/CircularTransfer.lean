import CircularFamily

/-! Two legal orders of moving a represented occurrence between distinct
owners, with a fresh target handle. Allocation of that handle and the
vertex-to-handle index are separate from these pointer programs. -/
namespace DynamicLexBFS.CircularTransfer
open CircularFamily
variable {ρ κ : Type} [DecidableEq ρ] [DecidableEq κ]

def appendErase (state : State ρ κ) (source target : ρ) (old fresh : κ) : State ρ κ × Nat :=
  let added := append state target fresh
  let removed := erase added.1 source old
  (removed.1,added.2+removed.2+1)

def eraseAppend (state : State ρ κ) (source target : ρ) (old fresh : κ) : State ρ κ × Nat :=
  let removed := erase state source old
  let added := append removed.1 target fresh
  (added.1,removed.2+added.2+1)

theorem append_erase_correct_cost (state : State ρ κ) (rows : ρ → List κ)
    (source target : ρ) (old fresh : κ) (pre post : List κ)
    (hm : Model state rows) (hst : source ≠ target)
    (hr : rows source = pre ++ old :: post) (hf : ∀ q, fresh ∉ rows q) :
    Model (appendErase state source target old fresh).1
      (replace (replace rows target (rows target ++ [fresh])) source (pre ++ post)) ∧
      ((appendErase state source target old fresh).1.heap.next old = none ∧
        (appendErase state source target old fresh).1.heap.prev old = none) ∧
      (appendErase state source target old fresh).2 ≤ 20 := by
  have ha := append_correct_cost state rows target fresh hm hf
  have hsource : replace rows target (rows target ++ [fresh]) source = pre ++ old :: post := by
    simpa only [replace,ite_eq_right hst] using hr
  have he := erase_correct_cost (append state target fresh).1
    (replace rows target (rows target ++ [fresh])) source old pre post ha.1 hsource
  refine ⟨he.1,he.2.1,?_⟩
  change (append state target fresh).2+(erase (append state target fresh).1 source old).2+1 ≤ 20
  have hb := ha.2
  have hc := he.2.2
  omega

theorem erase_append_correct_cost (state : State ρ κ) (rows : ρ → List κ)
    (source target : ρ) (old fresh : κ) (pre post : List κ)
    (hm : Model state rows) (hst : source ≠ target)
    (hr : rows source = pre ++ old :: post) (hf : ∀ q, fresh ∉ rows q) :
    Model (eraseAppend state source target old fresh).1
      (replace (replace rows source (pre ++ post)) target (rows target ++ [fresh])) ∧
      ((eraseAppend state source target old fresh).1.heap.next old = none ∧
        (eraseAppend state source target old fresh).1.heap.prev old = none) ∧
      (eraseAppend state source target old fresh).2 ≤ 20 := by
  have he := erase_correct_cost state rows source old pre post hm hr
  have hsmall : ∀ q a, a ∈ replace rows source (pre ++ post) q → a ∈ rows q := by
    intro q a ha
    by_cases hq : q = source
    · subst q
      have hav : a ∈ pre ++ post := by simpa only [replace,ite_true] using ha
      rw [hr]
      rcases List.mem_append.mp hav with hp | hp
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ (List.mem_cons_of_mem old hp)
    · simpa only [replace,ite_eq_right hq] using ha
  have ha := append_correct_cost (erase state source old).1 (replace rows source (pre ++ post)) target fresh he.1
    (fun q hmem => hf q (hsmall q fresh hmem))
  have htarget : replace rows source (pre ++ post) target = rows target := by
    simp only [replace,ite_eq_right (Ne.symm hst)]
  have hold : old ∈ rows source := by rw [hr]; simp
  have hne : old ≠ fresh := fun heq => hf source (heq ▸ hold)
  have ht := CircularFrame.append_untouched (view (erase state source old).1 target)
    (replace rows source (pre ++ post) target) fresh old (he.1.lists target)
    (removed_absent state rows source old pre post hm hr target) hne
  refine ⟨?_,?_,?_⟩
  · change Model (append (erase state source old).1 target fresh).1 _
    simpa only [htarget] using ha.1
  · exact ⟨ht.1.trans he.2.1.1,ht.2.trans he.2.1.2⟩
  · change (erase state source old).2+(append (erase state source old).1 target fresh).2+1 ≤ 20
    have hb := he.2.2
    have hc := ha.2
    omega

end DynamicLexBFS.CircularTransfer
