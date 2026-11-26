module

public import SccReach.Basic.VSet

/-! X11: finite sums over `Fin n` and the counting lemma (pigeonhole) used by the amortized analysis of union-find.

`sumF f` is the sum of `f` over `Fin n`; `cntF S` the number of vertices satisfying `S`. The lemmas: pointwise monotonicity and
additivity of `sumF`, the sum of a single-point function (`sumF_single`), the split of a count along a partition
(`cntF_split`), and `cntF_le_of_inj`: a predicate on which an injective tag with values below `K` is defined holds on at most `K`
vertices. -/

namespace SccReach

public section

open Classical

namespace Amort

variable {n : Nat}

/-- The sum of `f` over `Fin n`. -/
@[expose] noncomputable def sumF (f : Fin n → Nat) : Nat := ((List.finRange n).map f).sum

/-- The number of vertices satisfying `S`. -/
@[expose] noncomputable def cntF (S : Fin n → Prop) : Nat := sumF fun w => if S w then 1 else 0

theorem lsum_le {α : Type} (U : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) : (U.map f).sum ≤ (U.map g).sum := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons a U ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a) ih

theorem lsum_add {α : Type} (U : List α) (f g : α → Nat) :
    (U.map fun x => f x + g x).sum = (U.map f).sum + (U.map g).sum := by
  induction U with
  | nil => simp
  | cons a U ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    omega

theorem lsum_zero {α : Type} (U : List α) (f : α → Nat) (h : ∀ x, x ∈ U → f x = 0) : (U.map f).sum = 0 := by
  induction U with
  | nil => simp
  | cons a U ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem lsum_single {α : Type} [DecidableEq α] (U : List α) (hU : U.Nodup) (a : α) (ha : a ∈ U) (c : Nat) :
    (U.map fun x => if x = a then c else 0).sum = c := by
  induction U with
  | nil => exact absurd ha (by simp)
  | cons b U ih =>
    simp only [List.map_cons, List.sum_cons]
    have hnd : b ∉ U ∧ U.Nodup := List.nodup_cons.1 hU
    by_cases hb : b = a
    · subst hb
      have : (U.map fun x => if x = b then c else 0).sum = 0 := by
        apply lsum_zero
        intro x hx
        have : x ≠ b := fun e => hnd.1 (e ▸ hx)
        simp [this]
      simp [this]
    · have ha' : a ∈ U := by
        rcases List.mem_cons.1 ha with h | h
        · exact absurd h.symm hb
        · exact h
      simp [hb, ih hnd.2 ha']

theorem lsum_ind_filter {α : Type} (U : List α) (S : α → Prop) :
    (U.map fun x => if S x then 1 else 0).sum = (U.filter fun x => decide (S x)).length := by
  induction U with
  | nil => simp
  | cons a U ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases h : S a
    · simp [h, List.filter_cons, ih]
      omega
    · simp [h, List.filter_cons, ih]

theorem sumF_le {f g : Fin n → Nat} (h : ∀ w, f w ≤ g w) : sumF f ≤ sumF g := lsum_le _ f g h

theorem sumF_add (f g : Fin n → Nat) : sumF (fun w => f w + g w) = sumF f + sumF g := lsum_add _ f g

theorem sumF_single (a : Fin n) (c : Nat) : sumF (fun w => if w = a then c else 0) = c :=
  lsum_single _ (List.nodup_finRange n) a (List.mem_finRange a) c

theorem sumF_congr {f g : Fin n → Nat} (h : ∀ w, f w = g w) : sumF f = sumF g := by
  have : f = g := funext h
  rw [this]

/-- A count splits along a partition of the predicate. -/
theorem cntF_split {T G B : Fin n → Prop} (hG : ∀ w, G w → T w) (hB : ∀ w, B w ↔ T w ∧ ¬ G w) :
    cntF T = cntF G + cntF B := by
  unfold cntF
  rw [← sumF_add]
  apply sumF_congr
  intro w
  by_cases hg : G w
  · have ht := hG w hg
    have hb : ¬ B w := fun hb => ((hB w).1 hb).2 hg
    simp [hg, ht, hb]
  · by_cases ht : T w
    · have hb : B w := (hB w).2 ⟨ht, hg⟩
      simp [hg, ht, hb]
    · have hb : ¬ B w := fun hb => ht ((hB w).1 hb).1
      simp [hg, ht, hb]

/-- **Pigeonhole**: an injective tag with values below `K` on the vertices of `S` bounds their number by `K`. -/
theorem cntF_le_of_inj (S : Fin n → Prop) (tag : Fin n → Nat) (K : Nat) (hlt : ∀ w, S w → tag w < K)
    (hinj : ∀ w w', S w → S w' → tag w = tag w' → w = w') : cntF S ≤ K := by
  unfold cntF sumF
  rw [lsum_ind_filter]
  let F := (List.finRange n).filter fun x => decide (S x)
  have hF : F.Pairwise (fun a b => a ≠ b) :=
    List.Pairwise.sublist List.filter_sublist (List.nodup_finRange n)
  have hmap : (F.map tag).Pairwise (fun a b => a ≠ b) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hF
    intro a b ha hb hab htag
    have ha' : S a := by simpa [F, List.mem_filter] using ha
    have hb' : S b := by simpa [F, List.mem_filter] using hb
    exact hab (hinj a b ha' hb' htag)
  have hsub : (F.map tag) ⊆ List.range K := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have ha' : S a := by simpa [F, List.mem_filter] using ha
    exact List.mem_range.2 (hlt a ha')
  have := List.Nodup.length_le_of_subset hmap hsub
  simpa [List.length_map, List.length_range] using this

end Amort

end

end SccReach
