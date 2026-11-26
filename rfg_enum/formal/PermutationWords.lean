module
public import PrueferWordSums

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n

/-- Enumerate without replacement. The length parameter makes the
recursion structural; correctness is proved at the alphabet length. -/
noncomputable def distinctWordCandidates (alphabet : List V) : Nat → List (List V)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap (fun v =>
    (distinctWordCandidates (alphabet.erase v) n).map (fun word => v :: word))

theorem distinct_word_candidates_permutation (n : Nat) (alphabet : List V)
    (nodup : alphabet.Nodup) (size : alphabet.length = n) {word : List V}
    (member : word ∈ distinctWordCandidates alphabet n) : word.Perm alphabet := by
  induction n generalizing alphabet word with
  | zero =>
    have empty := List.length_eq_zero_iff.mp size
    have wordEmpty := List.mem_singleton.mp member
    rw [empty, wordEmpty]
  | succ n ih =>
    obtain ⟨v, inAlphabet, row⟩ := List.mem_flatMap.mp member
    obtain ⟨tail, tailMember, same⟩ := List.mem_map.mp row
    have smaller : (alphabet.erase v).length = n := by
      rw [List.length_erase_of_mem inAlphabet, size]
      omega
    have perm := ih (alphabet.erase v) (nodup.erase v) smaller tailMember
    rw [← same]
    exact (perm.cons v).trans (List.perm_cons_erase inAlphabet).symm

theorem distinct_word_candidates_complete (n : Nat) (alphabet : List V)
    (size : alphabet.length = n) (word : List V) (permutation : word.Perm alphabet) :
    word ∈ distinctWordCandidates alphabet n := by
  induction n generalizing alphabet word with
  | zero =>
    have wordSize : word.length = 0 := permutation.length_eq.trans size
    rw [List.length_eq_zero_iff.mp wordSize]
    exact List.mem_singleton.mpr rfl
  | succ n ih =>
    cases word with
    | nil => have length := permutation.length_eq; simp only [List.length_nil] at length; omega
    | cons v word =>
      obtain ⟨member, perm⟩ := List.cons_perm_iff_perm_erase.mp permutation
      have smaller : (alphabet.erase v).length = n := by
        rw [List.length_erase_of_mem member, size]
        omega
      exact List.mem_flatMap.mpr ⟨v, member, List.mem_map.mpr ⟨word, ih _ smaller word perm, rfl⟩⟩

theorem distinct_word_candidates_nodup (n : Nat) (alphabet : List V) (nodup : alphabet.Nodup) :
    (distinctWordCandidates alphabet n).Nodup := by
  induction n generalizing alphabet with
  | zero => simp [distinctWordCandidates]
  | succ n ih =>
    apply flatMap_nodup_on nodup
    · intro v
      exact nodup_map_on (ih (alphabet.erase v) (nodup.erase v))
        (fun _ _ _ _ same => (List.cons.inj same).2)
    · intro a _ b _ different first firstMem second secondMem same
      obtain ⟨tailFirst, _, eqFirst⟩ := List.mem_map.mp firstMem
      obtain ⟨tailSecond, _, eqSecond⟩ := List.mem_map.mp secondMem
      exact different (List.cons.inj (eqFirst.trans (same.trans eqSecond.symm))).1

theorem flatMap_member_row_length {A B : Type u} (labels : List A)
    (rows : A → List B) (k : Nat)
    (same : ∀ a, a ∈ labels → (rows a).length = k) :
    (labels.flatMap rows).length = labels.length * k := by
  induction labels with
  | nil => simp
  | cons a tail ih =>
    rw [List.flatMap_cons, List.length_append,
      same a (List.mem_cons_self),
      ih (fun b member => same b (List.mem_cons.mpr (Or.inr member)))]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem distinct_word_candidates_factorial (n : Nat) (alphabet : List V)
    (size : alphabet.length = n) : (distinctWordCandidates alphabet n).length = Factorial n := by
  induction n generalizing alphabet with
  | zero => rfl
  | succ n ih =>
    unfold distinctWordCandidates
    have rows : ∀ v, v ∈ alphabet →
        ((distinctWordCandidates (alphabet.erase v) n).map (fun word => v :: word)).length = Factorial n := by
      intro v member
      rw [List.length_map]
      apply ih
      rw [List.length_erase_of_mem member, size]
      omega
    rw [flatMap_member_row_length alphabet _ (Factorial n) rows, size]
    rfl

abbrev PermutationWord (alphabet : List V) := {word : List V // word.Perm alphabet}

noncomputable def permutationWordListing (alphabet : List V) (nodup : alphabet.Nodup) :
    FiniteListing (PermutationWord alphabet) where
  elements := (distinctWordCandidates alphabet alphabet.length).attach.map (fun word =>
    ⟨word.val, distinct_word_candidates_permutation alphabet.length alphabet nodup rfl word.property⟩)
  nodup := by
    have attached : (distinctWordCandidates alphabet alphabet.length).attach.Nodup := by
      have mapped : ((distinctWordCandidates alphabet alphabet.length).attach.map Subtype.val).Nodup := by
        simpa using distinct_word_candidates_nodup alphabet.length alphabet nodup
      exact List.Pairwise.of_map Subtype.val (fun _ _ different same => different (congrArg Subtype.val same)) mapped
    apply nodup_map_on attached
    intro a _ b _ same
    exact Subtype.ext (congrArg (fun word : PermutationWord alphabet => word.val) same)
  complete := by
    intro word
    have member := distinct_word_candidates_complete alphabet.length alphabet rfl word.val word.property
    exact List.mem_map.mpr ⟨⟨word.val, member⟩, by simp, rfl⟩

/-- The factorial counts actual permutation words, including the
one empty ordering; it is not supplied as an independent count. -/
theorem permutation_word_factorial (alphabet : List V) (nodup : alphabet.Nodup) :
    finiteCardinality ⟨permutationWordListing alphabet nodup⟩ = Factorial alphabet.length := by
  rw [cardinality_from_listing _ (permutationWordListing alphabet nodup)]
  change ((distinctWordCandidates alphabet alphabet.length).attach.map _).length = _
  rw [List.length_map, List.length_attach]
  exact distinct_word_candidates_factorial alphabet.length alphabet rfl

end ReducibleFlow.Formal

