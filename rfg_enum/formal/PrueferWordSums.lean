module
public import RootedPrueferBijection
public import WeightedRowCapacities

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def fixedWordCandidates (alphabet : List V) : Nat → List (List V)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap (fun v => (fixedWordCandidates alphabet n).map (fun word => v :: word))

theorem fixed_word_candidates_length {alphabet : List V} {n : Nat} {word : List V}
    (member : word ∈ fixedWordCandidates alphabet n) : word.length = n := by
  induction n generalizing word with
  | zero =>
    have empty := List.mem_singleton.mp member
    exact empty ▸ rfl
  | succ n ih =>
    obtain ⟨v, _, row⟩ := List.mem_flatMap.mp member
    obtain ⟨tail, tailMember, same⟩ := List.mem_map.mp row
    subst word
    exact congrArg (fun n => n + 1) (ih tailMember)

theorem fixed_word_candidates_complete (alphabet : FiniteListing V) (n : Nat)
    (word : List V) (size : word.length = n) : word ∈ fixedWordCandidates alphabet.elements n := by
  induction n generalizing word with
  | zero =>
    have empty : word = [] := List.length_eq_zero_iff.mp size
    subst word
    exact List.mem_singleton.mpr rfl
  | succ n ih =>
    cases word with
    | nil => simp only [List.length_nil] at size; omega
    | cons v word =>
      have tailSize : word.length = n := by simp only [List.length_cons] at size; omega
      exact List.mem_flatMap.mpr ⟨v, alphabet.complete v, List.mem_map.mpr ⟨word, ih word tailSize, rfl⟩⟩

theorem fixed_word_candidates_nodup {alphabet : List V} (nodup : alphabet.Nodup) (n : Nat) :
    (fixedWordCandidates alphabet n).Nodup := by
  induction n with
  | zero => simp [fixedWordCandidates]
  | succ n ih =>
    apply flatMap_nodup_on nodup
    · intro v
      exact nodup_map_on ih (fun _ _ _ _ same => (List.cons.inj same).2)
    · intro a _ b _ different first firstMem second secondMem same
      obtain ⟨tailFirst, _, equalFirst⟩ := List.mem_map.mp firstMem
      obtain ⟨tailSecond, _, equalSecond⟩ := List.mem_map.mp secondMem
      exact different (List.cons.inj (equalFirst.trans (same.trans equalSecond.symm))).1

abbrev FixedLengthWord (V : Type u) (n : Nat) := {word : List V // word.length = n}

noncomputable def fixedLengthWordListing (alphabet : FiniteListing V) (n : Nat) :
    FiniteListing (FixedLengthWord V n) where
  elements := (fixedWordCandidates alphabet.elements n).attach.map
    (fun word => ⟨word.val, fixed_word_candidates_length word.property⟩)
  nodup := by
    have attached : (fixedWordCandidates alphabet.elements n).attach.Nodup := by
      have mapped : ((fixedWordCandidates alphabet.elements n).attach.map Subtype.val).Nodup := by
        simpa using fixed_word_candidates_nodup alphabet.nodup n
      exact List.Pairwise.of_map Subtype.val
        (fun (a b : {word : List V // word ∈ fixedWordCandidates alphabet.elements n})
          (different : a.val ≠ b.val) (same : a = b) => different (congrArg Subtype.val same)) mapped
    apply nodup_map_on attached
    intro a _ b _ same
    have values : a.val = b.val := congrArg (fun word : FixedLengthWord V n => word.val) same
    exact Subtype.ext values
  complete := by
    intro word
    have member := fixed_word_candidates_complete alphabet n word.val word.property
    exact List.mem_map.mpr ⟨⟨word.val, member⟩, by simp, rfl⟩

theorem fixed_length_word_listing_values (alphabet : FiniteListing V) (n : Nat) :
    ((fixedLengthWordListing alphabet n).elements.map Subtype.val) = fixedWordCandidates alphabet.elements n := by
  simp only [fixedLengthWordListing, List.map_map, Function.comp_def]
  change (fixedWordCandidates alphabet.elements n).attach.map Subtype.val = _
  simp

theorem flat_map_weight_sum (labels : List V) {W : Type u} (rows : V → List W) (weight : W → Nat) :
    ((labels.flatMap rows).map weight).sum = (labels.map (fun v => ((rows v).map weight).sum)).sum := by
  induction labels with
  | nil => rfl
  | cons v labels ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem sum_map_mul_right_nat (labels : List V) (c : Nat) (weight : V → Nat) :
    (labels.map (fun v => weight v * c)).sum = (labels.map weight).sum * c := by
  induction labels with
  | nil => simp
  | cons v labels ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

/-- Complete words, weighted by the product of their letter capacities.
The power formula is derived by independent letter choices. -/
theorem fixed_word_capacity_sum (alphabet : List V) (capacity : V → Nat) (n : Nat) :
    ((fixedWordCandidates alphabet n).map (fun word => (word.map capacity).prod)).sum =
      (alphabet.map capacity).sum ^ n := by
  induction n with
  | zero => simp [fixedWordCandidates]
  | succ n ih =>
    rw [fixedWordCandidates, flat_map_weight_sum]
    have rows : (fun v => (((fixedWordCandidates alphabet n).map (fun word => v :: word)).map
        (fun word => (word.map capacity).prod)).sum) =
        (fun v => capacity v * (alphabet.map capacity).sum ^ n) := by
      funext v
      rw [List.map_map]
      simp only [Function.comp_def, List.map_cons, List.prod_cons]
      rw [sum_map_mul_left_nat, ih]
    rw [rows, sum_map_mul_right_nat, Nat.pow_succ]
    exact Nat.mul_comm _ _

theorem fixed_length_word_capacity_sum (alphabet : FiniteListing V) (capacity : V → Nat) (n : Nat) :
    ((fixedLengthWordListing alphabet n).elements.map (fun word => (word.val.map capacity).prod)).sum =
      (alphabet.elements.map capacity).sum ^ n := by
  have values := congrArg (fun words => (words.map (fun word => (word.map capacity).prod)).sum)
    (fixed_length_word_listing_values alphabet n)
  simp only [List.map_map, Function.comp_def] at values
  exact values.trans (fixed_word_capacity_sum alphabet.elements capacity n)

noncomputable def allowedWord (P : V → Prop) (word : List V) (allowed : ∀ v, v ∈ word → P v) :
    List {v // P v} := word.attach.map (fun v => ⟨v.val, allowed v.val v.property⟩)

theorem allowed_word_values (P : V → Prop) (word : List V) (allowed : ∀ v, v ∈ word → P v) :
    (allowedWord P word allowed).map Subtype.val = word := by simp [allowedWord]

theorem allowed_word_roundtrip (P : V → Prop) (word : List {v // P v})
    (allowed : ∀ v, v ∈ word.map Subtype.val → P v) :
    allowedWord P (word.map Subtype.val) allowed = word :=
  subtype_value_list_injective (allowed_word_values _ _ _)

end ReducibleFlow.Formal

