module
public import OrdinaryLogExponentialIdentity
public import ProductDivisorIntegerSums

@[expose] public section

/-! Rational weights on the ALREADY proved complete product/divisor maps.
Variable divisor bounds are retained and all added rectangle cells are zero. -/
namespace ReducibleFlow.Formal

def RatPrefixSum (n : Nat) (weight : Nat → Rat) : Rat :=
  ((List.finRange n).map (fun i => weight i.val)).sum

theorem rat_prefix_sum_congr (n : Nat) (first second : Nat → Rat)
    (same : ∀ i, i < n → first i = second i) : RatPrefixSum n first = RatPrefixSum n second :=
  congrArg List.sum (List.map_congr_left (fun i _ => same i.val i.isLt))

theorem rat_prefix_sum_succ (n : Nat) (weight : Nat → Rat) :
    RatPrefixSum (n + 1) weight = RatPrefixSum n weight + weight n := by
  unfold RatPrefixSum
  rw [List.finRange_succ_last]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
    Fin.val_castSucc, Fin.val_last, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]

theorem rat_prefix_sum_truncate (weight : Nat → Rat) (m n : Nat) (bounded : m ≤ n)
    (zeroTail : ∀ i, m ≤ i → i < n → weight i = 0) : RatPrefixSum n weight = RatPrefixSum m weight := by
  induction n generalizing m with
  | zero =>
    have zero : m = 0 := by omega
    rw [zero]
  | succ n ih =>
    by_cases same : m = n + 1
    · rw [same]
    · have before : m ≤ n := by omega
      rw [rat_prefix_sum_succ, zeroTail n before (by omega), Rat.add_zero]
      exact ih m before (fun i lower upper => zeroTail i lower (by omega))

theorem permutation_sum_rational {first second : List Rat} (perm : first.Perm second) : first.sum = second.sum := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap a b tail =>
    simp only [List.sum_cons]
    rw [← Rat.add_assoc, ← Rat.add_assoc, Rat.add_comm a b]
  | trans _ _ first second => exact first.trans second

theorem weighted_sum_relabel_rational {A B : Type} (source : FiniteListing A) (target : FiniteListing B)
    (iso : LabelIso A B) (first : A → Rat) (second : B → Rat)
    (weights : ∀ a, first a = second (iso.forward a)) :
    (source.elements.map first).sum = (target.elements.map second).sum := by
  have sums := permutation_sum_rational ((label_iso_listing_permutation source target iso).map second)
  rw [List.map_map] at sums
  exact (congrArg List.sum (List.map_congr_left (fun a _ => weights a))).trans sums

theorem weighted_subtype_sum_rational {A : Type} (listing : FiniteListing A) (P : A → Prop)
    [DecidablePred P] (weight : A → Rat) :
    ((subtypeListing listing P).elements.map (fun a => weight a.val)).sum =
      (listing.elements.map (fun a => if P a then weight a else 0)).sum := by
  classical
  change ((uniqueList (subtypeVertices P listing.elements)).map (fun a => weight a.val)).sum = _
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup P listing.nodup)]
  have mapped := congrArg (fun labels => (labels.map weight).sum) (subtypeVertices_values P listing.elements)
  rw [List.map_map] at mapped
  refine mapped.trans ?_
  induction listing.elements with
  | nil => rfl
  | cons a labels ih => by_cases selected : P a <;> simp [selected, ih, Rat.zero_add]

theorem weighted_product_sum_rational {A B : Type} (first : FiniteListing A) (second : FiniteListing B)
    (weight : A × B → Rat) :
    ((productListing first second).elements.map weight).sum =
      (first.elements.map (fun a => (second.elements.map (fun b => weight (a, b))).sum)).sum := by
  change ((listProduct first.elements second.elements).map weight).sum = _
  induction first.elements with
  | nil => rfl
  | cons a labels ih =>
    change (((second.elements.map (fun b => (a, b))) ++ listProduct labels second.elements).map weight).sum = _
    simp only [List.map_append, List.sum_append, List.map_map, ih, List.map_cons, List.sum_cons]
    rfl

theorem positive_product_pair_whole_rational_prefix (n : Nat) (weight : Nat → Nat → Rat) :
    ((boundedPositiveProductPairListing n).elements.map (fun pair => weight (pair.val.fst.val + 1) (pair.val.snd.val + 1))).sum =
      RatPrefixSum n (fun first => RatPrefixSum (n / (first + 1)) (fun second => weight (first + 1) (second + 1))) := by
  classical
  rw [boundedPositiveProductPairListing, weighted_subtype_sum_rational
    (productListing (finListing n) (finListing n))
    (fun pair : Fin n × Fin n => (pair.fst.val + 1) * (pair.snd.val + 1) ≤ n)
    (fun pair => weight (pair.fst.val + 1) (pair.snd.val + 1)),
    weighted_product_sum_rational]
  change RatPrefixSum n (fun first => RatPrefixSum n (fun second =>
    if (first + 1) * (second + 1) ≤ n then weight (first + 1) (second + 1) else 0)) = _
  apply rat_prefix_sum_congr
  intro first _
  rw [rat_prefix_sum_truncate _ (n / (first + 1)) n (Nat.div_le_self n (first + 1)) (by
    intro second after _
    apply ite_eq_right
    intro bounded
    rw [Nat.mul_comm] at bounded
    have quotient : second + 1 ≤ n / (first + 1) := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ first)).mpr bounded
    omega)]
  apply rat_prefix_sum_congr
  intro second within
  have quotient : second + 1 ≤ n / (first + 1) := by omega
  have product := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ first)).mp quotient
  rw [Nat.mul_comm] at product
  exact ite_eq_left product

theorem positive_divisor_pair_whole_rational_prefix (n : Nat) (weight : Nat → Nat → Rat) :
    ((boundedPositiveDivisorPairListing n).elements.map (fun pair =>
      weight (pair.val.snd.val + 1) ((pair.val.fst.val + 1) / (pair.val.snd.val + 1)))).sum =
      RatPrefixSum n (fun product => RatPrefixSum (product + 1) (fun divisor =>
        if divisor + 1 ∣ product + 1 then weight (divisor + 1) ((product + 1) / (divisor + 1)) else 0)) := by
  classical
  rw [boundedPositiveDivisorPairListing, weighted_subtype_sum_rational
    (productListing (finListing n) (finListing n))
    (fun pair : Fin n × Fin n => pair.snd.val + 1 ∣ pair.fst.val + 1)
    (fun pair => weight (pair.snd.val + 1) ((pair.fst.val + 1) / (pair.snd.val + 1))), weighted_product_sum_rational]
  change RatPrefixSum n (fun product => RatPrefixSum n (fun divisor => if divisor + 1 ∣ product + 1 then
    weight (divisor + 1) ((product + 1) / (divisor + 1)) else 0)) = _
  apply rat_prefix_sum_congr
  intro product within
  apply rat_prefix_sum_truncate _ (product + 1) n (by omega)
  intro divisor after _
  apply ite_eq_right
  intro divides
  have bounded := Nat.le_of_dvd (Nat.zero_lt_succ product) divides
  omega

theorem positive_product_divisor_whole_rational_reindex (n : Nat) (weight : Nat → Nat → Rat) :
    RatPrefixSum n (fun first => RatPrefixSum (n / (first + 1)) (fun second => weight (first + 1) (second + 1))) =
      RatPrefixSum n (fun product => RatPrefixSum (product + 1) (fun divisor =>
        if divisor + 1 ∣ product + 1 then weight (divisor + 1) ((product + 1) / (divisor + 1)) else 0)) := by
  have moved := weighted_sum_relabel_rational (boundedPositiveProductPairListing n) (boundedPositiveDivisorPairListing n)
    (positiveProductDivisorLabels n)
    (fun pair => weight (pair.val.fst.val + 1) (pair.val.snd.val + 1))
    (fun pair => weight (pair.val.snd.val + 1) ((pair.val.fst.val + 1) / (pair.val.snd.val + 1))) (by
      intro pair
      change weight (pair.val.fst.val + 1) (pair.val.snd.val + 1) =
        weight (pair.val.fst.val + 1) (((positiveProductToDivisor n pair).val.fst.val + 1) /
          ((positiveProductToDivisor n pair).val.snd.val + 1))
      rw [positive_product_divisor_quotient_value])
  rw [positive_product_pair_whole_rational_prefix, positive_divisor_pair_whole_rational_prefix] at moved
  exact moved

def boundedPositiveProductSwap (n : Nat) : LabelIso (BoundedPositiveProductPair n) (BoundedPositiveProductPair n) where
  forward pair := ⟨(pair.val.snd, pair.val.fst), by simpa only [Nat.mul_comm] using pair.property⟩
  backward pair := ⟨(pair.val.snd, pair.val.fst), by simpa only [Nat.mul_comm] using pair.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem positive_product_pair_whole_rational_exchange (n : Nat) (weight : Nat → Nat → Rat) :
    RatPrefixSum n (fun first => RatPrefixSum (n / (first + 1)) (fun second => weight (first + 1) (second + 1))) =
      RatPrefixSum n (fun first => RatPrefixSum (n / (first + 1)) (fun second => weight (second + 1) (first + 1))) := by
  have exchanged := weighted_sum_relabel_rational (boundedPositiveProductPairListing n) (boundedPositiveProductPairListing n)
    (boundedPositiveProductSwap n)
    (fun pair => weight (pair.val.fst.val + 1) (pair.val.snd.val + 1))
    (fun pair => weight (pair.val.snd.val + 1) (pair.val.fst.val + 1)) (fun _ => rfl)
  rw [positive_product_pair_whole_rational_prefix n weight,
    positive_product_pair_whole_rational_prefix n (fun d e => weight e d)] at exchanged
  exact exchanged

end ReducibleFlow.Formal

