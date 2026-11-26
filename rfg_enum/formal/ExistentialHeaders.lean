module
public import RootMomentSequence

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem valid_header_number_positive_iff (listing : FiniteListing V) (E : V → V → Prop) :
    0 < ValidHeaderNumber listing E ↔ ∃ h, T1T2Collapse E h := by
  rw [show ValidHeaderNumber listing E = (validHeaderListing listing E).elements.length from cardinality_from_listing _ _]
  constructor
  · intro positive
    cases shape : (validHeaderListing listing E).elements with
    | nil => simp only [shape, List.length_nil] at positive; omega
    | cons h tail => exact ⟨h.val, h.property⟩
  · intro ⟨h, valid⟩
    exact finite_listing_positive (validHeaderListing listing E) ⟨h, valid⟩

def SomewhereStrongGraph (V : Type u) :=
  {graph : StrongSimpleGraph V // ∃ h, T1T2Collapse graph.val h}

noncomputable def somewhereStrongGraphListing (listing : FiniteListing V) :
    FiniteListing (SomewhereStrongGraph V) := subtypeListing (strongSimpleGraphListing listing) _

noncomputable def SomewhereStrongNumber (m : Nat) : Nat :=
  finiteCardinality ⟨somewhereStrongGraphListing (finListing m)⟩

theorem sum_map_predicate_integer (labels : List V) (P : V → Prop) [DecidablePred P] :
    (labels.map (fun v => if P v then (1 : Int) else 0)).sum =
      ((labels.filter (fun v => decide (P v))).length : Int) := by
  induction labels with
  | nil => rfl
  | cons v labels ih =>
    by_cases property : P v
    · rw [List.map_cons, List.sum_cons, if_pos property,
        List.filter_cons_of_pos (p := fun v => decide (P v)) (decide_eq_true property),
        List.length_cons, Int.natCast_add, Int.natCast_one, ih]
      omega
    · rw [List.map_cons, List.sum_cons, if_neg property,
        List.filter_cons_of_neg (p := fun v => decide (P v)) (by simp [property]), Int.zero_add, ih]

theorem somewhere_strong_indicator_count (listing : FiniteListing V) :
    (finiteCardinality ⟨somewhereStrongGraphListing listing⟩ : Int) =
      ((strongSimpleGraphListing listing).elements.map
        (fun graph => if ValidHeaderNumber listing graph.val = 0 then 0 else (1 : Int))).sum := by
  classical
  have count := cardinality_from_listing ⟨somewhereStrongGraphListing listing⟩ (somewhereStrongGraphListing listing)
  change finiteCardinality _ =
    (subtypeListing (strongSimpleGraphListing listing) (fun graph => ∃ h, T1T2Collapse graph.val h)).elements.length at count
  rw [subtypeListing_length] at count
  have cast := congrArg (fun n : Nat => (n : Int)) count
  have sum := sum_map_predicate_integer (strongSimpleGraphListing listing).elements
    (fun graph => ∃ h, T1T2Collapse graph.val h)
  have masks : (strongSimpleGraphListing listing).elements.map
      (fun graph => if ∃ h, T1T2Collapse graph.val h then (1 : Int) else 0) =
      (strongSimpleGraphListing listing).elements.map
      (fun graph => if ValidHeaderNumber listing graph.val = 0 then 0 else (1 : Int)) := by
    apply List.map_congr_left
    intro graph _
    by_cases zero : ValidHeaderNumber listing graph.val = 0
    · have absent : ¬ ∃ h, T1T2Collapse graph.val h := by
        intro existsRoot
        have positive := (valid_header_number_positive_iff listing graph.val).mpr existsRoot
        omega
      rw [if_neg absent, if_pos zero]
    · have existsRoot := (valid_header_number_positive_iff listing graph.val).mp (by omega)
      rw [if_pos existsRoot, if_neg zero]
  exact cast.trans (sum.symm.trans (congrArg List.sum masks))

/-- The alternating sum over nonempty header subsets is one if a
header exists and zero otherwise, with an explicit support bound. -/
theorem positive_alternating_binomial (m j : Nat) (bounded : j ≤ m) :
    IntPrefixSum m (fun t => AlternatingSign (t + 2) * (Binomial j (t + 1) : Int)) =
      if j = 0 then 0 else 1 := by
  have alternating := binomial_kernel_bounded m j 0 bounded
  rw [binomial_kernel_exact] at alternating
  simp only [binomial_zero_column, Int.natCast_one, Int.mul_one] at alternating
  have row : IntPrefixSum (m + 1) (fun s => AlternatingSign s * (Binomial j s : Int)) =
      if j = 0 then 1 else 0 := by
    by_cases zero : j = 0
    · subst j
      simpa only [if_pos rfl, alternating_sign_zero] using alternating
    · simpa only [if_neg zero, if_neg (Ne.symm zero)] using alternating
  have head := int_prefix_sum_head m (fun s => AlternatingSign s * (Binomial j s : Int))
  simp only [alternating_sign_zero, binomial_zero_column, Int.natCast_one, Int.one_mul] at head
  have negatives : (fun t => AlternatingSign (t + 2) * (Binomial j (t + 1) : Int)) =
      (fun t => -(AlternatingSign (t + 1) * (Binomial j (t + 1) : Int))) := by
    funext t
    rw [show t + 2 = (t + 1) + 1 from rfl, alternating_sign_succ, Int.neg_mul]
  rw [negatives, int_prefix_sum_neg]
  by_cases zero : j = 0
  · rw [if_pos zero] at row ⊢
    omega
  · rw [if_neg zero] at row ⊢
    omega

/-- Exact inclusion–exclusion for the actual existential valid-root
family, first expressed in binomial moment masses. -/
theorem somewhere_strong_inclusion_mass (m : Nat) :
    (SomewhereStrongNumber m : Int) =
      IntPrefixSum m (fun t => AlternatingSign (t + 2) * (BinomialMomentMass m (t + 1) : Int)) := by
  let graphs := (strongSimpleGraphListing (finListing m)).elements
  have distribute : (fun t => AlternatingSign (t + 2) * (BinomialMomentMass m (t + 1) : Int)) =
      (fun t => (graphs.map (fun graph => AlternatingSign (t + 2) *
        (Binomial (ValidHeaderNumber (finListing m) graph.val) (t + 1) : Int))).sum) := by
    funext t
    have cast := sum_map_nat_cast graphs
      (fun graph => Binomial (ValidHeaderNumber (finListing m) graph.val) (t + 1))
    change AlternatingSign (t + 2) * ((graphs.map
      (fun graph => Binomial (ValidHeaderNumber (finListing m) graph.val) (t + 1))).sum : Int) = _
    rw [← cast, ← sum_map_mul_left_integer]
  rw [distribute]
  have exchange := sum_map_exchange_integer (finListing m).elements graphs
    (fun t graph => AlternatingSign (t.val + 2) *
      (Binomial (ValidHeaderNumber (finListing m) graph.val) (t.val + 1) : Int))
  have evaluate : (graphs.map (fun graph => IntPrefixSum m (fun t => AlternatingSign (t + 2) *
      (Binomial (ValidHeaderNumber (finListing m) graph.val) (t + 1) : Int)))).sum =
      (graphs.map (fun graph => if ValidHeaderNumber (finListing m) graph.val = 0 then 0 else (1 : Int))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    exact positive_alternating_binomial m _
      (by simpa only [fin_listing_length] using valid_header_number_bound (finListing m) graph.val)
  have count := somewhere_strong_indicator_count (finListing m)
  exact count.trans (evaluate.symm.trans exchange.symm)

/-- The displayed V_some formula, with s=t+1 and its fixed-subset
kernel R_s. The coefficient sign is (-1)^(s+1), exactly as in the paper. -/
theorem somewhere_strong_inclusion_exclusion (m : Nat) :
    (SomewhereStrongNumber m : Int) = IntPrefixSum m (fun t =>
      AlternatingSign (t + 2) * (Binomial m (t + 1) : Int) * (RootMomentNumber m (t + 1) : Int)) := by
  rw [somewhere_strong_inclusion_mass]
  apply int_prefix_sum_congr
  intro t within
  rw [root_moment_mass m (t + 1) (by omega), Int.natCast_mul, Int.mul_assoc]

end ReducibleFlow.Formal

