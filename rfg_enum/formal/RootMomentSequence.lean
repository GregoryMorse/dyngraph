module
public import BinomialInversion

@[expose] public section

namespace ReducibleFlow.Formal

def initialRootSubset (m s : Nat) (v : Fin m) : Prop := v.val < s

theorem initial_root_subset_size (m s : Nat) (bounded : s ≤ m) :
    selectionSize (finListing m).elements (initialRootSubset m s) = s := by
  classical
  induction m generalizing s with
  | zero =>
    have same : s = 0 := by omega
    subst s
    rfl
  | succ m ih =>
    cases s with
    | zero =>
      unfold selectionSize initialRootSubset
      simp
    | succ s =>
      have previous := ih s (by omega)
      unfold selectionSize at previous ⊢
      change ((List.finRange (m + 1)).filter (fun v => decide (initialRootSubset (m + 1) (s + 1) v))).length = s + 1
      rw [List.finRange_succ, List.filter_cons_of_pos (by simp [initialRootSubset]), List.length_cons,
        List.filter_map, List.length_map]
      have predicates : (fun v : Fin m => decide (initialRootSubset (m + 1) (s + 1) v.succ)) =
          (fun v => decide (initialRootSubset m s v)) := by
        funext v
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, initialRootSubset, Fin.val_succ, Nat.add_lt_add_iff_right]
        exact ⟨fun lower => @decide_eq_true (initialRootSubset m s v) (Classical.propDecidable _) lower,
          fun value => @of_decide_eq_true (initialRootSubset m s v) (Classical.propDecidable _) value⟩
      change ((List.finRange m).filter (fun v => decide (initialRootSubset (m + 1) (s + 1) v.succ))).length + 1 = s + 1
      rw [predicates]
      exact congrArg (fun n => n + 1) previous

/-- R_s(m), defined by actual reducibility at a fixed canonical s-subset.
The previous relabeling theorem proves that the choice of this subset
does not affect the count. -/
noncomputable def RootMomentNumber (m s : Nat) : Nat :=
  RootSubsetNumber (finListing m) (initialRootSubset m s)

noncomputable def BinomialMomentMass (m s : Nat) : Nat :=
  ((strongSimpleGraphListing (finListing m)).elements.map
    (fun graph => Binomial (ValidHeaderNumber (finListing m) graph.val) s)).sum

theorem root_moment_independent_subset (m s : Nat) (bounded : s ≤ m)
    (selected : Fin m → Prop) (size : selectionSize (finListing m).elements selected = s) :
    RootSubsetNumber (finListing m) selected = RootMomentNumber m s :=
  root_subset_number_equal_size (finListing m) selected (initialRootSubset m s)
    (size.trans (initial_root_subset_size m s bounded).symm)

theorem root_moment_one (m : Nat) (positive : 1 ≤ m) : RootMomentNumber m 1 = StrongRootNumber m := by
  let h : Fin m := ⟨0, by omega⟩
  have singleton : initialRootSubset m 1 = (fun v => v = h) := by
    funext v
    apply propext
    constructor
    · intro selected
      apply Fin.ext
      change v.val < 1 at selected
      change v.val = 0
      omega
    · intro same
      subst v
      exact Nat.zero_lt_succ 0
  unfold RootMomentNumber
  rw [singleton]
  have count := root_subset_singleton_number (finListing m) h
  rw [fin_listing_length] at count
  exact count

theorem root_moment_all (m : Nat) : RootMomentNumber m m = EverywhereStrongNumber m := by
  have all : initialRootSubset m m = (fun _ => True) := by
    funext v
    exact propext ⟨fun _ => True.intro, fun _ => v.isLt⟩
  unfold RootMomentNumber EverywhereStrongNumber
  rw [all]

theorem root_moment_mass (m s : Nat) (bounded : s ≤ m) :
    BinomialMomentMass m s = Binomial m s * RootMomentNumber m s := by
  have count := fixed_subset_moment_mass (finListing m) (initialRootSubset m s)
  rw [initial_root_subset_size m s bounded, fin_listing_length] at count
  exact count.symm

theorem binomial_moment_mass_distribution (m s : Nat) :
    BinomialMomentMass m s =
      NatPrefixSum (m + 1) (fun j => Binomial j s * HeaderDistribution m j) := by
  let listing := finListing m
  let weight : Nat → Nat := fun j => Binomial j s * finiteCardinality ⟨headerDistributionListing listing j⟩
  have count := moment_distribution_grouping listing s
  have resized : ((finListing (listing.elements.length + 1)).elements.map (fun j => weight j.val)).sum =
      ((finListing (m + 1)).elements.map (fun j => weight j.val)).sum :=
    congrArg (fun n => ((finListing (n + 1)).elements.map (fun j => weight j.val)).sum) (fin_listing_length m)
  exact count.trans resized

theorem integer_moment_mass_transform (m s : Nat) :
    (BinomialMomentMass m s : Int) = IntBinomialTransform m (fun j => (HeaderDistribution m j : Int)) s := by
  rw [binomial_moment_mass_distribution]
  have cast := sum_map_nat_cast (finListing (m + 1)).elements (fun i => Binomial i.val s * HeaderDistribution m i.val)
  simp only [Int.natCast_mul] at cast
  exact cast.symm

/-- The manuscript's signed binomial inversion, on independently
defined graph families, with the displayed s=j,...,m range. -/
theorem header_distribution_binomial_inversion (m j : Nat) (bounded : j ≤ m) :
    (HeaderDistribution m j : Int) = IntPrefixSum (m - j + 1) (fun t =>
      AlternatingSign t * (Binomial (j + t) j : Int) *
        (Binomial m (j + t) : Int) * (RootMomentNumber m (j + t) : Int)) := by
  have inverse := finite_binomial_inversion_range m j bounded (fun i => (HeaderDistribution m i : Int))
  have substitute : IntPrefixSum (m - j + 1) (fun t =>
      AlternatingSign t * (Binomial (j + t) j : Int) *
        IntBinomialTransform m (fun i => (HeaderDistribution m i : Int)) (j + t)) =
      IntPrefixSum (m - j + 1) (fun t => AlternatingSign t * (Binomial (j + t) j : Int) *
        (Binomial m (j + t) : Int) * (RootMomentNumber m (j + t) : Int)) := by
    apply int_prefix_sum_congr
    intro t within
    rw [← integer_moment_mass_transform, root_moment_mass m (j + t) (by omega), Int.natCast_mul]
    exact (Int.mul_assoc _ _ _).symm
  exact inverse.symm.trans substitute

end ReducibleFlow.Formal

