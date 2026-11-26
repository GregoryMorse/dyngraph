module
public import RebalancedCompanionPackages
public import FlatStrongFamilyPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem every_root_geometry : EverywhereGeometrySpecification := by
  exact publication_structure_package.everyRootGeometry

theorem single_entry_and_reversal : StructuralSpecification := by
  exact publication_structure_package.singleEntryAndReversal

theorem sharp_edge_bound : EdgeSpecification := by
  exact publication_structure_package.edgeBoundAndWitnesses

theorem every_root_species : ∃ tau marked blockSeries,
    SeriesSpecification tau marked blockSeries ∧
    (∀ n, blockSeries n=mkRat (blocks n : Int) n.factorial) ∧
    (∀ n, mkRat (everywhere (n+1) : Int) n.factorial=
      sCompose flatCoefficients blockSeries n) ∧
    (∀ t p c, SeriesSpecification t p c → t=tau ∧ p=marked ∧ c=blockSeries) := by
  exact publication_structure_package.ordinarySpecies

theorem unique_entry_species : ueeRooted=rootedUEEOperator ueeRooted ∧
    ueeUnrooted=unrootedUEEOperator ueeRooted ∧
    ∀ a b : RationalSeries, a=rootedUEEOperator a →
      b=unrootedUEEOperator a → a=ueeRooted ∧ b=ueeUnrooted := by
  exact publication_structure_package.uniqueEntrySpecies

theorem support_structure : SupportSpecification := by
  exact publication_structure_package.support

theorem rooted_cycle_index : CardinalCycleSpecification := by
  exact publication_structure_package.rootedCycleIndex

theorem unpointed_cycle_index : CardinalBareUnpointedSpecification := by
  exact publication_structure_package.closedUnpointedCycleIndex

theorem flat_strong_program : ∀ n, flatStrongNumber n = (flatStrongFormula n).toNat := by
  intro n
  rfl

def FlatStrongProgramOutput (candidate : Nat → Nat) : Prop :=
  ∀ n, candidate n = (flatStrongFormula n).toNat

theorem flat_strong_program_output_native : FlatStrongProgramOutput flatStrongNumber := flat_strong_program

theorem flat_strong_program_output_unique (candidate : Nat → Nat)
    (specified : FlatStrongProgramOutput candidate) : candidate = flatStrongNumber := by
  funext n
  exact (specified n).trans (flat_strong_program n).symm

def SeriesShiftOutput (candidate : RationalSeries → RationalSeries) : Prop :=
  ∀ f n, candidate f n = Nat.casesOn n 0 f

def SeriesPowerOutput (candidate : RationalSeries → Nat → RationalSeries) : Prop :=
  ∀ f, candidate f = Nat.rec sOne (fun _ previous => sProduct previous f)

def SeriesExpOutput (candidate : RationalSeries → RationalSeries) : Prop :=
  ∀ f, candidate f 0 = 1 ∧ ∀ n, candidate f (n+1) =
    mkRat 1 (n+1) * (@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange (n+1)).map (fun i =>
      (i.val+1 : Nat)*f (i.val+1)*candidate f (n-i.val))))

def SeriesQuotientOutput (candidate : RationalSeries → RationalSeries → RationalSeries) : Prop :=
  ∀ den num, candidate den num 0 = num 0 ∧ ∀ n, candidate den num (n+1) =
    num (n+1)-(@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange (n+1)).map (fun i => den (i.val+1)*candidate den num (n-i.val))))

def SeriesLogOutput (candidate : RationalSeries → RationalSeries) : Prop :=
  ∀ content, candidate content 0 = 0 ∧ ∀ n, candidate content (n+1) =
    content (n+1)-mkRat 1 (n+1)*(@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*candidate content (i.val+1)*content (n-i.val))))

theorem series_shift_output_native : SeriesShiftOutput sShift := by
  intro f n
  cases n <;> rfl

theorem series_shift_output_unique (candidate : RationalSeries → RationalSeries)
    (specified : SeriesShiftOutput candidate) : candidate = sShift := by
  funext f n
  exact (specified f n).trans (series_shift_output_native f n).symm

theorem series_power_output_native : SeriesPowerOutput sPower := by
  intro f
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    change sProduct (sPower f n) f = sProduct (Nat.rec sOne (fun _ previous => sProduct previous f) n) f
    rw [ih]

theorem series_power_output_unique (candidate : RationalSeries → Nat → RationalSeries)
    (specified : SeriesPowerOutput candidate) : candidate = sPower := by
  funext f
  exact (specified f).trans (series_power_output_native f).symm

theorem series_exp_output_native : SeriesExpOutput sExp := by
  intro f
  refine ⟨?_, ?_⟩
  · rw [sExp]
  · intro n
    rw [sExp]

theorem series_exp_output_unique (candidate : RationalSeries → RationalSeries)
    (specified : SeriesExpOutput candidate) : candidate = sExp := by
  funext f n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact (specified f).1.trans (series_exp_output_native f).1.symm
    | succ n =>
      rw [(specified f).2 n, (series_exp_output_native f).2 n]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (n-i.val) (by omega)]

theorem series_quotient_output_native : SeriesQuotientOutput sQuotient := by
  intro den num
  refine ⟨?_, ?_⟩
  · rw [sQuotient]
  · intro n
    rw [sQuotient]

theorem series_quotient_output_unique (candidate : RationalSeries → RationalSeries → RationalSeries)
    (specified : SeriesQuotientOutput candidate) : candidate = sQuotient := by
  funext den num n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact (specified den num).1.trans (series_quotient_output_native den num).1.symm
    | succ n =>
      rw [(specified den num).2 n, (series_quotient_output_native den num).2 n]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (n-i.val) (by omega)]

theorem series_log_output_native : SeriesLogOutput sLog := by
  intro content
  refine ⟨?_, ?_⟩
  · rw [sLog]
  · intro n
    rw [sLog]

theorem series_log_output_unique (candidate : RationalSeries → RationalSeries)
    (specified : SeriesLogOutput candidate) : candidate = sLog := by
  funext content n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact (specified content).1.trans (series_log_output_native content).1.symm
    | succ n =>
      rw [(specified content).2 n, (series_log_output_native content).2 n]
      congr 1
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (i.val+1) (by have := i.isLt; omega)]

theorem series_programs :
  (∀ f n, sShift f n = Nat.casesOn n 0 f) ∧
  (∀ f, sPower f = Nat.rec sOne (fun _ previous => sProduct previous f)) ∧
  (∀ f, sExp f 0 = 1 ∧ ∀ n, sExp f (n+1) =
    mkRat 1 (n+1) * (@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange (n+1)).map (fun i =>
      (i.val+1 : Nat)*f (i.val+1)*sExp f (n-i.val))))) ∧
  (∀ den num, sQuotient den num 0 = num 0 ∧ ∀ n, sQuotient den num (n+1) =
    num (n+1)-(@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange (n+1)).map (fun i => den (i.val+1)*sQuotient den num (n-i.val))))) ∧
  (∀ content, sLog content 0 = 0 ∧ ∀ n, sLog content (n+1) =
    content (n+1)-mkRat 1 (n+1)*(@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*sLog content (i.val+1)*content (n-i.val))))) := ⟨series_shift_output_native, series_power_output_native,
  series_exp_output_native, series_quotient_output_native, series_log_output_native⟩

#print axioms every_root_geometry
#print axioms single_entry_and_reversal
#print axioms sharp_edge_bound
#print axioms every_root_species
#print axioms unique_entry_species
#print axioms support_structure
#print axioms rooted_cycle_index
#print axioms unpointed_cycle_index
end ReducibleFlow.Statement
