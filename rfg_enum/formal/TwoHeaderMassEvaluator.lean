module
public import TwoProtectedAssemblyBounds
public import TerminalMassCompiler
public import TwoHeaderUnitMoment

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

noncomputable def compactTwoHeaderMassFuel : Nat → Nat → Nat → List Nat → Int
  | 0, _, _, _ => 0
  | fuel + 1, a, b, ordinary =>
    (listTerminalMassCompiler a b ordinary : Int) +
      ((compactTwoProtectedMassAssemblies a b ordinary).map (fun term =>
        term.snd * (if term.fst.snd.snd.length < ordinary.length then
          AlternatingSign ((2 + ordinary.length) - (2 + term.fst.snd.snd.length) + 1) *
            compactTwoHeaderMassFuel fuel term.fst.fst term.fst.snd.fst term.fst.snd.snd
        else 0))).sum

theorem compact_two_header_mass_fuel_exact (fuel a b : Nat) (ordinary : List Nat)
    (enough : ordinary.length + 1 ≤ fuel) :
    compactTwoHeaderMassFuel fuel a b ordinary = (listTwoHeaderMass a b ordinary : Int) := by
  induction fuel generalizing a b ordinary with
  | zero => omega
  | succ fuel ih =>
    have evaluations :
        listTwoProtectedMassAssemblySum a b ordinary
          (fun first second state => if state.length < ordinary.length then
            AlternatingSign ((2 + ordinary.length) - (2 + state.length) + 1) *
              compactTwoHeaderMassFuel fuel first second state else 0) =
          listTwoProtectedMassAssemblySum a b ordinary
            (inverseTwoProtectedAssemblyValue (2 + ordinary.length)) := by
      apply list_two_protected_assembly_value_bounded
      intro first second state bounded
      unfold inverseTwoProtectedAssemblyValue
      by_cases smaller : state.length < ordinary.length
      · have different : 2 + state.length ≠ 2 + ordinary.length := by omega
        have stateFuel : state.length + 1 ≤ fuel := by omega
        rw [if_pos smaller, if_neg different, ih first second state stateFuel]
      · have same : 2 + state.length = 2 + ordinary.length := by omega
        rw [if_neg smaller, if_pos same]
    rw [compactTwoHeaderMassFuel, list_terminal_mass_compiler_exact,
      executable_two_protected_mass_assemblies_exact a b ordinary
        (fun first second state => if state.length < ordinary.length then
          AlternatingSign ((2 + ordinary.length) - (2 + state.length) + 1) *
            compactTwoHeaderMassFuel fuel first second state else 0), evaluations]
    have recurrence := two_header_compact_signed_assembly_recurrence a b ordinary
    rw [executable_two_protected_mass_assemblies_exact] at recurrence
    exact recurrence.symm

noncomputable def compactTwoHeaderMass (a b : Nat) (ordinary : List Nat) : Nat :=
  (compactTwoHeaderMassFuel (ordinary.length + 1) a b ordinary).toNat

theorem compact_two_header_mass_exact (a b : Nat) (ordinary : List Nat) :
    compactTwoHeaderMass a b ordinary = listTwoHeaderMass a b ordinary := by
  unfold compactTwoHeaderMass
  rw [compact_two_header_mass_fuel_exact _ a b ordinary (Nat.le_refl _), Int.toNat_natCast]

theorem compact_two_header_mass_fuel_nonnegative (fuel a b : Nat) (ordinary : List Nat)
    (enough : ordinary.length + 1 ≤ fuel) :
    0 ≤ compactTwoHeaderMassFuel fuel a b ordinary := by
  rw [compact_two_header_mass_fuel_exact fuel a b ordinary enough]
  exact Int.natCast_nonneg _

noncomputable def compactCanonicalTwoHeaderMass (a b : Nat) (ordinary : List Nat) : Nat :=
  if a ≤ b then compactTwoHeaderMass a b (sortedMassList ordinary)
  else compactTwoHeaderMass b a (sortedMassList ordinary)

theorem compact_canonical_two_header_mass_exact (a b : Nat) (ordinary : List Nat) :
    compactCanonicalTwoHeaderMass a b ordinary = canonicalTwoHeaderMass a b ordinary := by
  unfold compactCanonicalTwoHeaderMass canonicalTwoHeaderMass
  by_cases ordered : a ≤ b <;>
    simp only [ordered, if_true, if_false, compact_two_header_mass_exact]

theorem compact_second_root_moment_exact (n : Nat) (size : 2 ≤ n) :
    compactCanonicalTwoHeaderMass 1 1 (List.replicate (n - 2) 1) = RootMomentNumber n 2 := by
  rw [compact_canonical_two_header_mass_exact]
  exact (root_moment_two_unit_mass n size).symm

theorem compact_two_header_mass_fuel_stable (firstFuel secondFuel a b : Nat) (ordinary : List Nat)
    (firstEnough : ordinary.length + 1 ≤ firstFuel) (secondEnough : ordinary.length + 1 ≤ secondFuel) :
    compactTwoHeaderMassFuel firstFuel a b ordinary =
      compactTwoHeaderMassFuel secondFuel a b ordinary := by
  rw [compact_two_header_mass_fuel_exact firstFuel a b ordinary firstEnough,
    compact_two_header_mass_fuel_exact secondFuel a b ordinary secondEnough]

end ReducibleFlow.Formal

