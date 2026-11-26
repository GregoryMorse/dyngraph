module
public import FlatMarkedConePortalBitCount

@[expose] public section

/-! Genuine all-order native count for the WHOLE fixed-core shell fiber. -/
namespace ReducibleFlow.Formal
universe u
variable {L P : Type u}

theorem flat_marked_limbo_general_native_count (limbos : FiniteListing L) (pool : FiniteListing P) :
    finiteCardinality ⟨flatMarkedLimboListing limbos pool⟩ =
      flatMarkedLimboNative limbos.elements.length pool.elements.length := by
  rw [flat_marked_limbo_source_sink_count limbos pool]
  unfold flatMarkedLimboNative NatPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  dsimp only
  rw [dag_source_sink_table_exact, Int.toNat_natCast, dag_source_sink_count_by_size]

/-- Executable product; the portal branch subtracts one precisely for
empty limbo. All three factors have whole-family count proofs. -/
def flatMarkedFixedCoreShellNative (coneSize gamma poolSize : Nat) : Nat :=
  (flatMarkedConeNative coneSize).toNat * flatMarkedLimboNative gamma poolSize *
    (2 ^ poolSize - (if gamma = 0 then 1 else 0))

theorem flat_marked_fixed_core_shell_native_count {L P : Type} (n : Nat) (limbos : FiniteListing L)
    (cores : FiniteListing P) {entry focus : P} (core : FlatStrongGraph P entry)
    (valid : T1T2Collapse core.val focus) :
    finiteCardinality ⟨flatMarkedFixedCoreShellListing (sumListing unitListing (finListing n))
      limbos cores (portal := .inl ()) core valid⟩ =
    flatMarkedFixedCoreShellNative (n + 1) limbos.elements.length
      (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p)).elements.length := by
  rw [flat_marked_fixed_core_shell_whole_count (sumListing unitListing (finListing n)) limbos cores core valid,
    flat_marked_cone_native_nat_count n, flat_marked_limbo_general_native_count]
  rfl

theorem flat_marked_fixed_core_pool_positive (cores : FiniteListing P) {entry focus : P}
    (core : FlatStrongGraph P entry) :
    0 < (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p)).elements.length :=
  finite_listing_positive _ ⟨entry, Or.inl rfl⟩

theorem flat_marked_fixed_core_shell_native_empty_limbo (coneSize poolSize : Nat) :
    flatMarkedFixedCoreShellNative coneSize 0 poolSize =
      (flatMarkedConeNative coneSize).toNat * (2 ^ poolSize - 1) := by
  simp [flatMarkedFixedCoreShellNative, flat_marked_limbo_native_empty]

end ReducibleFlow.Formal

