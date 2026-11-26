module
public import PointedRootReachNativeBurnside
public import RationalSeriesNormalization

@[expose] public section

/-! Literal _unlabeled_ogf enumerate/values/sum/factorial/Fraction port.
The whole native rooted-reach input proves every denominator1 assertion
and exact _to_ints output, all orders including the empty graph row. -/
namespace ReducibleFlow.Formal
variable {V : Type}

def unlabeledOgfSource (data : List GgfWordTable) : List Rat :=
  data.mapIdx (fun n table => mkRat (table.map Prod.snd).sum (Factorial n))

theorem unlabeled_ogf_source_length (data : List GgfWordTable) :
    (unlabeledOgfSource data).length = data.length := List.length_mapIdx

theorem unlabeled_ogf_source_whole_getter (data : List GgfWordTable) (row : Nat) (bounded : row < data.length) :
    (unlabeledOgfSource data).getD row 0 = mkRat ((data.getD row []).map Prod.snd).sum (Factorial row) := by
  unfold unlabeledOgfSource
  rw [← List.getElem_eq_getD (h := by rw [List.length_mapIdx]; exact bounded),
    List.getElem_mapIdx, List.getElem_eq_getD]

theorem entry_reach_native_whole_fraction_orbit_count (vertices : FiniteListing V) (loops : Bool) (bound : Nat)
    (bounded : vertices.elements.length < bound + 1) :
    mkRat (((pointedRootReachGgfSource loops bound).getD vertices.elements.length []).map Prod.snd).sum
      (Factorial vertices.elements.length) = (entryReachOrbitCount vertices loops : Int) := by
  rw [entry_reach_native_whole_values_burnside_sum vertices loops bound bounded,
    entry_reach_whole_burnside_numerator_exact, Int.natCast_mul]
  simpa only [Nat.one_mul] using (Rat.mkRat_mul_right (n := (entryReachOrbitCount vertices loops : Int)) (d := 1)
    (factorial_nonzero vertices.elements.length)).trans (mk_rat_integer _)

theorem entry_reach_unlabeled_ogf_whole_orbit_getter (vertices : FiniteListing V) (loops : Bool) (bound : Nat)
    (bounded : vertices.elements.length < bound + 1) :
    (unlabeledOgfSource (pointedRootReachGgfSource loops bound)).getD vertices.elements.length 0 =
      (entryReachOrbitCount vertices loops : Int) := by
  rw [unlabeled_ogf_source_whole_getter _ _ (by rw [pointed_root_reach_ggf_source_length]; exact bounded)]
  exact entry_reach_native_whole_fraction_orbit_count vertices loops bound bounded

theorem entry_reach_unlabeled_ogf_whole_assert_integral (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    ((unlabeledOgfSource (pointedRootReachGgfSource loops bound)).getD row 0).den = 1 := by
  have counted := entry_reach_unlabeled_ogf_whole_orbit_getter (finListing row) loops bound
    (by rw [fin_listing_length]; exact bounded)
  rw [fin_listing_length] at counted
  rw [counted, Rat.den_intCast]

def unlabeledOgfToIntsSource (fractions : List Rat) : List Int := fractions.map Rat.num

theorem entry_reach_unlabeled_ogf_every_member_integral (loops : Bool) (bound : Nat)
    (value : Rat) (member : value ∈ unlabeledOgfSource (pointedRootReachGgfSource loops bound)) : value.den = 1 := by
  obtain ⟨index, valid, same⟩ := List.mem_iff_getElem.mp member
  have bounded : index < bound + 1 := by
    rw [unlabeled_ogf_source_length, pointed_root_reach_ggf_source_length] at valid
    exact valid
  have exactValue : value = (unlabeledOgfSource (pointedRootReachGgfSource loops bound)).getD index 0 :=
    same.symm.trans (List.getElem_eq_getD 0 (h := valid))
  rw [exactValue]
  exact entry_reach_unlabeled_ogf_whole_assert_integral loops bound index bounded

theorem entry_reach_unlabeled_to_ints_whole_orbit_getter (vertices : FiniteListing V) (loops : Bool) (bound : Nat)
    (bounded : vertices.elements.length < bound + 1) :
    (unlabeledOgfToIntsSource (unlabeledOgfSource (pointedRootReachGgfSource loops bound))).getD vertices.elements.length 0 =
      (entryReachOrbitCount vertices loops : Int) := by
  have within : vertices.elements.length < (unlabeledOgfSource (pointedRootReachGgfSource loops bound)).length := by
    rw [unlabeled_ogf_source_length, pointed_root_reach_ggf_source_length]
    exact bounded
  unfold unlabeledOgfToIntsSource
  rw [← List.getElem_eq_getD (h := by rw [List.length_map]; exact within), List.getElem_map,
    List.getElem_eq_getD, entry_reach_unlabeled_ogf_whole_orbit_getter vertices loops bound bounded,
    Rat.num_intCast]

theorem entry_reach_unlabeled_to_ints_whole_rooted_getter (vertices : FiniteListing V) (h : V) (loops : Bool) (bound : Nat)
    (bounded : vertices.elements.length < bound + 1) :
    (unlabeledOgfToIntsSource (unlabeledOgfSource (pointedRootReachGgfSource loops bound))).getD vertices.elements.length 0 =
      ((rootedGraphFamilyOrbitListing vertices h (fun E => sccSourceLoopFamily loops E ∧ Flow E h)).elements.length : Int) := by
  rw [entry_reach_unlabeled_to_ints_whole_orbit_getter vertices loops bound bounded]
  exact congrArg (fun n : Nat => (n : Int)) (entry_reach_whole_rooted_orbit_count vertices h loops)

theorem entry_reach_unlabeled_whole_empty_count (loops : Bool) : entryReachOrbitCount (finListing 0) loops = 0 := by
  have noOrbit : ∀ orbit : GroupActionOrbit (entryReachGraphAction (Fin 0) loops), False := by
    intro orbit
    obtain ⟨graph, _⟩ := group_action_orbit_has_representative (entryReachGraphAction (Fin 0) loops) orbit
    exact Fin.elim0 graph.fst
  unfold entryReachOrbitCount
  rw [finite_listing_empty _ noOrbit]
  rfl

theorem entry_reach_unlabeled_to_ints_whole_empty_getter (loops : Bool) (bound : Nat) :
    (unlabeledOgfToIntsSource (unlabeledOgfSource (pointedRootReachGgfSource loops bound))).getD 0 0 = 0 := by
  have counted := entry_reach_unlabeled_to_ints_whole_orbit_getter (finListing 0) loops bound
    (by rw [fin_listing_length]; exact Nat.zero_lt_succ _)
  rw [fin_listing_length, entry_reach_unlabeled_whole_empty_count, Int.natCast_zero] at counted
  exact counted

end ReducibleFlow.Formal

