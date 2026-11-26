module
public import OeisLabeledCfgFamilies
public import RootedExitBoundaries
public import EquivariantSourceSinkRelabeling

@[expose] public section

/-! The two published fixed-endpoint families. The pointed exit of
A397655 retains its outgoing edges; A397967 has a genuine source and sink. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def OeisExitCfgFamily (V : Type u) (h t : V) :=
  {relation : V → V → Prop // Loopless relation ∧ Flow relation h ∧
    OeisUniqueCycleHeaders relation h ∧ ∀ v, Reach relation v t}

def OeisSourceSinkCfgFamily (V : Type u) (h t : V) :=
  {relation : V → V → Prop // Loopless relation ∧ Flow relation h ∧ Source relation h ∧
    Sink relation t ∧ (∀ v, Reach relation v t) ∧ OeisUniqueCycleHeaders relation h}

def compileOeisExitCfg (vertices : FiniteListing V) {h t : V}
    (graph : OeisExitCfgFamily V h t) : SimpleCoreFamily (RootedExit h t) :=
  let rooted := compileOeisRootedCfg vertices
    (⟨graph.val, graph.property.1, graph.property.2.1, graph.property.2.2.1⟩ : OeisRootedCfgFamily V h)
  ⟨graph.val, graph.property.1, rooted.property.2, graph.property.2.2.2⟩

def extractOeisExitCfg {h t : V} (graph : SimpleCoreFamily (RootedExit h t)) : OeisExitCfgFamily V h t :=
  ⟨graph.val, graph.property.1, graph.property.2.1.1,
    (oeis_unique_cycle_headers_hu_iff graph.property.2.1.1).mpr (collapse_hu graph.property.2.1.2),
    graph.property.2.2⟩

def compileOeisSourceSinkCfg (vertices : FiniteListing V) {h t : V}
    (graph : OeisSourceSinkCfgFamily V h t) : SourceSinkGraph V h t :=
  let rooted := compileOeisRootedCfg vertices
    (⟨graph.val, graph.property.1, graph.property.2.1, graph.property.2.2.2.2.2⟩ : OeisRootedCfgFamily V h)
  ⟨graph.val, graph.property.1, rooted.property.2, graph.property.2.2.1,
    graph.property.2.2.2.1, graph.property.2.2.2.2.1⟩

def extractOeisSourceSinkCfg {h t : V} (graph : SourceSinkGraph V h t) : OeisSourceSinkCfgFamily V h t :=
  ⟨graph.val, graph.property.1, graph.property.2.1.1, graph.property.2.2.1,
    graph.property.2.2.2.1, graph.property.2.2.2.2,
    (oeis_unique_cycle_headers_hu_iff graph.property.2.1.1).mpr (collapse_hu graph.property.2.1.2)⟩

theorem oeis_exit_cfg_compile_extract (vertices : FiniteListing V) {h t : V}
    (graph : SimpleCoreFamily (RootedExit h t)) :
    compileOeisExitCfg vertices (extractOeisExitCfg graph) = graph := Subtype.ext rfl

theorem oeis_exit_cfg_extract_compile (vertices : FiniteListing V) {h t : V}
    (graph : OeisExitCfgFamily V h t) : extractOeisExitCfg (compileOeisExitCfg vertices graph) = graph := Subtype.ext rfl

theorem oeis_source_sink_cfg_compile_extract (vertices : FiniteListing V) {h t : V}
    (graph : SourceSinkGraph V h t) :
    compileOeisSourceSinkCfg vertices (extractOeisSourceSinkCfg graph) = graph := Subtype.ext rfl

theorem oeis_source_sink_cfg_extract_compile (vertices : FiniteListing V) {h t : V}
    (graph : OeisSourceSinkCfgFamily V h t) :
    extractOeisSourceSinkCfg (compileOeisSourceSinkCfg vertices graph) = graph := Subtype.ext rfl

noncomputable def oeisExitCfgListing (vertices : FiniteListing V) (h t : V) :
    FiniteListing (OeisExitCfgFamily V h t) := subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def oeisSourceSinkCfgListing (vertices : FiniteListing V) (h t : V) :
    FiniteListing (OeisSourceSinkCfgFamily V h t) := subtypeListing (relationListing vertices.elements vertices.complete) _

theorem oeis_exit_cfg_original_count (vertices : FiniteListing V) (h t : V) :
    finiteCardinality ⟨oeisExitCfgListing vertices h t⟩ = simpleLabeledCount vertices (RootedExit h t) :=
  cardinality_bijection _ _ (compileOeisExitCfg vertices) extractOeisExitCfg
    (oeis_exit_cfg_extract_compile vertices) (oeis_exit_cfg_compile_extract vertices)

theorem oeis_source_sink_cfg_original_count (vertices : FiniteListing V) (h t : V) :
    finiteCardinality ⟨oeisSourceSinkCfgListing vertices h t⟩ = finiteCardinality ⟨sourceSinkGraphListing vertices h t⟩ :=
  cardinality_bijection _ _ (compileOeisSourceSinkCfg vertices) extractOeisSourceSinkCfg
    (oeis_source_sink_cfg_extract_compile vertices) (oeis_source_sink_cfg_compile_extract vertices)

def oeisFinLastOptionLabels (n : Nat) : LabelIso (Fin (n + 1)) (Option (Fin n)) where
  forward v := if small : v.val < n then some ⟨v.val, small⟩ else none
  backward v := match v with
    | none => ⟨n, Nat.lt_succ_self n⟩
    | some old => ⟨old.val, by have := old.isLt; omega⟩
  left_inverse v := by
    by_cases small : v.val < n
    · simp only [dite_eq_left small]
    · simp only [dite_eq_right small]
      apply Fin.ext
      have bounded := v.isLt
      dsimp only
      omega
  right_inverse v := by
    cases v with
    | none => simp only [dite_eq_right (Nat.lt_irrefl n)]
    | some v => simp only [dite_eq_left v.isLt]

theorem oeis_fin_last_option_entry (n : Nat) :
    (oeisFinLastOptionLabels (n + 1)).forward ⟨0, by omega⟩ = some ⟨0, Nat.zero_lt_succ n⟩ := by
  simp only [oeisFinLastOptionLabels, dite_eq_left (Nat.zero_lt_succ n)]

theorem oeis_fin_last_option_exit (n : Nat) :
    (oeisFinLastOptionLabels n).forward ⟨n, Nat.lt_succ_self n⟩ = none := by
  simp only [oeisFinLastOptionLabels, dite_eq_right (Nat.lt_irrefl n)]

theorem oeis_source_sink_last_label_count (n : Nat) :
    finiteCardinality ⟨sourceSinkGraphListing (finListing (n + 2))
      ⟨0, by omega⟩ ⟨n + 1, by omega⟩⟩ = SourceSinkNumber (n + 2) := by
  let labels := oeisFinLastOptionLabels (n + 1)
  let first := finListing (n + 2)
  let last := optionListing (finListing (n + 1))
  let roots := oeis_fin_last_option_entry n
  let sinks := oeis_fin_last_option_exit (n + 1)
  change finiteCardinality ⟨sourceSinkGraphListing first ⟨0, by omega⟩ ⟨n + 1, by omega⟩⟩ =
    finiteCardinality ⟨freshSourceSinkGraphListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩
  exact cardinality_bijection _ _ (transportSourceSinkGraph labels last roots sinks)
    (transportSourceSinkGraph labels.symm first (label_iso_backward_root labels roots)
      (label_iso_backward_root labels sinks))
    (fun graph => Subtype.ext (transported_relation_roundtrip labels graph.val))
    (fun graph => Subtype.ext (transported_relation_roundtrip labels.symm graph.val))

theorem oeis_rooted_exit_last_label_count (n : Nat) :
    simpleLabeledCount (finListing (n + 2)) (RootedExit ⟨0, by omega⟩ ⟨n + 1, by omega⟩) =
      RootedExitNumber (n + 2) := by
  have different : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by
    intro same
    have values := congrArg Fin.val same
    dsimp only at values
    omega
  have original := labeled_rooted_exit_table_formula (⟨0, by omega⟩ : Fin (n + 2)) ⟨n + 1, by omega⟩ different
  have canonical := rooted_exit_number_table_formula n
  have bounds : n + 2 - 1 = n + 1 ∧ n + 2 - 2 = n := by omega
  rw [bounds.1, bounds.2] at original
  exact Int.ofNat_inj.mp (original.trans canonical.symm)

end ReducibleFlow.Formal

