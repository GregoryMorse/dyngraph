module
public import FlatMarkedP2WholeNativeCount

@[expose] public section

/-! Exact P2bM root-shooter marginals: the source bit is forced precisely when
its only target is the physical return; otherwise its two choices have equal
whole cardinality. This is a literal shooter-subset count. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def flatMarkedP2RootShooterListing {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FixedSourceMarkedSinkDAG V r) (shot : Bool) :=
  subtypeListing (flatMarkedP2ShooterListing vertices r graph)
    (fun bits => if shot then bits.val (.inl ()) else ¬ bits.val (.inl ()))

theorem flat_marked_P2_root_shooter_WHOLE_literal_count {V : Type u}
    (vertices : FiniteListing V) (r : V) (graph : FixedSourceMarkedSinkDAG V r) :
    let base := 2 ^ ((sumListing unitListing vertices).elements.length -
      selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val.val) -
      graphMonopolyCount vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r - 1)
    finiteCardinality ⟨flatMarkedP2RootShooterListing vertices r graph true⟩ = base ∧
      finiteCardinality ⟨flatMarkedP2RootShooterListing vertices r graph false⟩ =
        (if OnlyOutputNeighbor graph.val.val.val (.inr r) (.inl ()) then 0 else base) := by
  let all := sumListing unitListing vertices
  let E := graph.val.val.val
  let base := 2 ^ (all.elements.length - selectionSize all.elements (Sink E) -
    graphMonopolyCount vertices (fun a b => E (.inr a) (.inr b)) r - 1)
  let covers := flatMarkedP2ShooterListing vertices r graph
  let on := flatMarkedP2RootShooterListing vertices r graph true
  let off := flatMarkedP2RootShooterListing vertices r graph false
  have split : finiteCardinality ⟨covers⟩ = finiteCardinality ⟨on⟩ + finiteCardinality ⟨off⟩ :=
    cardinality_predicate_split ⟨covers⟩ (fun bits => bits.val (.inl ())) ⟨on⟩ ⟨off⟩
  have total := flat_marked_P2_forced_shooter_literal_count vertices r graph
  change finiteCardinality ⟨covers⟩ = base * (if OnlyOutputNeighbor E (.inr r) (.inl ()) then 1 else 2) at total
  change finiteCardinality ⟨on⟩ = base ∧ finiteCardinality ⟨off⟩ =
    (if OnlyOutputNeighbor E (.inr r) (.inl ()) then 0 else base)
  by_cases forced : OnlyOutputNeighbor E (.inr r) (.inl ())
  · have zero : finiteCardinality ⟨off⟩ = 0 := cardinality_empty ⟨off⟩ (fun bits =>
      bits.property (bits.val.property (.inl ()) (Or.inr forced)))
    rw [ite_eq_left forced,Nat.mul_one] at total
    rw [ite_eq_left forced]
    exact ⟨by omega,zero⟩
  · have notSink : ¬ Sink E (.inl ()) := by
      intro sink
      obtain ⟨a,source,reached⟩ := dag_source_reaches all graph.val.val.property (.inr r)
      have same := (graph.val.property a).mp source
      rw [same] at reached
      have impossible := reach_from_sink_eq sink reached
      cases impossible
    let flip : CoverPredicate (fun v => Sink E v ∨ OnlyOutputNeighbor E (.inr r) v) →
        CoverPredicate (fun v => Sink E v ∨ OnlyOutputNeighbor E (.inr r) v) := fun bits =>
      ⟨fun v => if v = .inl () then ¬ bits.val v else bits.val v,by
        intro v required
        have away : v ≠ .inl () := by
          intro same
          subst v
          exact required.elim notSink forced
        exact (ite_eq_right away).symm ▸ bits.property v required⟩
    have twice : ∀ bits, flip (flip bits) = bits := by
      intro bits
      apply Subtype.ext
      funext v
      by_cases same : v = .inl () <;> simp [flip,same]
    have equal : finiteCardinality ⟨on⟩ = finiteCardinality ⟨off⟩ :=
      cardinality_bijection ⟨on⟩ ⟨off⟩
        (fun bits => ⟨flip bits.val,by simpa [flip] using bits.property⟩)
        (fun bits => ⟨flip bits.val,by simpa [flip] using bits.property⟩)
        (fun bits => Subtype.ext (twice bits.val)) (fun bits => Subtype.ext (twice bits.val))
    rw [ite_eq_right forced] at total
    rw [ite_eq_right forced]
    exact ⟨by omega,by omega⟩

end ReducibleFlow.Formal

