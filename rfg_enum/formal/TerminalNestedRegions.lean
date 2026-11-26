module
public import TerminalRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem unique_predecessor_induced_ambient {E : V → V → Prop} {S : V → Prop}
    {e : V} {p v : {v // S v}} (entry : ∀ p q, ¬ S p → S q → E p q → q = e)
    (notEntry : v.val ≠ e) (unique : UniquePredecessor (inducedRelation E S) p v) :
    UniquePredecessor E p.val v.val := by
  classical
  refine ⟨unique.1, fun eq => unique.2.1 (Subtype.ext eq), ?_⟩
  intro q edge
  by_cases inside : S q
  · rcases unique.2.2 ⟨q, inside⟩ edge with atP | atV
    · exact Or.inl (congrArg Subtype.val atP)
    · exact Or.inr (congrArg Subtype.val atV)
  · exact False.elim (notEntry (entry q v.val inside v.property edge))

/-- Initial eligibility inside a proper strong single-entry region must
select the ambient second mark. Thus a nontrivial region cannot avoid
that mark or have it as its entry. -/
theorem two_root_terminal_region_second (vertices : FiniteListing V) {E : V → V → Prop}
    {S : V → Prop} {a b : V} (terminal : TwoRootTerminal E a b)
    (outside : ¬ S a) (e : {v // S v})
    (entry : ∀ p q, ¬ S p → S q → E p q → q = e.val)
    (strong : Strong (inducedRelation E S)) (valid : HUreducible (inducedRelation E S) e)
    (nontrivial : ∃ v : {v // S v}, v ≠ e) : S b ∧ e.val ≠ b := by
  obtain ⟨p, v, notEntry, unique⟩ := finite_hu_eligible
    (subtypeListing vertices S).elements (subtypeListing vertices S).complete (strong e) valid nontrivial
  have notEntryVal : v.val ≠ e.val := fun eq => notEntry (Subtype.ext eq)
  have ambient := unique_predecessor_induced_ambient entry notEntryVal unique
  have notFirst : v.val ≠ a := fun eq => outside (eq ▸ v.property)
  have atB := (two_root_terminal_eligible_mark terminal ambient).resolve_left notFirst
  exact ⟨atB ▸ v.property, fun eq => notEntryVal (atB.trans eq.symm)⟩

theorem two_root_terminal_region_nested (vertices : FiniteListing V) {E : V → V → Prop}
    {S : V → Prop} {a b : V} (terminal : TwoRootTerminal E a b)
    (outside : ¬ S a) (e : {v // S v})
    (entry : ∀ p q, ¬ S p → S q → E p q → q = e.val)
    (strong : Strong (inducedRelation E S)) (valid : HUreducible (inducedRelation E S) e)
    (nontrivial : ∃ v : {v // S v}, v ≠ e) :
    ∃ second : S b, TwoRootTerminal (inducedRelation E S) e ⟨b, second⟩ := by
  classical
  obtain ⟨second, distinct⟩ := two_root_terminal_region_second vertices terminal outside e entry strong valid nontrivial
  refine ⟨second, fun eq => distinct (congrArg Subtype.val eq),
    fun v edge => terminal.loopless v.val edge, strong, ?_, ?_, ?_⟩
  · exact (finite_collapse_iff_hu (subtypeListing vertices S).elements
      (subtypeListing vertices S).complete (strong e)).mpr valid
  · exact (finite_collapse_iff_hu (subtypeListing vertices S).elements
      (subtypeListing vertices S).complete (strong ⟨b, second⟩)).mpr
      (hu_injective_pullback Subtype.val (fun _ _ eq => Subtype.ext eq)
        (fun _ _ edge => edge) (collapse_hu terminal.atSecond))
  · intro v notEntry notSecond
    have vNeA : v.val ≠ a := fun eq => outside (eq ▸ v.property)
    have vNeB : v.val ≠ b := fun eq => notSecond (Subtype.ext eq)
    have vNeE : v.val ≠ e.val := fun eq => notEntry (Subtype.ext eq)
    obtain ⟨p, q, pEdge, qEdge, different⟩ := terminal.ordinary v.val vNeA vNeB
    have pIn : S p := Classical.byContradiction (fun out => vNeE (entry p v.val out v.property pEdge))
    have qIn : S q := Classical.byContradiction (fun out => vNeE (entry q v.val out v.property qEdge))
    exact ⟨⟨p, pIn⟩, ⟨q, qIn⟩, pEdge, qEdge, fun eq => different (congrArg Subtype.val eq)⟩

/-- Every nontrivial SCC after deletion of the first protected root is
itself a smaller two-root terminal at its actual entry and second mark. -/
theorem two_root_terminal_deleted_scc_nested (vertices : FiniteListing V) {E : V → V → Prop}
    {a b t : V} (terminal : TwoRootTerminal E a b) (away : t ≠ a)
    (nontrivial : ∃ v, DeletedSCC E a t v ∧ v ≠ t) :
    ∃ e, ∃ (member : DeletedSCC E a t e) (second : DeletedSCC E a t b),
      e ≠ b ∧ (∀ p q, ¬ DeletedSCC E a t p → DeletedSCC E a t q → E p q → q = e) ∧
      TwoRootTerminal (inducedRelation E (DeletedSCC E a t)) ⟨e, member⟩ ⟨b, second⟩ := by
  classical
  obtain ⟨e, member, _, entry, _⟩ := reducible_scc_header vertices.elements vertices.complete
    (terminal.strong a) terminal.atFirst away
  have outside : ¬ DeletedSCC E a t a := fun inside => inside.1 rfl
  have strong : Strong (inducedRelation E (DeletedSCC E a t)) :=
    fun p q => (reach_induced_iff p q).mpr (deleted_scc_strong p.property q.property)
  have valid := hu_induced ⟨e, member⟩
    (hu_region_restriction (collapse_hu terminal.atFirst) entry outside (terminal.strong a e))
  have more : ∃ v : {v // DeletedSCC E a t v}, v ≠ ⟨e, member⟩ := by
    obtain ⟨v, vIn, different⟩ := nontrivial
    by_cases atEntry : t = e
    · exact ⟨⟨v, vIn⟩, fun eq => different ((congrArg Subtype.val eq).trans atEntry.symm)⟩
    · exact ⟨⟨t, away, sameSCC_refl _ t⟩, fun eq => atEntry (congrArg Subtype.val eq)⟩
  obtain ⟨second, nested⟩ := two_root_terminal_region_nested vertices terminal outside
    ⟨e, member⟩ entry strong valid more
  exact ⟨e, member, second, fun eq => nested.distinct (Subtype.ext eq), entry, nested⟩

theorem two_root_terminal_nontrivial_scc_unique (vertices : FiniteListing V) {E : V → V → Prop}
    {a b t w : V} (terminal : TwoRootTerminal E a b) (tAway : t ≠ a) (wAway : w ≠ a)
    (first : ∃ v, DeletedSCC E a t v ∧ v ≠ t)
    (second : ∃ v, DeletedSCC E a w v ∧ v ≠ w) :
    DeletedSCC E a t = DeletedSCC E a w := by
  obtain ⟨_, _, bFirst, _⟩ := two_root_terminal_deleted_scc_nested vertices terminal tAway first
  obtain ⟨_, _, bSecond, _⟩ := two_root_terminal_deleted_scc_nested vertices terminal wAway second
  have same := sameSCC_trans bFirst.2 (sameSCC_symm bSecond.2)
  funext v
  apply propext
  exact ⟨fun inside => ⟨inside.1, sameSCC_trans (sameSCC_symm same) inside.2⟩,
    fun inside => ⟨inside.1, sameSCC_trans same inside.2⟩⟩

theorem loopless_nonacyclic_deleted_scc {E : V → V → Prop} {a : V}
    (loopless : Loopless E) (nonflat : ¬ Acyclic (deleteVertex E a)) :
    ∃ t, t ≠ a ∧ ∃ v, DeletedSCC E a t v ∧ v ≠ t := by
  classical
  have witness : ∃ p q, deleteVertex E a p q ∧ Reach (deleteVertex E a) q p := by
    apply Classical.byContradiction
    intro absent
    exact nonflat (fun p q edge path => absent ⟨p, q, edge, path⟩)
  obtain ⟨p, q, edge, path⟩ := witness
  exact ⟨p, edge.1, q, ⟨edge.2.1, reach_edge edge, path⟩,
    fun eq => loopless p (eq ▸ edge.2.2)⟩

theorem two_root_terminal_nonflat_nested (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) (nonflat : ¬ Acyclic (deleteVertex E a)) :
    ∃ t e, ∃ (member : DeletedSCC E a t e) (second : DeletedSCC E a t b),
      t ≠ a ∧ e ≠ b ∧
      (∀ p q, ¬ DeletedSCC E a t p → DeletedSCC E a t q → E p q → q = e) ∧
      TwoRootTerminal (inducedRelation E (DeletedSCC E a t)) ⟨e, member⟩ ⟨b, second⟩ ∧
      ∀ w, w ≠ a → (∃ v, DeletedSCC E a w v ∧ v ≠ w) →
        DeletedSCC E a w = DeletedSCC E a t := by
  obtain ⟨t, away, nontrivial⟩ := loopless_nonacyclic_deleted_scc terminal.loopless nonflat
  obtain ⟨e, member, second, distinct, entry, nested⟩ :=
    two_root_terminal_deleted_scc_nested vertices terminal away nontrivial
  exact ⟨t, e, member, second, away, distinct, entry, nested,
    fun w wAway more => two_root_terminal_nontrivial_scc_unique vertices terminal wAway away more nontrivial⟩

end ReducibleFlow.Formal

