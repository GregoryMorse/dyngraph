module
public import ReturnBase

@[expose] public section

/-! Actual marked-block step required by level conjunction/core reduction.
An entry mark stops at the quotient; a proper interior mark also requires
its return block. All physical marks are retained in the quotient image,
and clean-block contraction preserves their joint validity in BOTH ways. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def MarkedBlockQuotientRoots (S marks : V → Prop) (q : Option {v // ¬ S v}) : Prop :=
  ∃ x, marks x ∧ blockVertex S x = q

theorem common_entry_header_quotient_iff (vertices : FiniteListing V)
    {E : V → V → Prop} {S : V → Prop} (b : {v // S v}) (h : V)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E) (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outside : ¬ S h) (original : T1T2Collapse E h) :
    T1T2Collapse E b.val ↔ T1T2Collapse (blockRelation E S) none := by
  constructor
  · intro valid
    have quotient := strong_block_quotient_reducible vertices.elements vertices.complete ⟨b.val, b.property⟩
      blockStrong (strong b.val) valid
    simpa only [block_vertex_none.mpr b.property] using quotient
  · intro quotient
    have inner := (return_base_reducible vertices.elements vertices.complete entry strong blockStrong outside original).1
    exact (finite_collapse_iff_hu vertices.elements vertices.complete (strong b.val)).mpr
      (peel_hu_sufficiency vertices.elements vertices.complete entry strong blockStrong (collapse_hu quotient) (collapse_hu inner))

theorem common_entry_outside_quotient_iff (vertices : FiniteListing V)
    {E : V → V → Prop} {S : V → Prop} (b : {v // S v}) (h root : V)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E) (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outside : ¬ S h) (original : T1T2Collapse E h) (rootOutside : ¬ S root) :
    T1T2Collapse E root ↔ T1T2Collapse (blockRelation E S) (blockVertex S root) := by
  constructor
  · intro valid
    exact strong_block_quotient_reducible vertices.elements vertices.complete ⟨b.val, b.property⟩ blockStrong (strong root) valid
  · intro quotient
    exact common_entry_unquotient_reducible vertices.elements vertices.complete entry rootOutside (strong root)
      (hu_region_restriction (collapse_hu original) entry outside (strong h b.val)) quotient

theorem marked_common_entry_peel_iff (vertices : FiniteListing V)
    {E : V → V → Prop} {S : V → Prop} (b : {v // S v}) (h : V) (marks : V → Prop)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E) (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outside : ¬ S h) (original : T1T2Collapse E h)
    (escape : ∀ a d, S a → ¬ S d → E a d → ∀ xs, Path E d xs b.val → h ∈ xs ++ [b.val]) :
    (∀ x, marks x → T1T2Collapse E x) ↔
      (∀ q, MarkedBlockQuotientRoots S marks q → T1T2Collapse (blockRelation E S) q) ∧
        ∀ x : {v // S v}, marks x.val → x ≠ b → T1T2Collapse (returnRelation E S b) (some x) := by
  constructor
  · intro all
    constructor
    · intro q selected
      obtain ⟨x, marked, same⟩ := selected
      rw [← same]
      exact strong_block_quotient_reducible vertices.elements vertices.complete ⟨b.val, b.property⟩ blockStrong (strong x) (all x marked)
    · intro x marked _
      exact ((peel_reducible_iff vertices.elements vertices.complete entry strong blockStrong outside escape).mp (all x.val marked)).2
  · rintro ⟨quotient, interiors⟩ x marked
    have outer := quotient (blockVertex S x) ⟨x, marked, rfl⟩
    by_cases member : S x
    · let interior : {v // S v} := ⟨x, member⟩
      by_cases isEntry : interior = b
      · have same : x = b.val := congrArg Subtype.val isEntry
        rw [same]
        exact (common_entry_header_quotient_iff vertices b h entry strong blockStrong outside original).mpr
          (by simpa only [block_vertex_none.mpr member] using outer)
      · exact (peel_reducible_iff vertices.elements vertices.complete entry strong blockStrong outside escape).mpr
          ⟨by simpa only [block_vertex_none.mpr member] using outer, interiors interior marked isEntry⟩
    · exact (common_entry_outside_quotient_iff vertices b h x entry strong blockStrong outside original member).mpr outer

theorem marked_clean_block_quotient_iff (vertices : FiniteListing V)
    {E : V → V → Prop} {S : V → Prop} (b : {v // S v}) (h : V) (marks : V → Prop)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E) (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outside : ¬ S h) (original : T1T2Collapse E h) (clean : ∀ x, S x → ¬ marks x) :
    (∀ x, marks x → T1T2Collapse E x) ↔
      ∀ q, MarkedBlockQuotientRoots S marks q → T1T2Collapse (blockRelation E S) q := by
  constructor
  · intro all q selected
    obtain ⟨x, marked, same⟩ := selected
    rw [← same]
    exact (common_entry_outside_quotient_iff vertices b h x entry strong blockStrong outside original
      (fun member => clean x member marked)).mp (all x marked)
  · intro all x marked
    exact (common_entry_outside_quotient_iff vertices b h x entry strong blockStrong outside original
      (fun member => clean x member marked)).mpr (all (blockVertex S x) ⟨x, marked, rfl⟩)

theorem actual_top_block_marked_peel (vertices : FiniteListing V) {E : V → V → Prop} {h t : V}
    (strong : Strong E) (original : T1T2Collapse E h) (different : t ≠ h) (marks : V → Prop) :
    ∃ b : {v // DeletedSCC E h t v},
      (∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b.val) ∧
      ((∀ x, marks x → T1T2Collapse E x) ↔
        (∀ q, MarkedBlockQuotientRoots (DeletedSCC E h t) marks q →
          T1T2Collapse (blockRelation E (DeletedSCC E h t)) q) ∧
          ∀ x : {v // DeletedSCC E h t v}, marks x.val → x ≠ b →
            T1T2Collapse (returnRelation E (DeletedSCC E h t) b) (some x)) := by
  obtain ⟨b, entry, _⟩ := top_block_peel vertices.elements vertices.complete strong original different
  refine ⟨b, entry, marked_common_entry_peel_iff vertices b h marks entry strong
    (fun _ _ first second => deleted_scc_strong first second) (fun member => member.1 rfl) original ?_⟩
  intro a d first second edge xs path
  exact (top_block_escape entry b.property first second edge path).2

end ReducibleFlow.Formal

