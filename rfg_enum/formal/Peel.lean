module
public import PeelSupport

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- The return half of peel sufficiency only needs the common-entry
property.  The top-level escape condition is needed in the other direction. -/
theorem peel_hu_sufficiency {E : V → V → Prop} {S : V → Prop} {b x : {q // S q}}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E)
    (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outer : HUreducible (blockRelation E S) none)
    (inner : HUreducible (returnRelation E S b) (some x)) : HUreducible E x.val := by
  classical
  have quotientComplete : ∀ q, q ∈ vertices.map (blockVertex S) := by
    intro q
    obtain ⟨a, image⟩ := block_vertex_onto ⟨x.val, x.property⟩ q
    exact List.mem_map.mpr ⟨a, complete a, image⟩
  apply cycle_headers_hu
  intro a xs cycle
  let C : V → Prop := fun w => w ∈ xs
  have strongC := cycle_vertices_strong cycle
  by_cases meets : ∃ v, v ∈ xs ∧ S v
  · obtain ⟨v, member, hv⟩ := meets
    let I := imageSet (returnVertex S) C
    have nonempty : ∃ q, I q := ⟨some (⟨v, hv⟩ : {w // S w}), v, member,
      return_vertex_some S ⟨v, hv⟩⟩
    have strongI := strong_image (returnVertex S)
      (fun _ _ edge => return_edge_projection entry edge) strongC
    obtain ⟨q, hq, dominates⟩ := hu_strong_set_header (returnVertices S vertices)
      (return_vertices_complete S vertices complete) inner nonempty strongI
    cases q with
    | none =>
        have dom := dominates (some (⟨v, hv⟩ : {w // S w}))
          ⟨v, member, return_vertex_some S ⟨v, hv⟩⟩
        have pure := return_pure_reach (b := b) (a := x) (w := ⟨v, hv⟩)
          (blockStrong x.val v x.property hv)
        rcases dom with eq | eq | impossible
        · cases eq
        · cases eq
        · exact False.elim (impossible pure)
    | some d =>
        obtain ⟨w, hw, image⟩ := hq
        have same : w = d.val := return_vertex_eq_some.mp image
        have dMem : d.val ∈ xs := same ▸ hw
        refine ⟨d.val, dMem, ?_⟩
        intro w hw
        have imageMember : I (returnVertex S w) := ⟨w, hw, rfl⟩
        by_cases inBlock : S w
        · have dom : Dominates (returnRelation E S b) (some x) (some d)
              (some (⟨w, inBlock⟩ : {q // S q})) := by
            simpa only [return_vertex_some S ⟨w, inBlock⟩] using
              dominates (returnVertex S w) imageMember
          exact (return_dominates_iff entry strong x d ⟨w, inBlock⟩).mpr dom
        · have dom : Dominates (returnRelation E S b) (some x) (some d) none := by
            simpa only [return_vertex_eq_none.mpr inBlock] using
              dominates (returnVertex S w) imageMember
          exact return_external_dominates_lift entry inBlock dom
  · have outside : ∀ v, v ∈ xs → ¬ S v := by
      intro v member hv
      exact meets ⟨v, member, hv⟩
    let I := imageSet (blockVertex S) C
    have startMember := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
    have nonempty : ∃ q, I q := ⟨blockVertex S a, a, startMember, rfl⟩
    have strongI := strong_image (blockVertex S)
      (F := blockRelation E S) (fun p q edge => by
        by_cases same : blockVertex S p = blockVertex S q
        · exact Or.inl same
        · exact Or.inr ⟨same, p, q, rfl, rfl, edge⟩) strongC
    have rootedOuter : HUreducible (blockRelation E S) (blockVertex S x.val) := by
      simpa only [block_vertex_none.mpr x.property] using outer
    obtain ⟨q, hq, dominates⟩ := hu_strong_set_header (vertices.map (blockVertex S))
      quotientComplete rootedOuter nonempty strongI
    cases q with
    | none =>
        obtain ⟨v, member, image⟩ := hq
        exact False.elim (outside v member (block_vertex_none.mp image))
    | some d =>
        obtain ⟨v, member, image⟩ := hq
        have same : v = d.val := block_vertex_eq_some.mp image
        refine ⟨d.val, same ▸ member, ?_⟩
        intro w hw
        exact block_outside_dominates_lift d (dominates (blockVertex S w) ⟨w, hw, rfl⟩)

/-- Reducibility of the original graph transfers to its return block
when every exterior return passes through the old outside root. -/
theorem peel_return_hu_necessity {E : V → V → Prop} {S : V → Prop}
    {b x : {q // S q}} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E)
    (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outsideRoot : ¬ S h)
    (escape : ∀ u v, S u → ¬ S v → E u v → ∀ xs, Path E v xs b.val → h ∈ xs ++ [b.val])
    (original : HUreducible E x.val) : HUreducible (returnRelation E S b) (some x) := by
  classical
  apply cycle_headers_hu
  intro a xs cycle
  obtain ⟨c, cMem⟩ := cycle_some_member cycle
  let P : V → Prop := fun v => returnVertex S v ∈ xs
  let R := inside E P
  let T : V → Prop := SameSCC R c.val
  have cP : P c.val := by simpa only [P, return_vertex_some] using cMem
  have someInT : ∀ w : {q // S q}, some w ∈ xs → T w.val := by
    intro w member
    exact ⟨return_reach_lift_inside entry strong (cycle_vertices_strong cycle _ _ cMem member),
      return_reach_lift_inside entry strong (cycle_vertices_strong cycle _ _ member cMem)⟩
  have inP : ∀ v, T v → P v := fun v member => reach_inside_target member.1 cP
  have strongT : ∀ u v, T u → T v → Reach (inside E T) u v := by
    intro u v hu hv
    apply reach_mono ?_ (scc_class_strong hu hv)
    intro p q edge
    exact ⟨edge.1, edge.2.1, edge.2.2.2.2⟩
  obtain ⟨d, hd, dominates⟩ := hu_strong_set_header vertices complete original
    ⟨c.val, sameSCC_refl R c.val⟩ strongT
  have dInBlock : S d := dominator_on_inside_path c.property
    (blockStrong x.val c.val x.property c.property)
    (dominates c.val (sameSCC_refl R c.val))
  let ds : {q // S q} := ⟨d, dInBlock⟩
  have dMem : some ds ∈ xs := by
    have dP : P ds.val := inP d hd
    change returnVertex S ds.val ∈ xs at dP
    simpa only [return_vertex_some] using dP
  refine ⟨some ds, dMem, ?_⟩
  intro q member
  cases q with
  | some w =>
      exact (return_dominates_iff entry strong x ds w).mp (dominates w.val (someInT w member))
  | none =>
      obtain ⟨q, qMem, back⟩ := closed_walk_outgoing_edge cycle.walk cycle.nonempty member
      have bMem : some b ∈ xs := by
        cases q with
        | none => exact False.elim back
        | some q =>
            have same : q = b := back
            simpa only [same] using qMem
      have bT := someInT b bMem
      obtain ⟨q, qMem, exitEdge⟩ := closed_walk_incoming_edge cycle.walk cycle.nonempty member
      have hT : T h := by
        cases q with
        | none => exact False.elim exitEdge
        | some u =>
            obtain ⟨v, outside, edge⟩ := exitEdge
            have uT := someInT u qMem
            obtain ⟨ps, path, clean⟩ := exit_return_segment entry outside (strong v b.val)
            have cover : ∀ w, w ∈ ps ++ [b.val] → P w := by
              intro w mem
              rcases (show w ∈ ps ∨ w = b.val by simpa using mem) with mem | eq
              · simpa only [P, return_vertex_eq_none.mpr (clean w mem)] using member
              · subst w
                simpa only [P, return_vertex_some] using bMem
            have pathIn := walk_inside_of_vertices (path_to_walk path) cover
            obtain ⟨pre, post, first, second, _⟩ := walk_split pathIn
              (escape u.val v u.property outside edge ps path)
            have vP : P v := by simpa only [P, return_vertex_eq_none.mpr outside] using member
            have toV : Reach R c.val v := .tail uT.1 ⟨inP u.val uT, vP, edge⟩
            exact ⟨reach_trans toV (walk_to_reach first),
              reach_trans (walk_to_reach second) bT.2⟩
      exact return_root_dominates_exit entry strong outsideRoot escape (dominates h hT)

/-- Complete peel equivalence for literal reduction sequences.  Every
finiteness and flow hypothesis for the two transformed graphs is proved. -/
theorem peel_reducible_iff {E : V → V → Prop} {S : V → Prop}
    {b x : {q // S q}} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E)
    (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outsideRoot : ¬ S h)
    (escape : ∀ u v, S u → ¬ S v → E u v → ∀ xs, Path E v xs b.val → h ∈ xs ++ [b.val]) :
    T1T2Collapse E x.val ↔
      T1T2Collapse (blockRelation E S) none ∧
      T1T2Collapse (returnRelation E S b) (some x) := by
  constructor
  · intro reducible
    have outer := strong_block_quotient_reducible vertices complete ⟨x.val, x.property⟩
      blockStrong (strong x.val) reducible
    have outerRoot : T1T2Collapse (blockRelation E S) none := by
      simpa only [block_vertex_none.mpr x.property] using outer
    have innerHu := peel_return_hu_necessity vertices complete entry strong blockStrong
      outsideRoot escape (collapse_hu reducible)
    have inner := (finite_collapse_iff_hu (returnVertices S vertices)
      (return_vertices_complete S vertices complete)
      (return_flow (b := b) (x := x) strong blockStrong outsideRoot)).mpr innerHu
    exact ⟨outerRoot, inner⟩
  · rintro ⟨outer, inner⟩
    exact (finite_collapse_iff_hu vertices complete (strong x.val)).mpr
      (peel_hu_sufficiency vertices complete entry strong blockStrong
        (collapse_hu outer) (collapse_hu inner))

/-- Manuscript-facing theorem: choose the genuine entry of a complete
top-level SCC of `E-h`, then peel works at every vertex of that block.
In particular it includes every non-header vertex in the stated theorem. -/
theorem top_block_peel {E : V → V → Prop} {h t : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (original : T1T2Collapse E h) (different : t ≠ h) :
    ∃ b : {q // DeletedSCC E h t q},
      (∀ u v, ¬ DeletedSCC E h t u → DeletedSCC E h t v → E u v → v = b.val) ∧
      ∀ x : {q // DeletedSCC E h t q},
        T1T2Collapse E x.val ↔
          T1T2Collapse (blockRelation E (DeletedSCC E h t)) none ∧
          T1T2Collapse (returnRelation E (DeletedSCC E h t) b) (some x) := by
  obtain ⟨k, hk, _, entry, _⟩ := reducible_scc_header vertices complete
    (strong h) original different
  let b : {q // DeletedSCC E h t q} := ⟨k, hk⟩
  refine ⟨b, entry, ?_⟩
  intro x
  apply peel_reducible_iff vertices complete entry strong
    (fun _ _ ha hb => deleted_scc_strong ha hb) (fun member => member.1 rfl)
  intro u v hu hv edge xs path
  exact (top_block_escape entry hk hu hv edge path).2

end ReducibleFlow.Formal

