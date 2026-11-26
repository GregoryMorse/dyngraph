module
public import MarkedLevelSccQuotient

@[expose] public section

/-! Whole one-level conjunction on the ACTUAL simultaneous SCC quotient.
Children are indexed once by quotient SCCs, not by repeated physical
representatives. Proper interior marks enter their actual return graph. -/
namespace ReducibleFlow.Formal
universe u

def MarkedLevelRoots (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Prop :=
  ∃ x, state.marks x ∧ markedLevelLabel state x = q

def MarkedLevelFatChild (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Prop :=
  (∃ a b, markedLevelLabel state a = q ∧ markedLevelLabel state b = q ∧ a ≠ b) ∧
    ∃ x, state.marks x ∧ markedLevelLabel state x = q

theorem marked_level_child_entry_different (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) : markedLevelEntry state q ≠ state.header := by
  intro same
  exact different ((marked_level_entry_spec state q).1.symm.trans (congrArg (markedLevelLabel state) same))

theorem marked_level_child_region (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) :
    (fun a => markedLevelLabel state a = q) =
      DeletedSCC state.relation state.header (markedLevelEntry state q) := by
  have region := marked_level_child_fiber state (markedLevelEntry state q)
    (marked_level_child_entry_different state q different)
  rw [(marked_level_entry_spec state q).1] at region
  exact region

noncomputable def markedLevelChildBlock (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) : MarkedPeelBlock state := by
  have region := marked_level_child_region state q different
  have entry := (marked_level_entry_spec state q).2.1
  have sccEntry : ∀ a d, ¬ DeletedSCC state.relation state.header (markedLevelEntry state q) a →
      DeletedSCC state.relation state.header (markedLevelEntry state q) d → state.relation a d →
      d = markedLevelEntry state q := by rw [← region]; exact entry
  refine ⟨(fun a => markedLevelLabel state a = q),
    ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩,
    (fun member => different member.symm), entry, ?_, ?_⟩
  · intro a b ha hb
    have path := (marked_level_partition state).fibers a b (ha.trans hb.symm)
    rw [ha] at path
    exact path
  · intro a d ha hd edge xs path
    have aIn := (Iff.of_eq (congrFun region a)).mp ha
    have dOut : ¬ DeletedSCC state.relation state.header (markedLevelEntry state q) d :=
      fun member => hd ((Iff.of_eq (congrFun region d)).mpr member)
    exact (top_block_escape sccEntry
      ⟨marked_level_child_entry_different state q different, sameSCC_refl _ _⟩ aIn dOut edge path).2

theorem marked_level_mark_peel_iff (state : MarkedStrongState.{u}) (x : state.carrier)
    (different : x ≠ state.header) :
    T1T2Collapse state.relation x ↔
      T1T2Collapse (markedLevelRelation state) (markedLevelLabel state x) ∧
        (x ≠ markedLevelEntry state (markedLevelLabel state x) →
          T1T2Collapse (returnRelation state.relation
            (fun a => markedLevelLabel state a = markedLevelLabel state x)
            ⟨markedLevelEntry state (markedLevelLabel state x), (marked_level_entry_spec state _).1⟩)
            (some ⟨x, rfl⟩)) := by
  have qDifferent : markedLevelLabel state x ≠ markedLevelLabel state state.header :=
    fun same => different ((marked_level_root_fiber state x).mp same)
  let block := markedLevelChildBlock state (markedLevelLabel state x) qDifferent
  have entryIff := marked_level_entry_validity_iff state (markedLevelLabel state x)
  have quotientIff := common_entry_header_quotient_iff state.vertices block.entry state.header
    block.commonEntry state.strong block.strong block.outsideHeader state.headerValid
  constructor
  · intro valid
    have full := quotient_reducible state.vertices.elements state.vertices.complete
      (fun q => ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩)
      (marked_level_partition state).fibers (state.strong x) valid
    refine ⟨full, ?_⟩
    intro _
    exact ((peel_reducible_iff state.vertices.elements state.vertices.complete
      block.commonEntry state.strong block.strong block.outsideHeader block.escape).mp valid).2
  · rintro ⟨outer, inner⟩
    have entryValid := entryIff.mpr outer
    by_cases isEntry : x = markedLevelEntry state (markedLevelLabel state x)
    · exact isEntry.symm ▸ entryValid
    · exact (peel_reducible_iff state.vertices.elements state.vertices.complete
        block.commonEntry state.strong block.strong block.outsideHeader block.escape).mpr
        ⟨quotientIff.mp entryValid, inner isEntry⟩

/-- All physical marked validities equal the simultaneous flat-level
conditions AND the return conditions for exactly the marked fat children. -/
theorem marked_level_joint_conjunction (state : MarkedStrongState.{u}) :
    state.AllMarksValid ↔
      (∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q) ∧
        ∀ q, ∀ different : q ≠ markedLevelLabel state state.header,
          MarkedLevelFatChild state q → ((markedLevelChildBlock state q different).returnState state).AllMarksValid := by
  constructor
  · intro all
    constructor
    · rintro q ⟨x, marked, same⟩
      have valid := quotient_reducible state.vertices.elements state.vertices.complete
        (fun r => ⟨markedLevelEntry state r, (marked_level_entry_spec state r).1⟩)
        (marked_level_partition state).fibers (state.strong x) (all x marked)
      exact same ▸ valid
    · intro q different _
      exact ((marked_level_peel_states_iff state (markedLevelChildBlock state q different)).mp all).2
  · rintro ⟨outer, children⟩ x marked
    by_cases root : x = state.header
    · exact root.symm ▸ state.headerValid
    · apply (marked_level_mark_peel_iff state x root).mpr
      refine ⟨outer (markedLevelLabel state x) ⟨x, marked, rfl⟩, ?_⟩
      intro nonentry
      have different : markedLevelLabel state x ≠ markedLevelLabel state state.header :=
        fun same => root ((marked_level_root_fiber state x).mp same)
      have fat : MarkedLevelFatChild state (markedLevelLabel state x) :=
        ⟨⟨x, markedLevelEntry state (markedLevelLabel state x), rfl,
          (marked_level_entry_spec state _).1, nonentry⟩, x, marked, rfl⟩
      exact children (markedLevelLabel state x) different fat (some ⟨x, rfl⟩)
        ⟨marked, fun same => nonentry (congrArg Subtype.val same)⟩

/-- Stopping an entry mark loses no physical validity condition:
its return graph is already valid at that same physical entry. -/
theorem marked_level_return_all_physical_marks_iff (state : MarkedStrongState.{u})
    (q : MarkedLevelVertex state) (different : q ≠ markedLevelLabel state state.header) :
    ((markedLevelChildBlock state q different).returnState state).AllMarksValid ↔
      ∀ x : {a // markedLevelLabel state a = q}, state.marks x.val →
        T1T2Collapse (returnRelation state.relation (fun a => markedLevelLabel state a = q)
          ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩) (some x) := by
  let block := markedLevelChildBlock state q different
  constructor
  · intro all x marked
    by_cases entry : x = block.entry
    · exact entry.symm ▸ (block.returnState state).headerValid
    · exact all (some x) ⟨marked, entry⟩
  · intro all x marked
    cases x with
    | none => exact False.elim marked
    | some x => exact all x marked.1

theorem marked_level_return_child_rank_lt (state : MarkedStrongState.{u})
    (context : MarkedReturnContext state) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) (fat : MarkedLevelFatChild state q) :
    ((markedLevelChildBlock state q different).returnState state).vertices.elements.length - 1 <
      state.vertices.elements.length - 1 := by
  rw [marked_peel_return_vertex_count]
  have region := marked_level_child_region state q different
  have sccFat : ∃ a b, DeletedSCC state.relation state.header (markedLevelEntry state q) a ∧
      DeletedSCC state.relation state.header (markedLevelEntry state q) b ∧ a ≠ b := by
    obtain ⟨a, b, ha, hb, different⟩ := fat.1
    exact ⟨a, b, (Iff.of_eq (congrFun region a)).mp ha,
      (Iff.of_eq (congrFun region b)).mp hb, different⟩
  have bound := marked_return_fat_top_physical_size_lt state context (markedLevelEntry state q) sccFat
  rw [← region] at bound
  change (subtypeListing state.vertices (fun a => markedLevelLabel state a = q)).elements.length + 1 - 1 < _
  omega

end ReducibleFlow.Formal

