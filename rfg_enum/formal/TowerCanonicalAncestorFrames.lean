module
public import MarkedTowerReturnMandatoryPopulation

@[expose] public section

/-! Genuine original hierarchy descents generate complete physical ancestor
frames. No existence, nesting or minimum-routing premise is supplied by callers. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def towerAncestorRootFrame (state : MarkedStrongState.{u}) : TowerPhysicalAncestorFrame state 0 where
  region := fun _ _ => True
  header := fun _ => state.header
  representative := fun _ => state.header
  initial := rfl
  initialHeader := rfl
  proper := by intro i bound; omega
  nextRegion := by intro i bound; omega
  nextEntry := by intro i bound; omega
  nextHierarchy := by intro i bound; omega

noncomputable def towerAncestorAppend (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (t e : state.carrier)
    (member : frame.region depth t) (different : t ≠ frame.header depth)
    (entry : ChildRegion state.relation (frame.region depth) (frame.header depth) t e)
    (certificate : EntryHierarchy state.relation
      (ChildRegion state.relation (frame.region depth) (frame.header depth) t) e) :
    TowerPhysicalAncestorFrame state (depth + 1) where
  region := fun i => if i ≤ depth then frame.region i else
    ChildRegion state.relation (frame.region depth) (frame.header depth) t
  header := fun i => if i ≤ depth then frame.header i else e
  representative := fun i => if i < depth then frame.representative i else t
  initial := by simp only [Nat.zero_le, ite_true]; exact frame.initial
  initialHeader := by simp only [Nat.zero_le, ite_true]; exact frame.initialHeader
  proper := by
    intro i bound
    by_cases before : i < depth
    · simpa only [ite_eq_left (show i ≤ depth by omega), ite_eq_left before] using frame.proper i before
    · have same : i = depth := by omega
      subst i
      simpa only [Nat.le_refl, ite_true, Nat.lt_irrefl, ite_false] using And.intro member different
  nextRegion := by
    intro i bound
    by_cases before : i < depth
    · simpa only [ite_eq_left (show i + 1 ≤ depth by omega), ite_eq_left (show i ≤ depth by omega),
        ite_eq_left before] using frame.nextRegion i before
    · have same : i = depth := by omega
      subst i
      simp only [Nat.le_refl, ite_true, Nat.lt_irrefl, ite_false,
        ite_eq_right (show ¬ depth + 1 ≤ depth by omega)]
  nextEntry := by
    intro i bound
    by_cases before : i < depth
    · simpa only [ite_eq_left (show i + 1 ≤ depth by omega), ite_eq_left (show i ≤ depth by omega),
        ite_eq_left before] using frame.nextEntry i before
    · have same : i = depth := by omega
      subst i
      simpa only [Nat.le_refl, ite_true, Nat.lt_irrefl, ite_false,
        ite_eq_right (show ¬ depth + 1 ≤ depth by omega)] using entry
  nextHierarchy := by
    intro i bound
    by_cases before : i < depth
    · simpa only [ite_eq_left (show i + 1 ≤ depth by omega), ite_eq_left (show i ≤ depth by omega),
        ite_eq_left before] using frame.nextHierarchy i before
    · have same : i = depth := by omega
      subst i
      simpa only [Nat.le_refl, ite_true, Nat.lt_irrefl, ite_false,
        ite_eq_right (show ¬ depth + 1 ≤ depth by omega)] using certificate

/-- Every genuine original descent, including singleton and root nodes,
has an actual adjacent frame with the exact terminal region and header. -/
theorem tower_canonical_ancestor_frame_exists (state : MarkedStrongState.{u})
    {S : state.carrier → Prop} {e : state.carrier}
    (path : HierarchyDescent state.relation (fun _ => True) state.header S e) :
    ∃ depth, ∃ frame : TowerPhysicalAncestorFrame state depth,
      frame.region depth = S ∧ frame.header depth = e := by
  induction path with
  | self => exact ⟨0, towerAncestorRootFrame state, rfl, rfl⟩
  | @child P p t e parent member different entry certificate ih =>
    obtain ⟨depth, frame, region, header⟩ := ih
    have oldMember : frame.region depth t := region.symm ▸ member
    have oldDifferent : t ≠ frame.header depth := header.symm ▸ different
    have oldEntry : ChildRegion state.relation (frame.region depth) (frame.header depth) t e := by
      rw [region, header]
      exact entry
    have oldCertificate : EntryHierarchy state.relation
        (ChildRegion state.relation (frame.region depth) (frame.header depth) t) e := by
      rw [region, header]
      exact certificate
    refine ⟨depth + 1, towerAncestorAppend state frame t e oldMember oldDifferent oldEntry oldCertificate, ?_, ?_⟩
    · simp only [towerAncestorAppend, ite_eq_right (show ¬ depth + 1 ≤ depth by omega), region, header]
    · simp only [towerAncestorAppend, ite_eq_right (show ¬ depth + 1 ≤ depth by omega)]

/-- Actual canonical level children obtain their frames from the derived
original hierarchy; no frame witness is required as an input. -/
theorem marked_level_canonical_ancestor_frame (state : MarkedStrongState.{u})
    (q : MarkedLevelVertex state) (different : q ≠ markedLevelLabel state state.header) :
    ∃ depth, ∃ frame : TowerPhysicalAncestorFrame state depth,
      frame.region depth = (fun a => markedLevelLabel state a = q) ∧
      frame.header depth = markedLevelEntry state q :=
  tower_canonical_ancestor_frame_exists state (marked_level_child_original_descent state q different)

end ReducibleFlow.Formal

