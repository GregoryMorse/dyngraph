module

public import LNF.Reducible.DeletionBackSaturation

public section

/-! Path confinement for the remaining enclosing-entry case. Minimum DFS
rank localizes a return to a tree ancestor. An original direct loop child
therefore cannot reach a proper tree ancestor before its loop parent. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem reach_first_outside {edge : V → V → Prop} {region : V → Prop} {a b : V}
    (initial : region a) (outside : ¬ region b) (walk : Reach edge a b) :
    ∃ source target, region source ∧ Reach (inside edge region) a source ∧ edge source target ∧ ¬ region target := by
  classical
  have cases : (region b ∧ Reach (inside edge region) a b) ∨
      ∃ source target, region source ∧ Reach (inside edge region) a source ∧ edge source target ∧ ¬ region target := by
    clear outside
    induction walk with
    | refl => exact Or.inl ⟨initial, Reach.refl⟩
    | @tail source target history step ih =>
        rcases ih with ⟨previous, retained⟩ | stopped
        · by_cases allowed : region target
          · exact Or.inl ⟨allowed, Reach.tail retained ⟨previous, allowed, step⟩⟩
          · exact Or.inr ⟨source, target, previous, retained, step, allowed⟩
        · exact Or.inr stopped
  exact cases.resolve_left (fun allowed => outside allowed.1)

omit [DecidableEq V] in
theorem reach_pre_minimum_split (J : Jungle V) (edge : V → V → Prop) (region : V → Prop)
    {a b : V} (initial : region a) (walk : Reach (inside edge region) a b) :
    ∃ minimum, region minimum ∧ J.pre (some minimum) ≤ J.pre (some a) ∧ J.pre (some minimum) ≤ J.pre (some b) ∧
      Reach (inside edge (fun v => region v ∧ J.pre (some minimum) ≤ J.pre (some v))) a minimum ∧
      Reach (inside edge (fun v => region v ∧ J.pre (some minimum) ≤ J.pre (some v))) minimum b := by
  induction walk with
  | refl => exact ⟨a, initial, Nat.le_refl _, Nat.le_refl _, Reach.refl, Reach.refl⟩
  | @tail source target history step ih =>
      obtain ⟨minimum, retained, startBound, endBound, before, after⟩ := ih
      by_cases nextBound : J.pre (some minimum) ≤ J.pre (some target)
      · exact ⟨minimum, retained, startBound, nextBound, before,
          Reach.tail after ⟨⟨step.1, endBound⟩, ⟨step.2.1, nextBound⟩, step.2.2⟩⟩
      · have smaller : J.pre (some target) ≤ J.pre (some minimum) := by omega
        have lower : Reach (inside edge (fun v => region v ∧ J.pre (some target) ≤ J.pre (some v))) a source :=
          reach_mono (fun x y link =>
            ⟨⟨link.1.1, Nat.le_trans smaller link.1.2⟩,
              ⟨link.2.1.1, Nat.le_trans smaller link.2.1.2⟩, link.2.2⟩) (reach_trans before after)
        exact ⟨target, step.2.1, Nat.le_trans smaller startBound, Nat.le_refl _,
          Reach.tail lower ⟨⟨step.1, Nat.le_trans smaller endBound⟩, ⟨step.2.1, Nat.le_refl _⟩, step.2.2⟩, Reach.refl⟩

omit [DecidableEq V] in
theorem white_rank_path_localizes (I : CollapseInputs V) (valid : ValidInput I) {head a b : V}
    (initial : I.jungle.Anc head a)
    (walk : Reach (inside (fun x y => I.edge x y = true)
      (fun v => I.jungle.pre (some head) ≤ I.jungle.pre (some v))) a b) :
    Reach (inside (fun x y => I.edge x y = true) (I.jungle.Anc head)) a b := by
  have localized : I.jungle.Anc head b ∧
      Reach (inside (fun x y => I.edge x y = true) (I.jungle.Anc head)) a b := by
    induction walk with
    | refl => exact ⟨initial, Reach.refl⟩
    | @tail source target history step ih =>
        have next := white_path_step (configurationOfInput I valid) ih.1 step.2.2 step.2.1
        exact ⟨next, Reach.tail ih.2 ⟨ih.1, next, step.2.2⟩⟩
  exact localized.2

/-- Returning from an original direct loop child to any proper tree
ancestor requires visiting the loop parent first. DFS cross edges are
handled by the minimum-rank split, not by assuming increasing preorder. -/
theorem direct_child_no_proper_ancestor_return (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (strict : StrictHeaders I.jungle headers)
    (proper : ∀ v p, headers v = some p → I.jungle.Anc p v)
    (entries : FamilyEntries I headers) (backs : SaturatedBackMembers I headers)
    {level key ancestor : V} (headed : headers key = some level)
    (above : I.jungle.Anc ancestor key) (different : ancestor ≠ key)
    (walk : Reach (inside (fun x y => I.edge x y = true)
      (fun v => I.jungle.Anc level v ∧ v ≠ level)) key ancestor) : False := by
  have keyRegion : I.jungle.Anc level key ∧ key ≠ level := by
    refine ⟨proper key level headed, ?_⟩
    intro same
    subst key
    have rank := strict level level headed
    omega
  obtain ⟨minimum, retained, startBound, endBound, before, after⟩ :=
    reach_pre_minimum_split I.jungle (fun x y => I.edge x y = true) _ keyRegion walk
  have suffix : Reach (inside (fun x y => I.edge x y = true)
      (fun v => I.jungle.pre (some minimum) ≤ I.jungle.pre (some v))) minimum ancestor :=
    reach_mono (fun x y link => ⟨link.1.2, link.2.1.2, link.2.2⟩) after
  have minAbove := jungle_white_path (configurationOfInput I valid) suffix
  have prefixWalk : Reach (inside (fun x y => I.edge x y = true)
      (fun v => I.jungle.pre (some minimum) ≤ I.jungle.pre (some v))) key minimum :=
    reach_mono (fun x y link => ⟨link.1.2, link.2.1.2, link.2.2⟩) before
  have keyAbove := ancestor_trans minAbove above
  have ancestorRank := proper_ancestor_pre_lt above different
  have distinct : key ≠ minimum := by intro same; subst key; omega
  have natural : NaturalMembers I minimum key :=
    ⟨distinct, keyAbove, white_rank_path_localizes I valid keyAbove prefixWalk⟩
  have old := entries_natural_members_lower I headers entries backs natural
  rcases header_member_parent_of_link headers old headed with same | nested
  · exact retained.2 same
  · have forward := (ancestor_iff_interval I.jungle level minimum).mp retained.1 |>.1
    have backward := transitive_members_strict I.jungle headers (fun p v link => strict v p link) nested
    omega

omit [DecidableEq V] in
theorem findLoopHead_enclosing_member (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (head level : V) (above : J.Anc level head) {vertex : V}
    (member : TransitiveMembers headers level vertex) :
    TransitiveMembers headers level (findLoopHead J headers strict vertex head) := by
  induction member with
  | direct link =>
      rw [findLoopHead_stop J headers strict _ head level link ((ancestor_iff_interval J level head).mp above)]
      exact TransitiveMembers.direct link
  | @inner parent vertex prior link ih =>
      by_cases contains : intervalAncestor J parent head
      · rw [findLoopHead_stop J headers strict vertex head parent link contains]
        exact TransitiveMembers.inner prior link
      · rw [findLoopHead_step J headers strict vertex head parent link contains]
        exact ih

omit [DecidableEq V] in
theorem findLoopHead_enclosing_group (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (proper : ∀ v p, headers v = some p → J.Anc p v)
    (head level key : V) (above : J.Anc level head) (headed : headers key = some level)
    (notContaining : ¬ J.Anc key head) {vertex : V}
    (owned : vertex = key ∨ TransitiveMembers headers key vertex) :
    findLoopHead J headers strict vertex head = key := by
  have fixed : findLoopHead J headers strict key head = key :=
    findLoopHead_stop J headers strict key head level headed ((ancestor_iff_interval J level head).mp above)
  rcases owned with same | member
  · subst vertex
    exact fixed
  · induction member with
    | @direct vertex link =>
        have outside : ¬ intervalAncestor J key head := fun contains => notContaining ((ancestor_iff_interval J key head).mpr contains)
        rw [findLoopHead_step J headers strict vertex head key link outside]
        exact fixed
    | @inner parent vertex prior link ih =>
        have keyParent : J.Anc key parent :=
          reach_simulate (fun p v edge => proper v p edge) (transitive_members_reach prior)
        have outside : ¬ intervalAncestor J parent head := fun contains => notContaining
          (ancestor_trans keyParent ((ancestor_iff_interval J parent head).mpr contains))
        rw [findLoopHead_step J headers strict vertex head parent link outside]
        exact ih


/-- An original direct child also cannot reach an as-yet-later completed
subtree before its loop parent. This handles the cross-edge placement. -/
theorem direct_child_no_earlier_return (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (strict : StrictHeaders I.jungle headers)
    (proper : ∀ v p, headers v = some p → I.jungle.Anc p v)
    (entries : FamilyEntries I headers) (backs : SaturatedBackMembers I headers)
    {level key ancestor : V} (headed : headers key = some level)
    (earlier : I.jungle.post (some key) < I.jungle.pre (some ancestor))
    (walk : Reach (inside (fun x y => I.edge x y = true)
      (fun v => I.jungle.Anc level v ∧ v ≠ level)) key ancestor) : False := by
  have keyRegion : I.jungle.Anc level key ∧ key ≠ level := by
    refine ⟨proper key level headed, ?_⟩
    intro same
    subst key
    have rank := strict level level headed
    omega
  obtain ⟨minimum, retained, startBound, endBound, before, after⟩ :=
    reach_pre_minimum_split I.jungle (fun x y => I.edge x y = true) _ keyRegion walk
  have suffix : Reach (inside (fun x y => I.edge x y = true)
      (fun v => I.jungle.pre (some minimum) ≤ I.jungle.pre (some v))) minimum ancestor :=
    reach_mono (fun x y link => ⟨link.1.2, link.2.1.2, link.2.2⟩) after
  have minAbove := jungle_white_path (configurationOfInput I valid) suffix
  have ancestorPost := (ancestor_iff_interval I.jungle minimum ancestor).mp minAbove |>.2
  have interval := I.jungle.interval_valid (some ancestor)
  have keyAbove : I.jungle.Anc minimum key := (ancestor_iff_interval I.jungle minimum key).mpr
    ⟨startBound, by omega⟩
  have distinct : key ≠ minimum := by intro same; subst key; omega
  have prefixWalk : Reach (inside (fun x y => I.edge x y = true)
      (fun v => I.jungle.pre (some minimum) ≤ I.jungle.pre (some v))) key minimum :=
    reach_mono (fun x y link => ⟨link.1.2, link.2.1.2, link.2.2⟩) before
  have natural : NaturalMembers I minimum key :=
    ⟨distinct, keyAbove, white_rank_path_localizes I valid keyAbove prefixWalk⟩
  have old := entries_natural_members_lower I headers entries backs natural
  rcases header_member_parent_of_link headers old headed with same | nested
  · exact retained.2 same
  · have forward := (ancestor_iff_interval I.jungle level minimum).mp retained.1 |>.1
    have backward := transitive_members_strict I.jungle headers (fun p v link => strict v p link) nested
    omega

/-- A representative inside h or in an earlier completed subtree cannot
reach any tree ancestor containing h before its original loop parent. -/
theorem direct_child_head_confinement (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (strict : StrictHeaders I.jungle headers)
    (proper : ∀ v p, headers v = some p → I.jungle.Anc p v)
    (entries : FamilyEntries I headers) (backs : SaturatedBackMembers I headers)
    {head level key : V} (headed : headers key = some level)
    (placement : (I.jungle.Anc head key ∧ head ≠ key) ∨ I.jungle.post (some key) < I.jungle.pre (some head)) :
    ∀ ancestor, I.jungle.Anc ancestor head →
      Reach (inside (fun x y => I.edge x y = true)
        (fun v => I.jungle.Anc level v ∧ v ≠ level)) key ancestor → False := by
  intro ancestor contains walk
  rcases placement with ⟨below, different⟩ | earlier
  · have above := ancestor_trans contains below
    have headRank := proper_ancestor_pre_lt below different
    have parentRank := (ancestor_iff_interval I.jungle ancestor head).mp contains |>.1
    have distinct : ancestor ≠ key := by intro same; subst ancestor; omega
    exact direct_child_no_proper_ancestor_return I valid headers strict proper entries backs headed above distinct walk
  · have containing := (ancestor_iff_interval I.jungle ancestor head).mp contains
    have keyInterval := I.jungle.interval_valid (some key)
    have headInterval := I.jungle.interval_valid (some head)
    rcases I.jungle.interval_laminar (some ancestor) (some key) with above | reverse | gap | gap
    · have parentKey := (ancestor_iff_interval I.jungle ancestor key).mpr above
      have distinct : ancestor ≠ key := by intro same; subst ancestor; omega
      exact direct_child_no_proper_ancestor_return I valid headers strict proper entries backs headed parentKey distinct walk
    · omega
    · omega
    · exact direct_child_no_earlier_return I valid headers strict proper entries backs headed gap walk

end LNF.Reducible
