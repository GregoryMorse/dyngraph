module
public import SelfcoreLiteralNativeAncestorFrames

@[expose] public section

/-! Canonical owner coordinates for actual body insertion: shell owner zero,
retained old body owner shifted by exactly one, on every physical vertex. -/
namespace ReducibleFlow.Formal
universe u v
open Classical

theorem canonical_body_ancestor_prepend_owner_zero_iff
    (old : MarkedStrongState.{u}) (next : MarkedStrongState.{v}) (S : next.carrier → Prop)
    (iso : GraphIso old.relation (inducedRelation next.relation S))
    (child : S=ChildRegion next.relation (fun _ => True) next.header (iso.forward old.header).val)
    (nodeLift : ∀ P e,HierarchyDescent old.relation (fun _ => True) old.header P e →
      HierarchyDescent next.relation (fun _ => True) next.header (canonicalBodyRegionImage iso P) (iso.forward e).val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame old depth) (a : next.carrier) :
    towerPhysicalStratumOwner next (canonicalBodyAncestorFramePrepend old next S iso child nodeLift frame) a=0 ↔ ¬ S a := by
  let joined := canonicalBodyAncestorFramePrepend old next S iso child nodeLift frame
  have first := (canonical_body_ancestor_frame_prepend_ALL_regions_and_entries old next S iso child nodeLift frame 0).1
  constructor
  · intro owner inside
    have selected := (tower_physical_stratum_owner_iff next joined a 0).mp owner
    apply selected.2 (by change 0<depth+1; omega)
    change joined.region 1 a
    rw [first,frame.initial]
    exact ⟨iso.backward ⟨a,inside⟩,trivial,(congrArg Subtype.val (iso.right_inverse ⟨a,inside⟩)).symm⟩
  · intro outside
    apply (tower_physical_stratum_owner_iff next joined a 0).mpr
    refine ⟨?_,?_⟩
    · change joined.region 0 a
      rw [joined.initial]; trivial
    · intro _ member
      change joined.region 1 a at member
      rw [first,frame.initial] at member
      obtain ⟨body,_,same⟩ := member
      exact outside (same ▸ (iso.forward body).property)

theorem canonical_body_ancestor_prepend_ALL_old_owners_shift
    (old : MarkedStrongState.{u}) (next : MarkedStrongState.{v}) (S : next.carrier → Prop)
    (iso : GraphIso old.relation (inducedRelation next.relation S))
    (child : S=ChildRegion next.relation (fun _ => True) next.header (iso.forward old.header).val)
    (nodeLift : ∀ P e,HierarchyDescent old.relation (fun _ => True) old.header P e →
      HierarchyDescent next.relation (fun _ => True) next.header (canonicalBodyRegionImage iso P) (iso.forward e).val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame old depth) (a : old.carrier) :
    towerPhysicalStratumOwner next (canonicalBodyAncestorFramePrepend old next S iso child nodeLift frame) (iso.forward a).val=
      (towerPhysicalStratumOwner old frame a).succ := by
  let joined := canonicalBodyAncestorFramePrepend old next S iso child nodeLift frame
  let owner := towerPhysicalStratumOwner old frame a
  have selected := (tower_physical_stratum_owner_iff old frame a owner).mp rfl
  apply (tower_physical_stratum_owner_iff next joined (iso.forward a).val owner.succ).mpr
  constructor
  · change joined.region (owner.val+1) (iso.forward a).val
    rw [(canonical_body_ancestor_frame_prepend_ALL_regions_and_entries old next S iso child nodeLift frame owner.val).1]
    exact ⟨a,selected.1,rfl⟩
  · intro before member
    have oldBefore : owner.val<depth := by change owner.val+1<depth+1 at before; omega
    change joined.region ((owner.val+1)+1) (iso.forward a).val at member
    rw [(canonical_body_ancestor_frame_prepend_ALL_regions_and_entries old next S iso child nodeLift frame (owner.val+1)).1] at member
    obtain ⟨b,inside,same⟩ := member
    have equal : a=b := iso_injective iso (Subtype.ext same)
    exact selected.2 oldBefore (equal.symm ▸ inside)

end ReducibleFlow.Formal

