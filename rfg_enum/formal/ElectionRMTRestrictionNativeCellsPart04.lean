module
public import EquivariantElectionSCCAssembly
public import ElectionRMTRestrictionNativeCellsPart03
import all ElectionRMTRestrictionNativeCellsPart03

@[expose] public section

set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- HU at the actual deleted root supplies precisely that original
SEM clause; no validity assertion at another root is required. -/
theorem election_parallel_oneway_ENTIRE_actual_ONE_ROOT_HU_DERIVES_original_SEM_ENTRY {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (strong : Strong network)
    (root : V) (valid : HUreducible network root) :
    ∀ anchor,anchor≠root→∀ u v p q,
      ¬DeletedSCC network root anchor u→DeletedSCC network root anchor v→
      ¬DeletedSCC network root anchor p→DeletedSCC network root anchor q→
      network u v→network p q→v=q := by
  intro anchor different u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
  obtain ⟨_,_,_,entry⟩ := hu_deleted_scc_unique_entry vertices.elements vertices.complete (strong root) valid different
  exact (entry u v outsideU insideV firstEdge).trans (entry p q outsideP insideQ secondEdge).symm

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original pole-deletion SEM needs only actual HU at that pole in each child. -/
theorem election_parallel_oneway_ENTIRE_actual_ONE_POLE_child_HU_DERIVES_surviving_POLE_ENTRIES {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (children : ∀ D,Strong (electionPhysicalParallelAugmentedChild data D))
    (deleted survivor : Fin 2) (different : deleted≠survivor)
    (valid : ∀ C,HUreducible (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted)) (u v : Sum (Fin 2) U)
    (outside : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) (Sum.inl survivor) u)
    (inside : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) (Sum.inl survivor) v)
    (edge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true u v) :
    v=Sum.inl survivor := by
  cases v with
  | inl pole =>
    have ne : pole≠deleted := fun same => inside.1 (congrArg Sum.inl same)
    have same : pole=survivor := by
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;>
        rcases election_mso_series_ENTIRE_two_pole_cases deleted with rfl | rfl <;>
        rcases election_mso_series_ENTIRE_two_pole_cases survivor with rfl | rfl <;> simp_all
    exact congrArg Sum.inl same
  | inr value =>
    let C := Quotient.mk data.partition value
    let b : Sum (Fin 2) (PartitionBlock data.partition C) := Sum.inr ⟨value,rfl⟩
    have patched := Eq.mpr (congrArg (fun E => E u (Sum.inr value)) (election_physical_child_ENTIRE_augment_data_graph data)) edge
    have incoming := election_factor_ENTIRE_actual_parallel_INCOMING_incidence (electionPhysicalParallelAugmentData data) C u b patched
    rcases incoming with same | same | ⟨a,ha,_⟩
    · have impossible := congrArg (electionPhysicalParallelBranchEmbedding _ C) same
      change (Sum.inr value : Sum (Fin 2) U)=Sum.inl 0 at impossible
      cases impossible
    · have impossible := congrArg (electionPhysicalParallelBranchEmbedding _ C) same
      change (Sum.inr value : Sum (Fin 2) U)=Sum.inl 1 at impossible
      cases impossible
    · change electionPhysicalParallelBranchEmbedding data.partition C a=u at ha
      have inB : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) (Sum.inl survivor) b :=
        (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mp inside
      have outA : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) (Sum.inl survivor) a := by
        intro member
        have parent := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mpr member
        rw [ha] at parent
        exact outside parent
      let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition C)
      have sem := election_parallel_oneway_ENTIRE_actual_ONE_ROOT_HU_DERIVES_original_SEM_ENTRY
        listing (electionPhysicalParallelAugmentedChild data C) (children C) (Sum.inl deleted) (valid C)
      have different' : (Sum.inl survivor : Sum (Fin 2) (PartitionBlock data.partition C))≠Sum.inl deleted :=
        fun same => different (Sum.inl.inj same).symm
      have localSame := sem (Sum.inl survivor) different' a b (Sum.inl deleted) (Sum.inl survivor)
        outA inB (fun member => member.1 rfl) ⟨different',sameSCC_refl _ _⟩
        ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C a b).mpr (by rw [ha];exact edge))
        (election_parallel_ENTIRE_augmented_child_ALL_directed_POLE_edges data C deleted survivor different)
      exact congrArg (electionPhysicalParallelBranchEmbedding _ C) localSame

/-- Original pole-deletion SEM needs only actual HU at that pole in each child. -/
theorem election_parallel_oneway_ENTIRE_actual_ONE_POLE_child_HU_DERIVES_WHOLE_POLE_SEM {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (children : ∀ D,Strong (electionPhysicalParallelAugmentedChild data D))
    (deleted survivor : Fin 2) (different : deleted≠survivor)
    (valid : ∀ C,HUreducible (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted)) (anchor : Sum (Fin 2) U)
    (_notRoot : anchor≠Sum.inl deleted) (u v p q : Sum (Fin 2) U)
    (outsideU : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) anchor u)
    (insideV : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) anchor v)
    (outsideP : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) anchor p)
    (insideQ : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true)
      (Sum.inl deleted) anchor q)
    (firstEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true u v)
    (secondEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true p q) : v=q := by
  let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true
  let region := DeletedSCC parent (Sum.inl deleted) anchor
  have reanchor (w : Sum (Fin 2) U) : DeletedSCC parent (Sum.inl deleted) v w ↔ region w :=
    ⟨fun member => ⟨member.1,sameSCC_trans insideV.2 member.2⟩,
     fun member => ⟨member.1,sameSCC_trans (sameSCC_symm insideV.2) member.2⟩⟩
  by_cases core : region (Sum.inl survivor)
  · have equalCore (w : Sum (Fin 2) U) : DeletedSCC parent (Sum.inl deleted) (Sum.inl survivor) w ↔ region w :=
      ⟨fun member => ⟨member.1,sameSCC_trans core.2 member.2⟩,
       fun member => ⟨member.1,sameSCC_trans (sameSCC_symm core.2) member.2⟩⟩
    exact (election_parallel_oneway_ENTIRE_actual_ONE_POLE_child_HU_DERIVES_surviving_POLE_ENTRIES vertices data children deleted survivor different valid u v
      (fun member => outsideU ((equalCore u).mp member)) ((equalCore v).mpr insideV) firstEdge).trans
      (election_parallel_oneway_ENTIRE_actual_ONE_POLE_child_HU_DERIVES_surviving_POLE_ENTRIES vertices data children deleted survivor different valid p q
        (fun member => outsideP ((equalCore p).mp member)) ((equalCore q).mpr insideQ) secondEdge).symm
  · have notPole (w : Sum (Fin 2) U) (member : region w) : ∃ value : U,Sum.inr value=w := by
      cases w with
      | inr value => exact ⟨value,rfl⟩
      | inl pole =>
        have ne : pole≠deleted := fun same => member.1 (congrArg Sum.inl same)
        have same : pole=survivor := by
          rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;>
            rcases election_mso_series_ENTIRE_two_pole_cases deleted with rfl | rfl <;>
            rcases election_mso_series_ENTIRE_two_pole_cases survivor with rfl | rfl <;> simp_all
        exact False.elim (core (same ▸ member))
    obtain ⟨value,hv⟩ := notPole v insideV
    let C := Quotient.mk data.partition value
    let b : Sum (Fin 2) (PartitionBlock data.partition C) := Sum.inr ⟨value,rfl⟩
    have hb : electionPhysicalParallelBranchEmbedding _ C b=v := hv
    have allLocal (w : Sum (Fin 2) U) (member : region w) :
        ∃ z : Sum (Fin 2) (PartitionBlock data.partition C),electionPhysicalParallelBranchEmbedding _ C z=w := by
      apply Classical.byContradiction
      intro absent
      have collapsed : electionPhysicalParallelChildRetraction data C survivor w=Sum.inl survivor :=
        (election_physical_child_ENTIRE_retraction_fiber data C survivor w).elim id
          (fun retained => False.elim (absent ⟨_,retained⟩))
      have safe : (Sum.inl survivor : Sum (Fin 2) (PartitionBlock data.partition C))≠Sum.inl deleted :=
        fun same => different (Sum.inl.inj same).symm
      have between : SameSCC (deleteVertex parent (Sum.inl deleted)) v w := sameSCC_trans (sameSCC_symm insideV.2) member.2
      have fwd := election_parallel_ENTIRE_ALL_deleted_ROOTS_ALL_endpoint_DIRECTED_projection data C (Sum.inl deleted) survivor safe v w between.1
      have back := election_parallel_ENTIRE_ALL_deleted_ROOTS_ALL_endpoint_DIRECTED_projection data C (Sum.inl deleted) survivor safe w v between.2
      rw [←hb,election_physical_child_ENTIRE_retraction_fixes_embedding,collapsed] at fwd back
      have localMember : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) b (Sum.inl survivor) := ⟨safe,fwd,back⟩
      have global := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mpr localMember
      rw [hb] at global
      exact core ((reanchor _).mp global)
    obtain ⟨d,hd⟩ := allLocal q insideQ
    have sourceLocal (x : Sum (Fin 2) U) (y : Sum (Fin 2) (PartitionBlock data.partition C))
        (hy : region (electionPhysicalParallelBranchEmbedding _ C y))
        (edge : parent x (electionPhysicalParallelBranchEmbedding _ C y)) :
        ∃ a : Sum (Fin 2) (PartitionBlock data.partition C),electionPhysicalParallelBranchEmbedding _ C a=x := by
      have patched := Eq.mpr (congrArg (fun E => E x (electionPhysicalParallelBranchEmbedding _ C y))
        (election_physical_child_ENTIRE_augment_data_graph data)) edge
      rcases election_factor_ENTIRE_actual_parallel_INCOMING_incidence (electionPhysicalParallelAugmentData data) C x y patched with same | same | ⟨a,ha,_⟩
      · obtain ⟨value,privateEq⟩ := notPole _ hy
        rw [same] at privateEq
        cases privateEq
      · obtain ⟨value,privateEq⟩ := notPole _ hy
        rw [same] at privateEq
        cases privateEq
      · exact ⟨a,ha⟩
    obtain ⟨a,ha⟩ := sourceLocal u b (hb ▸ insideV) (hb ▸ firstEdge)
    obtain ⟨c,hc⟩ := sourceLocal p d (hd ▸ insideQ) (hd ▸ secondEdge)
    have inB : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) b b := by
      apply (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mp
      rw [hb];exact (reanchor v).mpr insideV
    have inD : DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) b d := by
      apply (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mp
      rw [hb,hd];exact (reanchor q).mpr insideQ
    have outA : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) b a := by
      intro member
      have parent := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mpr member
      rw [hb,ha] at parent;exact outsideU ((reanchor u).mp parent)
    have outC : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data C) (Sum.inl deleted) b c := by
      intro member
      have parent := (election_parallel_ENTIRE_ALL_deleted_ROOTS_WHOLE_parent_SCC_IFF_actual_child data C _ _ _).mpr member
      rw [hb,hc] at parent;exact outsideP ((reanchor p).mp parent)
    let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition C)
    have sem := election_parallel_oneway_ENTIRE_actual_ONE_ROOT_HU_DERIVES_original_SEM_ENTRY
        listing (electionPhysicalParallelAugmentedChild data C) (children C) (Sum.inl deleted) (valid C)
    have localSame := sem b inB.1 a b c d outA inB outC inD
      ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C a b).mpr (by rw [ha,hb];exact firstEdge))
      ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data C c d).mpr (by rw [hc,hd];exact secondEdge))
    exact hb.symm.trans ((congrArg (electionPhysicalParallelBranchEmbedding _ C) localSame).trans hd)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The first-pole SEM clause of every independent original A/D
assembly. At that pole the added reverse reference points into the
root, so the A child's actual forward HU suffices. -/
theorem election_parallel_oneway_ENTIRE_independent_A_D_FIRST_POLE_satisfies_original_SEM {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (chosen : Quotient data.partition)
    (chosenTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1)))=2)
    (others : ∀ other : Quotient data.partition,other≠chosen→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl 0) (Sum.inl 1)))=12)
    (anchor : Sum (Fin 2) U) (notRoot : anchor≠Sum.inl 0) (u v p q : Sum (Fin 2) U)
    (outsideU : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inl 0) anchor u)
    (insideV : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inl 0) anchor v)
    (outsideP : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inl 0) anchor p)
    (insideQ : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inl 0) anchor q)
    (firstEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false u v)
    (secondEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false p q) : v=q := by
  let network := electionPhysicalParallelAssemble data
  let parent := electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true false
  let large := electionOriginalPoleClosure network (Sum.inl 0) (Sum.inl 1) true true
  have original := (election_parallel_oneway_ENTIRE_actual_A_TAG_IFF_original_FORWARD_AND_not_BIDIRECTED
    (sumListing (finListing 2) (partitionBlockListing vertices data.partition chosen))
    (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1)).mp chosenTag
  have inclusion {V : Type} (E : V→V→Prop) (f s : V) (a b : V)
      (edge : electionOriginalPoleClosure E f s true false a b) : electionOriginalPoleClosure E f s true true a b :=
    edge.elim Or.inl (fun arc => arc.elim (fun forward => Or.inr (Or.inl forward))
      (fun impossible => False.elim (Bool.false_ne_true impossible.1)))
  have proper (C : Quotient data.partition) (different : C≠chosen) :
      ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data C) := by
    have table : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)=12→c=true := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
    have bits := table _ _ _ (others C different)
    have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition C))
      (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
    exact of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).symm.trans bits)
  have children : ∀ C,Strong (electionPhysicalParallelAugmentedChild data C) := by
    intro C
    by_cases same : C=chosen
    · subst C
      exact fun a b => reach_mono (inclusion _ _ _) (original.1.1.2.1 a b)
    · exact (proper C same).1.2.1
  have valid : ∀ C,HUreducible (electionPhysicalParallelAugmentedChild data C) (Sum.inl 0) := by
    intro C
    by_cases same : C=chosen
    · subst C
      apply election_parallel_oneway_ENTIRE_actual_INCOMING_ROOT_ARCS_preserve_HU
        (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1) true false)
        (electionPhysicalParallelAugmentedChild data chosen) (Sum.inl 0) (inclusion _ _ _)
      · intro a b edge
        rcases edge with old | forward | reverse
        · exact Or.inl (Or.inl old)
        · exact Or.inl (Or.inr (Or.inl forward))
        · exact Or.inr reverse.2.2
      · exact collapse_hu (original.1.1.2.2.2 (Sum.inl 0))
    · exact collapse_hu ((proper C same).1.2.2.2 (Sum.inl 0))
  have sameDelete : deleteVertex parent (Sum.inl 0)=deleteVertex large (Sum.inl 0) := by
    funext a b
    apply propext
    constructor
    · intro edge
      exact ⟨edge.1,edge.2.1,inclusion _ _ _ _ _ edge.2.2⟩
    · intro edge
      refine ⟨edge.1,edge.2.1,?_⟩
      rcases edge.2.2 with old | forward | reverse
      · exact Or.inl old
      · exact Or.inr (Or.inl forward)
      · exact False.elim (edge.2.1 reverse.2.2)
  have sccIff (a b : Sum (Fin 2) U) : DeletedSCC parent (Sum.inl 0) a b ↔DeletedSCC large (Sum.inl 0) a b := by
    unfold DeletedSCC SameSCC
    rw [sameDelete]
  exact election_parallel_oneway_ENTIRE_actual_ONE_POLE_child_HU_DERIVES_WHOLE_POLE_SEM
    vertices data children 0 1 (by intro same;have values:=congrArg Fin.val same;omega) valid anchor notRoot u v p q
    (fun member => outsideU ((sccIff anchor u).mpr member)) ((sccIff anchor v).mp insideV)
    (fun member => outsideP ((sccIff anchor p).mpr member)) ((sccIff anchor q).mp insideQ)
    (inclusion _ _ _ _ _ firstEdge) (inclusion _ _ _ _ _ secondEdge)

/-- Precisely the still-missing original SEM clauses: deletion at the
second pole or a physical vertex of the distinguished A branch.
This predicate is an OPEN obligation, not an accepted grammar. -/
def ElectionOriginalParallelOneWayRemainingSEM {U : Type}
    (data : ElectionPhysicalParallelData U) (chosen : Quotient data.partition) : Prop :=
  let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false
  ∀ root : Sum (Fin 2) U,
    (root=Sum.inl 1 ∨ ∃ value : PartitionBlock data.partition chosen,root=Sum.inr value.val)→
    ∀ anchor,anchor≠root→∀ u v p q,
      ¬DeletedSCC parent root anchor u→DeletedSCC parent root anchor v→
      ¬DeletedSCC parent root anchor p→DeletedSCC parent root anchor q→
      parent u v→parent p q→v=q

/-- EVERY other original SEM clause has been proved, so full original
SEM is equivalent to exactly the distinguished-child/second-pole cases. -/
theorem election_parallel_oneway_ENTIRE_independent_A_D_FULL_original_SEM_IFF_remaining_DISTINGUISHED_child_AND_SECOND_POLE {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (chosen : Quotient data.partition)
    (chosenTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1)))=2)
    (others : ∀ other : Quotient data.partition,other≠chosen→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl 0) (Sum.inl 1)))=12) :
    SingleEntryAfterDeletion (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false) ↔
      ElectionOriginalParallelOneWayRemainingSEM data chosen := by
  constructor
  · intro sem root _
    exact sem root
  · intro remaining root anchor notRoot u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
    cases root with
    | inl pole =>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
      · exact election_parallel_oneway_ENTIRE_independent_A_D_FIRST_POLE_satisfies_original_SEM
          vertices data chosen chosenTag others anchor notRoot u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
      · exact remaining (Sum.inl 1) (Or.inl rfl) anchor notRoot u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
    | inr value =>
      by_cases member : Quotient.mk data.partition value=chosen
      · exact remaining (Sum.inr value) (Or.inr ⟨⟨value,member⟩,rfl⟩) anchor notRoot u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
      · exact election_parallel_oneway_ENTIRE_independent_A_D_ALL_other_CHILD_private_ROOTS_satisfy_original_SEM
          vertices data chosen chosenTag others value member anchor notRoot u v p q outsideU insideV outsideP insideQ firstEdge secondEdge

/-- The independent A/D stock supplies its genuine two-terminal domain,
so EVERY whole native P source has tag A IFF the precise remaining
original SEM cases hold. The missing predicate is exposed, never assumed
as a constructor/counting theorem or hidden in a source definition. -/
theorem election_parallel_oneway_ENTIRE_independent_A_D_WHOLE_NATIVE_P_SOURCE_IFF_exact_remaining_original_SEM {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (chosen : Quotient data.partition)
    (chosenTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data chosen) (Sum.inl 0) (Sum.inl 1)))=2)
    (others : ∀ other : Quotient data.partition,other≠chosen→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data other) (Sum.inl 0) (Sum.inl 1)))=12)
    (classes : FiniteListing (Quotient data.partition)) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalExecutablePoleClosureMap data.forward data.backward
        (electionSPNativeParallelFold (fun C => electionOriginalBlockFiniteCode
          (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)) classes.elements)))=2 ↔
      ElectionOriginalParallelOneWayRemainingSEM data chosen := by
  have domains : ∀ C,ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelLocalBranch data C) := by
    intro C
    have nonzero : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))≠0 := by
      by_cases same : C=chosen
      · subst C;rw [chosenTag];omega
      · rw [others C same];omega
    exact election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN
      (partitionBlockListing vertices data.partition C) (electionPhysicalParallelLocalBranch data C) nonzero
  have domain := (election_sp_parallel_domain_ENTIRE_parent_IFF_ALL_children vertices data).mpr domains
  rw [←election_sp_native_ENTIRE_actual_P_graph_ANY_class_listing vertices data domain classes]
  have clauses := election_parallel_oneway_ENTIRE_independent_A_D_ASSEMBLY_structural_CLAUSES_AND_exact_remaining_ROOT_test
    vertices data chosen chosenTag others
  let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false
  let listing := sumListing (finListing 2) vertices
  have collapseIff : (∀ root,T1T2Collapse parent root)↔SingleEntryAfterDeletion parent := by
    constructor
    · intro valid
      exact all_root_hu_implies_sem listing.elements listing.complete clauses.2.1 (fun root => collapse_hu (valid root))
    · intro sem root
      exact (finite_collapse_iff_hu listing.elements listing.complete (clauses.2.1 root)).mpr
        (sem_implies_all_root_hu listing.elements listing.complete clauses.2.1 sem root)
  exact clauses.2.2.2.2.trans (collapseIff.trans
    (election_parallel_oneway_ENTIRE_independent_A_D_FULL_original_SEM_IFF_remaining_DISTINGUISHED_child_AND_SECOND_POLE
      vertices data chosen chosenTag others))

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every original class-branch arc has BOTH endpoints in its actual
physical child; the full global edge is precisely that local arc. -/
theorem election_parallel_oneway_ENTIRE_actual_CLASS_BRANCH_EDGE_HAS_BOTH_local_ENDPOINTS {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (a b : Sum (Fin 2) U) (edge : electionPhysicalParallelClassBranch data C a b) :
    ∃ x y : Sum (Fin 2) (PartitionBlock data.partition C),
      electionPhysicalParallelBranchEmbedding _ C x=a ∧ electionPhysicalParallelBranchEmbedding _ C y=b ∧
      electionPhysicalParallelLocalBranch data C x y := by
  induction C using Quotient.inductionOn with
  | h anchor =>
    have allowed := data.supported anchor a b edge
    rcases a with a | a <;> rcases b with b | b
    · exact False.elim allowed
    · exact ⟨Sum.inl a,Sum.inr ⟨b,(Quotient.sound allowed).symm⟩,rfl,rfl,edge⟩
    · exact ⟨Sum.inr ⟨a,(Quotient.sound allowed).symm⟩,Sum.inl b,rfl,rfl,edge⟩
    · exact ⟨Sum.inr ⟨a,(Quotient.sound allowed.1).symm⟩,Sum.inr ⟨b,(Quotient.sound allowed.2).symm⟩,rfl,rfl,edge⟩

/-- BOTH raw path maps for an actual original class branch. Inactive
global vertices cannot create an extra route between retained vertices. -/
theorem election_parallel_oneway_ENTIRE_actual_GLOBAL_CLASS_BRANCH_REACH_IFF_local_REACH {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (a b : Sum (Fin 2) (PartitionBlock data.partition C)) :
    Reach (electionPhysicalParallelClassBranch data C)
      (electionPhysicalParallelBranchEmbedding _ C a) (electionPhysicalParallelBranchEmbedding _ C b) ↔
      Reach (electionPhysicalParallelLocalBranch data C) a b := by
  constructor
  · intro path
    have arc (u v : Sum (Fin 2) U) (edge : electionPhysicalParallelClassBranch data C u v) :
        electionPhysicalParallelLocalBranch data C
          (electionPhysicalParallelChildRetraction data C 0 u) (electionPhysicalParallelChildRetraction data C 0 v) := by
      obtain ⟨x,y,hx,hy,old⟩ := election_parallel_oneway_ENTIRE_actual_CLASS_BRANCH_EDGE_HAS_BOTH_local_ENDPOINTS data C u v edge
      rw [←hx,←hy,election_physical_child_ENTIRE_retraction_fixes_embedding,election_physical_child_ENTIRE_retraction_fixes_embedding]
      exact old
    have projected := reach_map (electionPhysicalParallelChildRetraction data C 0) arc path
    rw [election_physical_child_ENTIRE_retraction_fixes_embedding,election_physical_child_ENTIRE_retraction_fixes_embedding] at projected
    exact projected
  · exact reach_map (electionPhysicalParallelBranchEmbedding _ C) (fun _ _ edge => edge)

/-- Retain the entire selected physical branch. Every OTHER vertex
maps by its own actual raw branch's second-pole reachability cut.
Unlike a single fallback, this respects directed one-way crossings. -/
noncomputable def electionPhysicalParallelOneWayChildRetraction {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition) :
    Sum (Fin 2) U→Sum (Fin 2) (PartitionBlock data.partition C) :=
  fun vertex => match vertex with
  | Sum.inl pole => Sum.inl pole
  | Sum.inr value => if member : Quotient.mk data.partition value=C then Sum.inr ⟨value,member⟩
      else if Reach (electionPhysicalParallelClassBranch data (Quotient.mk data.partition value)) (Sum.inl 1) (Sum.inr value)
        then Sum.inl 1 else Sum.inl 0

theorem election_parallel_oneway_ENTIRE_directed_CUT_retraction_FIXES_ALL_retained_physical_VERTICES {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (v : Sum (Fin 2) (PartitionBlock data.partition C)) :
    electionPhysicalParallelOneWayChildRetraction data C (electionPhysicalParallelBranchEmbedding _ C v)=v := by
  cases v with
  | inl pole => rfl
  | inr value => simp only [electionPhysicalParallelOneWayChildRetraction,electionPhysicalParallelBranchEmbedding,dite_eq_left value.property]

/-- On every OTHER no-return branch the same retraction is EXACTLY
its monotone raw-reachability cut, including BOTH actual poles. -/
theorem election_parallel_oneway_ENTIRE_directed_CUT_on_ENTIRE_other_BRANCH {U : Type}
    (data : ElectionPhysicalParallelData U) (C D : Quotient data.partition) (different : D≠C)
    (noReturn : ¬Reach (electionPhysicalParallelLocalBranch data D) (Sum.inl 1) (Sum.inl 0))
    (v : Sum (Fin 2) (PartitionBlock data.partition D)) :
    electionPhysicalParallelOneWayChildRetraction data C (electionPhysicalParallelBranchEmbedding _ D v)=
      Sum.inl (if Reach (electionPhysicalParallelClassBranch data D) (Sum.inl 1)
        (electionPhysicalParallelBranchEmbedding _ D v) then 1 else 0) := by
  have noGlobal : ¬Reach (electionPhysicalParallelClassBranch data D) (Sum.inl 1) (Sum.inl 0) :=
    fun path => noReturn ((election_parallel_oneway_ENTIRE_actual_GLOBAL_CLASS_BRANCH_REACH_IFF_local_REACH data D (Sum.inl 1) (Sum.inl 0)).mp path)
  cases v with
  | inl pole =>
    rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
    · simp only [electionPhysicalParallelOneWayChildRetraction,electionPhysicalParallelBranchEmbedding,noGlobal,ite_false]
    · simp only [electionPhysicalParallelOneWayChildRetraction,electionPhysicalParallelBranchEmbedding,Reach.refl,ite_true]
  | inr value =>
    simp only [electionPhysicalParallelOneWayChildRetraction,electionPhysicalParallelBranchEmbedding,value.property,dite_eq_right different]
    by_cases cut : Reach (electionPhysicalParallelClassBranch data D) (Sum.inl 1) (Sum.inr value.val) <;>
      simp only [cut,ite_true,ite_false]

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY original class arc projects to an actual forward-child arc
or a stationary step. The no-return condition is only on OTHER cells. -/
theorem election_parallel_oneway_ENTIRE_directed_CUT_projects_ALL_actual_CLASS_BRANCH_ARCS {U : Type}
    (data : ElectionPhysicalParallelData U) (C D : Quotient data.partition)
    (noReturn : D≠C→¬Reach (electionPhysicalParallelLocalBranch data D) (Sum.inl 1) (Sum.inl 0))
    (a b : Sum (Fin 2) U) (edge : electionPhysicalParallelClassBranch data D a b) :
    electionPhysicalParallelOneWayChildRetraction data C a=electionPhysicalParallelOneWayChildRetraction data C b ∨
      electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false
        (electionPhysicalParallelOneWayChildRetraction data C a) (electionPhysicalParallelOneWayChildRetraction data C b) := by
  obtain ⟨x,y,hx,hy,old⟩ := election_parallel_oneway_ENTIRE_actual_CLASS_BRANCH_EDGE_HAS_BOTH_local_ENDPOINTS data D a b edge
  by_cases same : D=C
  · subst D
    rw [←hx,←hy,election_parallel_oneway_ENTIRE_directed_CUT_retraction_FIXES_ALL_retained_physical_VERTICES,
      election_parallel_oneway_ENTIRE_directed_CUT_retraction_FIXES_ALL_retained_physical_VERTICES]
    exact Or.inr (Or.inl old)
  · rw [←hx,←hy,election_parallel_oneway_ENTIRE_directed_CUT_on_ENTIRE_other_BRANCH data C D same (noReturn same) x,
      election_parallel_oneway_ENTIRE_directed_CUT_on_ENTIRE_other_BRANCH data C D same (noReturn same) y]
    have monotone (prior : Reach (electionPhysicalParallelClassBranch data D) (Sum.inl 1)
        (electionPhysicalParallelBranchEmbedding _ D x)) :
        Reach (electionPhysicalParallelClassBranch data D) (Sum.inl 1) (electionPhysicalParallelBranchEmbedding _ D y) := .tail prior old
    by_cases before : Reach (electionPhysicalParallelClassBranch data D) (Sum.inl 1) (electionPhysicalParallelBranchEmbedding _ D x) <;>
      by_cases after : Reach (electionPhysicalParallelClassBranch data D) (Sum.inl 1) (electionPhysicalParallelBranchEmbedding _ D y)
    · simp only [before,after,ite_true];exact Or.inl trivial
    · exact False.elim (after (monotone before))
    · simp only [before,after,ite_false,ite_true]
      exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
    · simp only [before,after,ite_false];exact Or.inl trivial

/-- The actual WHOLE forward parent projects through the directed cut.
Literal backward=false and raw no-return of every OTHER branch suffice;
no parent acceptance, grammar or signature oracle is supplied. -/
theorem election_parallel_oneway_ENTIRE_directed_CUT_projects_ENTIRE_actual_FORWARD_PARENT {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition) (backward : data.backward=false)
    (noReturn : ∀ D : Quotient data.partition,D≠C→¬Reach (electionPhysicalParallelLocalBranch data D) (Sum.inl 1) (Sum.inl 0))
    (a b : Sum (Fin 2) U)
    (edge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false a b) :
    electionPhysicalParallelOneWayChildRetraction data C a=electionPhysicalParallelOneWayChildRetraction data C b ∨
      electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false
        (electionPhysicalParallelOneWayChildRetraction data C a) (electionPhysicalParallelOneWayChildRetraction data C b) := by
  rcases edge with old | ⟨_,rfl,rfl⟩ | impossible
  · rcases (election_physical_parallel_ENTIRE_class_branch_union data a b).mp old with pole | ⟨D,arc⟩
    · rcases a with a | a <;> rcases b with b | b
      · rcases pole with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,flag⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
        · exact False.elim (Bool.false_ne_true (backward.symm.trans flag))
      · exact False.elim pole
      · exact False.elim pole
      · exact False.elim pole
    · exact election_parallel_oneway_ENTIRE_directed_CUT_projects_ALL_actual_CLASS_BRANCH_ARCS data C D (noReturn D) a b arc
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  · cases impossible.1

theorem election_parallel_oneway_ENTIRE_directed_CUT_fibre_IS_retained_OR_one_actual_POLE {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition) (v : Sum (Fin 2) U) :
    electionPhysicalParallelOneWayChildRetraction data C v=Sum.inl 0 ∨
      electionPhysicalParallelOneWayChildRetraction data C v=Sum.inl 1 ∨
      electionPhysicalParallelBranchEmbedding _ C (electionPhysicalParallelOneWayChildRetraction data C v)=v := by
  cases v with
  | inl pole => exact Or.inr (Or.inr rfl)
  | inr value =>
    by_cases member : Quotient.mk data.partition value=C
    · exact Or.inr (Or.inr (by simp only [electionPhysicalParallelOneWayChildRetraction,dite_eq_left member,electionPhysicalParallelBranchEmbedding]))
    · by_cases cut : Reach (electionPhysicalParallelClassBranch data (Quotient.mk data.partition value)) (Sum.inl 1) (Sum.inr value)
      · exact Or.inr (Or.inl (by simp only [electionPhysicalParallelOneWayChildRetraction,dite_eq_right member,cut,ite_true]))
      · exact Or.inl (by simp only [electionPhysicalParallelOneWayChildRetraction,dite_eq_right member,cut,ite_false])

theorem election_parallel_oneway_ENTIRE_directed_CUT_avoids_EVERY_retained_PRIVATE_deletion {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition) (deleted : PartitionBlock data.partition C)
    (v : Sum (Fin 2) U) (safe : v≠Sum.inr deleted.val) :
    electionPhysicalParallelOneWayChildRetraction data C v≠Sum.inr deleted := by
  intro same
  rcases election_parallel_oneway_ENTIRE_directed_CUT_fibre_IS_retained_OR_one_actual_POLE data C v with atFirst | atSecond | retained
  · rw [same] at atFirst;cases atFirst
  · rw [same] at atSecond;cases atSecond
  · exact safe (retained.symm.trans (congrArg (electionPhysicalParallelBranchEmbedding _ C) same))

/-- BOTH whole-parent/one-way-child path maps at EVERY actual retained
PRIVATE deletion. The reverse reference is never added to A, and every
original physical vertex remains in the parent domain. -/
theorem election_parallel_oneway_ENTIRE_directed_CUT_ALL_retained_PRIVATE_deletions_WHOLE_REACH_IFF_actual_FORWARD_child {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition) (backward : data.backward=false)
    (noReturn : ∀ D : Quotient data.partition,D≠C→¬Reach (electionPhysicalParallelLocalBranch data D) (Sum.inl 1) (Sum.inl 0))
    (deleted : PartitionBlock data.partition C) (a b : Sum (Fin 2) (PartitionBlock data.partition C)) :
    Reach (deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inr deleted.val)) (electionPhysicalParallelBranchEmbedding _ C a) (electionPhysicalParallelBranchEmbedding _ C b) ↔
      Reach (deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false)
        (Sum.inr deleted)) a b := by
  constructor
  · intro path
    have projected := reach_map_skipping
      (F:=deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false) (Sum.inr deleted))
      (electionPhysicalParallelOneWayChildRetraction data C)
      (fun x y edge => (election_parallel_oneway_ENTIRE_directed_CUT_projects_ENTIRE_actual_FORWARD_PARENT data C backward noReturn x y edge.2.2).elim
        Or.inl (fun step => Or.inr ⟨election_parallel_oneway_ENTIRE_directed_CUT_avoids_EVERY_retained_PRIVATE_deletion data C deleted x edge.1,
          election_parallel_oneway_ENTIRE_directed_CUT_avoids_EVERY_retained_PRIVATE_deletion data C deleted y edge.2.1,step⟩)) path
    rw [election_parallel_oneway_ENTIRE_directed_CUT_retraction_FIXES_ALL_retained_physical_VERTICES,
      election_parallel_oneway_ENTIRE_directed_CUT_retraction_FIXES_ALL_retained_physical_VERTICES] at projected
    exact projected
  · intro path
    apply reach_map (electionPhysicalParallelBranchEmbedding _ C) (fun x y edge => ?_) path
    refine ⟨(fun same => edge.1 (election_physical_parallel_ENTIRE_branch_embedding_injective _ C _ _ same)),
      (fun same => edge.2.1 (election_physical_parallel_ENTIRE_branch_embedding_injective _ C _ _ same)),?_⟩
    rcases edge.2.2 with old | forward | impossible
    · exact Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C x y).mp old).1
    · exact Or.inr (Or.inl ⟨rfl,congrArg (electionPhysicalParallelBranchEmbedding _ C) forward.2.1,
        congrArg (electionPhysicalParallelBranchEmbedding _ C) forward.2.2⟩)
    · cases impossible.1

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- With the literal reverse flag absent, the entire retained induced
parent is EXACTLY the original forward child, including both poles. -/
theorem election_parallel_oneway_ENTIRE_actual_FORWARD_CHILD_IFF_WHOLE_parent_INDUCED {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition) (backward : data.backward=false)
    (a b : Sum (Fin 2) (PartitionBlock data.partition C)) :
    electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false a b ↔
      electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false
        (electionPhysicalParallelBranchEmbedding _ C a) (electionPhysicalParallelBranchEmbedding _ C b) := by
  constructor
  · intro edge
    rcases edge with old | forward | impossible
    · exact Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C a b).mp old).1
    · exact Or.inr (Or.inl ⟨rfl,congrArg (electionPhysicalParallelBranchEmbedding _ C) forward.2.1,
        congrArg (electionPhysicalParallelBranchEmbedding _ C) forward.2.2⟩)
    · cases impossible.1
  · intro edge
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have noChild := election_physical_parallel_ENTIRE_local_no_pole_arcs data C a b
        have poleGraph : electionPhysicalParallelAssemble data (Sum.inl a) (Sum.inl b) ↔
            electionPhysicalParallelPoleArcs data.forward data.backward (Sum.inl a : Sum (Fin 2) U) (Sum.inl b) := by
          constructor
          · rintro (pole | ⟨anchor,arc⟩)
            · exact pole
            · exact False.elim (data.supported anchor _ _ arc)
          · exact Or.inl
        rcases election_mso_series_ENTIRE_two_pole_cases a with rfl | rfl <;>
          rcases election_mso_series_ENTIRE_two_pole_cases b with rfl | rfl
        all_goals simpa [electionOriginalPoleClosure,electionPhysicalParallelBranchEmbedding,noChild,
          poleGraph,electionPhysicalParallelPoleArcs,backward] using edge
      | inr b =>
        rcases edge with old | forward | impossible
        · exact Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C _ _).mpr ⟨old,trivial⟩)
        · cases forward.2.2
        · cases impossible.1
    | inr a =>
      cases b with
      | inl b =>
        rcases edge with old | forward | impossible
        · exact Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C _ _).mpr ⟨old,trivial⟩)
        · cases forward.2.1
        · cases impossible.1
      | inr b =>
        rcases edge with old | forward | impossible
        · exact Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C _ _).mpr ⟨old,trivial⟩)
        · cases forward.2.1
        · cases impossible.1

/-- The actual full native D tag DERIVES the absence of a raw reverse
route on every original physical child, with no orientation oracle. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_DERIVES_raw_no_RETURN {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network first second))=12) : ¬Reach network second first := by
  have routes := election_parallel_CD_ENTIRE_actual_C_D_child_TAGS_IFF_original_raw_POLE_ROUTES vertices network first second
    (by rw [tag];simp)
  intro path
  have impossible : (12 : Nat)=10 := tag.symm.trans (routes.2.mp path)
  omega

/-- Actual native D children supply every cut premise. At EVERY
physical A-private deletion, BOTH original SCC memberships over ALL
retained vertices coincide with the SAME forward child's memberships. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_WORD_ALL_A_PRIVATE_deletions_WHOLE_SCC_IFF_forward_CHILD {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : PartitionBlock data.partition C) (anchor v : Sum (Fin 2) (PartitionBlock data.partition C)) :
    DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inr deleted.val) (electionPhysicalParallelBranchEmbedding _ C anchor) (electionPhysicalParallelBranchEmbedding _ C v) ↔
      DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false)
        (Sum.inr deleted) anchor v := by
  have noReturn (D : Quotient data.partition) (different : D≠C) :=
    election_parallel_oneway_ENTIRE_actual_NATIVE_D_DERIVES_raw_no_RETURN
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition D))
      (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) (others D different)
  unfold DeletedSCC SameSCC
  rw [election_parallel_oneway_ENTIRE_directed_CUT_ALL_retained_PRIVATE_deletions_WHOLE_REACH_IFF_actual_FORWARD_child data C backward noReturn,
    election_parallel_oneway_ENTIRE_directed_CUT_ALL_retained_PRIVATE_deletions_WHOLE_REACH_IFF_actual_FORWARD_child data C backward noReturn]
  exact and_congr ⟨fun ne same => ne (congrArg (electionPhysicalParallelBranchEmbedding _ C) same),
    fun ne same => ne (election_physical_parallel_ENTIRE_branch_embedding_injective _ C _ _ same)⟩ Iff.rfl

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual D native bit supplies raw FIRST-to-vertex and
vertex-to-SECOND routes over its ENTIRE original population. These
follow from backward strongness by deleting virtual returns from walks. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_vertices_HAVE_BOTH_raw_POLE_ROUTES {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network first second))=12) :
    ∀ v,Reach network first v ∧ Reach network v second := by
  have table : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)=12→b=true := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  have bits := table _ _ _ tag
  have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices network first second
  have proper : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second false true) :=
    of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.1) signature).symm.trans bits)
  have fromFirst (v : V) (path : Reach (electionOriginalPoleClosure network first second false true) first v) :
      Reach network first v := by
    induction path with
    | refl => exact .refl
    | @tail before after path edge ih =>
      rcases edge with old | impossible | added
      · exact .tail ih old
      · cases impossible.1
      · exact added.2.2 ▸ Reach.refl
  have towardSecond (v target : V) (path : Reach (electionOriginalPoleClosure network first second false true) v target) :
      Reach network v target ∨ Reach network v second := by
    induction path with
    | refl => exact Or.inl .refl
    | @tail before after path edge ih =>
      rcases ih with oldPath | reached
      · rcases edge with old | impossible | added
        · exact Or.inl (.tail oldPath old)
        · cases impossible.1
        · exact Or.inr (added.2.1 ▸ oldPath)
      · exact Or.inr reached
  intro v
  exact ⟨fromFirst v (proper.1.2.1 first v),(towardSecond v second (proper.1.2.1 v second)).elim id id⟩

/-- At EVERY A-private deletion, each directed-cut image can reach its
original physical vertex along genuine surviving parent arcs. This is
the missing fibre law for original exterior sources of SCC entry arcs. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_directed_CUT_fibres_HAVE_surviving_FORWARD_routes {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : PartitionBlock data.partition C) (v : Sum (Fin 2) U) :
    Reach (deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inr deleted.val))
      (electionPhysicalParallelBranchEmbedding _ C (electionPhysicalParallelOneWayChildRetraction data C v)) v := by
  cases v with
  | inl pole => exact .refl
  | inr value =>
    by_cases member : Quotient.mk data.partition value=C
    · simp only [electionPhysicalParallelOneWayChildRetraction,dite_eq_left member,electionPhysicalParallelBranchEmbedding]
      exact .refl
    · let D := Quotient.mk data.partition value
      let point : Sum (Fin 2) (PartitionBlock data.partition D) := Sum.inr ⟨value,rfl⟩
      have safe (w : Sum (Fin 2) (PartitionBlock data.partition D)) :
          electionPhysicalParallelBranchEmbedding _ D w≠Sum.inr deleted.val := by
        cases w with
        | inl pole => exact fun same => by cases same
        | inr w =>
          intro same
          exact member (w.property.symm.trans ((congrArg (Quotient.mk data.partition) (Sum.inr.inj same)).trans deleted.property))
      have lift (a b : Sum (Fin 2) (PartitionBlock data.partition D))
          (path : Reach (electionPhysicalParallelLocalBranch data D) a b) :
          Reach (deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
            (Sum.inr deleted.val)) (electionPhysicalParallelBranchEmbedding _ D a) (electionPhysicalParallelBranchEmbedding _ D b) :=
        reach_map (electionPhysicalParallelBranchEmbedding _ D)
          (fun a b edge => ⟨safe a,safe b,Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data D a b).mp edge).1⟩) path
      by_cases cut : Reach (electionPhysicalParallelClassBranch data (Quotient.mk data.partition value)) (Sum.inl 1) (Sum.inr value)
      · simp only [electionPhysicalParallelOneWayChildRetraction,dite_eq_right member,cut,ite_true,electionPhysicalParallelBranchEmbedding]
        exact lift (Sum.inl 1) point ((election_parallel_oneway_ENTIRE_actual_GLOBAL_CLASS_BRANCH_REACH_IFF_local_REACH data D (Sum.inl 1) point).mp cut)
      · simp only [electionPhysicalParallelOneWayChildRetraction,dite_eq_right member,cut,ite_false,electionPhysicalParallelBranchEmbedding]
        exact lift (Sum.inl 0) point ((election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_vertices_HAVE_BOTH_raw_POLE_ROUTES
          (sumListing (finListing 2) (partitionBlockListing vertices data.partition D))
          (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) (others D member) point).1)

/-- At EVERY A-private deletion, ANY original source may enter a retained
A target. Both actual parent entries still have the SAME original target,
even when their sources lie in other physical branches. Only target
localization remains for the complete private-root SEM theorem. -/
theorem election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ALL_A_PRIVATE_ALL_sources_retained_TARGETS_satisfy_original_SEM {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (chosenTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=2)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : PartitionBlock data.partition C) (anchor u p : Sum (Fin 2) U)
    (v q : Sum (Fin 2) (PartitionBlock data.partition C))
    (outsideU : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inr deleted.val) anchor u)
    (insideV : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inr deleted.val) anchor (electionPhysicalParallelBranchEmbedding _ C v))
    (outsideP : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inr deleted.val) anchor p)
    (insideQ : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (Sum.inr deleted.val) anchor (electionPhysicalParallelBranchEmbedding _ C q))
    (firstEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false
      u (electionPhysicalParallelBranchEmbedding _ C v))
    (secondEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false
      p (electionPhysicalParallelBranchEmbedding _ C q)) :
    electionPhysicalParallelBranchEmbedding _ C v=electionPhysicalParallelBranchEmbedding _ C q := by
  let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false
  let child := electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false
  let project := electionPhysicalParallelOneWayChildRetraction data C
  have noReturn (D : Quotient data.partition) (different : D≠C) :=
    election_parallel_oneway_ENTIRE_actual_NATIVE_D_DERIVES_raw_no_RETURN
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition D))
      (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) (others D different)
  have reanchor (w : Sum (Fin 2) U) : DeletedSCC parent (Sum.inr deleted.val) (electionPhysicalParallelBranchEmbedding _ C v) w ↔
      DeletedSCC parent (Sum.inr deleted.val) anchor w :=
    ⟨fun member => ⟨member.1,sameSCC_trans insideV.2 member.2⟩,
     fun member => ⟨member.1,sameSCC_trans (sameSCC_symm insideV.2) member.2⟩⟩
  have sccIff := election_parallel_oneway_ENTIRE_actual_NATIVE_D_WORD_ALL_A_PRIVATE_deletions_WHOLE_SCC_IFF_forward_CHILD
    vertices data C backward others deleted v
  have inV : DeletedSCC child (Sum.inr deleted) v v := (sccIff v).mp ((reanchor _).mpr insideV)
  have inQ : DeletedSCC child (Sum.inr deleted) v q := (sccIff q).mp ((reanchor _).mpr insideQ)
  have sourceOutside (x : Sum (Fin 2) U) (y : Sum (Fin 2) (PartitionBlock data.partition C))
      (outside : ¬DeletedSCC parent (Sum.inr deleted.val) anchor x)
      (inside : DeletedSCC parent (Sum.inr deleted.val) anchor (electionPhysicalParallelBranchEmbedding _ C y))
      (edge : parent x (electionPhysicalParallelBranchEmbedding _ C y)) :
      ¬DeletedSCC child (Sum.inr deleted) v (project x) := by
    intro member
    have globalMember := (sccIff (project x)).mpr member
    have fibrePath := election_parallel_oneway_ENTIRE_actual_NATIVE_D_directed_CUT_fibres_HAVE_surviving_FORWARD_routes
      vertices data C others deleted x
    have safeX := deleted_reach_endpoint_ne fibrePath globalMember.1
    exact outside ⟨safeX,
      reach_trans insideV.2.1 (reach_trans globalMember.2.1 fibrePath),
      reach_trans (reach_edge ⟨safeX,inside.1,edge⟩) inside.2.2⟩
  have outU := sourceOutside u v outsideU insideV firstEdge
  have outP := sourceOutside p q outsideP insideQ secondEdge
  have projectedEdge (x : Sum (Fin 2) U) (y : Sum (Fin 2) (PartitionBlock data.partition C))
      (outside : ¬DeletedSCC child (Sum.inr deleted) v (project x))
      (inside : DeletedSCC child (Sum.inr deleted) v y)
      (edge : parent x (electionPhysicalParallelBranchEmbedding _ C y)) : child (project x) y := by
    have step := election_parallel_oneway_ENTIRE_directed_CUT_projects_ENTIRE_actual_FORWARD_PARENT data C backward noReturn x
      (electionPhysicalParallelBranchEmbedding _ C y) edge
    rw [election_parallel_oneway_ENTIRE_directed_CUT_retraction_FIXES_ALL_retained_physical_VERTICES] at step
    rcases step with stationary | arc
    · change project x=y at stationary
      exact False.elim (outside (stationary.symm ▸ inside))
    · exact arc
  have original := (election_parallel_oneway_ENTIRE_actual_A_TAG_IFF_original_FORWARD_AND_not_BIDIRECTED
    (sumListing (finListing 2) (partitionBlockListing vertices data.partition C))
    (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)).mp chosenTag
  let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition C)
  have sem := all_root_hu_implies_sem listing.elements listing.complete original.1.1.2.1
    (fun root => collapse_hu (original.1.1.2.2.2 root))
  exact congrArg (electionPhysicalParallelBranchEmbedding _ C)
    (sem (Sum.inr deleted) v inV.1 (project u) v (project p) q outU inV outP inQ
      (projectedEdge u v outU inV firstEdge) (projectedEdge p q outP inQ secondEdge))

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every raw path starting in the actual SECOND-reachable region
avoids FIRST when no original raw return exists. All original vertices
and every intermediate edge are retained. -/
theorem election_parallel_oneway_ENTIRE_actual_no_RETURN_lifts_ALL_SECOND_region_raw_PATHS {V : Type}
    (network : V→V→Prop) (first second : V) (noReturn : ¬Reach network second first)
    (a b : V) (start : Reach network second a) (path : Reach network a b) :
    Reach (deleteVertex (electionOriginalPoleClosure network first second true true) first) a b := by
  induction path with
  | refl => exact .refl
  | @tail before after prior edge ih =>
    have beforeReach := reach_trans start prior
    have afterReach := Reach.tail beforeReach edge
    exact .tail ih ⟨(fun same => noReturn (same ▸ beforeReach)),(fun same => noReturn (same ▸ afterReach)),Or.inl edge⟩

/-- An actual native D graph's SECOND-reachable cut is EXACTLY the
SECOND SCC after FIRST deletion of its original bidirected completion. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_SECOND_cut_IFF_original_deleted_FIRST_SCC {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network first second))=12) (v : V) :
    DeletedSCC (electionOriginalPoleClosure network first second true true) first second v ↔Reach network second v := by
  have noReturn := election_parallel_oneway_ENTIRE_actual_NATIVE_D_DERIVES_raw_no_RETURN vertices network first second tag
  have rawEdge (a b : V) (edge : deleteVertex (electionOriginalPoleClosure network first second true true) first a b) : network a b := by
    rcases edge.2.2 with old | added | added
    · exact old
    · exact False.elim (edge.1 added.2.1)
    · exact False.elim (edge.2.1 added.2.2)
  constructor
  · intro member
    exact reach_mono rawEdge member.2.1
  · intro path
    have toward := (election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_vertices_HAVE_BOTH_raw_POLE_ROUTES
      vertices network first second tag v).2
    exact ⟨(fun same => noReturn (same ▸ path)),
      election_parallel_oneway_ENTIRE_actual_no_RETURN_lifts_ALL_SECOND_region_raw_PATHS network first second noReturn second v .refl path,
      election_parallel_oneway_ENTIRE_actual_no_RETURN_lifts_ALL_SECOND_region_raw_PATHS network first second noReturn v second path toward⟩

/-- EVERY actual raw entry into native D's SECOND-reachable region
lands at SECOND itself. This is the original root-FIRST SEM clause,
including its real forward reference arc; it is not a cut convention. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_SECOND_cut_ENTRY_targets_ARE_SECOND {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network first second))=12)
    (u v : V) (outside : ¬Reach network second u) (inside : Reach network second v) (edge : network u v) : v=second := by
  have table : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)=12→c=true := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  have bits := table _ _ _ tag
  have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices network first second
  have proper : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true) :=
    of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).symm.trans bits)
  have sem := all_root_hu_implies_sem vertices.elements vertices.complete proper.1.2.1
    (fun root => collapse_hu (proper.1.2.2.2 root))
  have noReturn := election_parallel_oneway_ENTIRE_actual_NATIVE_D_DERIVES_raw_no_RETURN vertices network first second tag
  have distinct : second≠first := fun same => noReturn (same ▸ Reach.refl)
  have member := election_parallel_oneway_ENTIRE_actual_NATIVE_D_SECOND_cut_IFF_original_deleted_FIRST_SCC
    vertices network first second tag
  exact sem first second distinct u v first second
    (fun yes => outside ((member u).mp yes)) ((member v).mpr inside)
    (fun yes => yes.1 rfl) ((member second).mpr .refl)
    (Or.inl edge) (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original robust support and root-FIRST SEM force native D's
SECOND-reachable region to be exactly SECOND. A further vertex in that
region would be disconnected from FIRST after SECOND is deleted. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_SECOND_raw_REACH_IFF_literal_SECOND {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network first second))=12) (v : V) :
    Reach network second v ↔v=second := by
  constructor
  · intro inside
    by_cases same : v=second
    · exact same
    have table : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)=12→c=true := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
    have bits := table _ _ _ tag
    have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices network first second
    have proper : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true) :=
      of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).symm.trans bits)
    have noReturn := election_parallel_oneway_ENTIRE_actual_NATIVE_D_DERIVES_raw_no_RETURN vertices network first second tag
    have firstSafe : first≠second := fun equal => noReturn (equal ▸ Reach.refl)
    have path := ((election_robust_support_ENTIRE_original_survivor_paths _).mp proper.1.2.2.1).2.2 second first v firstSafe same
    obtain ⟨a,b,outsideA,insideB,edge,_⟩ := first_entry path noReturn inside
    rcases edge.2.2.2 with direct | reverse
    · rcases direct with old | added | added
      · exact False.elim (edge.2.1 (election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_SECOND_cut_ENTRY_targets_ARE_SECOND
          vertices network first second tag a b outsideA insideB old))
      · exact False.elim (edge.2.1 added.2.2)
      · exact False.elim (edge.1 added.2.1)
    · rcases reverse with old | added | added
      · exact False.elim (outsideA (.tail insideB old))
      · exact False.elim (edge.1 added.2.2)
      · exact False.elim (edge.2.1 added.2.1)
  · intro same
    subst v
    exact .refl

/-- The original native D SECOND pole has NO raw outgoing arc. This
is derived from proper validity/robust support, not a network grammar. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_SECOND_HAS_NO_raw_OUTGOING {V : Type}
    (vertices : FiniteListing V) (network : V→V→Prop) (first second : V)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network first second))=12) : ∀ v,¬network second v := by
  intro v edge
  have same := (election_parallel_oneway_ENTIRE_actual_NATIVE_D_SECOND_raw_REACH_IFF_literal_SECOND
    vertices network first second tag v).mp (reach_edge edge)
  subst v
  have bits : (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode network first second)).2.2=true := by
    have table : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)=12→c=true := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
    exact table _ _ _ tag
  have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices network first second
  have proper : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure network first second true true) :=
    of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).symm.trans bits)
  exact proper.1.1 second (Or.inl edge)

/-- A genuine raw sink can be omitted from every original path whose
target survives. No computational path search or size bound is used. -/
theorem election_parallel_oneway_ENTIRE_actual_SINK_raw_PATHS_avoid_deleted_SINK {V : Type}
    (network : V→V→Prop) (sink : V) (outgoing : ∀ v,¬network sink v)
    (a b : V) (path : Reach network a b) (survives : b≠sink) : Reach (deleteVertex network sink) a b := by
  induction path with
  | refl => exact .refl
  | @tail before after prior edge ih =>
    have safe : before≠sink := fun same => outgoing after (same ▸ edge)
    exact .tail (ih safe) ⟨safe,survives,edge⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Full native D validity simplifies the directed cut: every OTHER
PRIVATE vertex maps to FIRST. The original second-reach predicate,
not an assumed grammar, has just been proved singleton. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_CUT_ALL_other_PRIVATE_vertices_ARE_FIRST {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C D : Quotient data.partition)
    (different : D≠C)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (v : PartitionBlock data.partition D) :
    electionPhysicalParallelOneWayChildRetraction data C (Sum.inr v.val)=Sum.inl 0 := by
  let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition D)
  have noReturn := election_parallel_oneway_ENTIRE_actual_NATIVE_D_DERIVES_raw_no_RETURN
    listing (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) tag
  have noGlobal : ¬Reach (electionPhysicalParallelClassBranch data D) (Sum.inl 1) (Sum.inr v.val) := by
    intro path
    have raw := (election_parallel_oneway_ENTIRE_actual_GLOBAL_CLASS_BRANCH_REACH_IFF_local_REACH data D (Sum.inl 1) (Sum.inr v)).mp path
    have impossible := (election_parallel_oneway_ENTIRE_actual_NATIVE_D_SECOND_raw_REACH_IFF_literal_SECOND
      listing (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) tag (Sum.inr v)).mp raw
    cases impossible
  have cut := election_parallel_oneway_ENTIRE_directed_CUT_on_ENTIRE_other_BRANCH data C D different noReturn (Sum.inr v)
  exact cut.trans (congrArg Sum.inl (ite_eq_right noGlobal))

/-- SECOND has exactly its original physical vertex as a cut fibre.
This permits deletion at SECOND as well as every A-private vertex. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_CUT_SECOND_fibre_IS_literal_SECOND {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (v : Sum (Fin 2) U) (image : electionPhysicalParallelOneWayChildRetraction data C v=Sum.inl 1) : v=Sum.inl 1 := by
  cases v with
  | inl pole =>
    change (Sum.inl pole : Sum (Fin 2) (PartitionBlock data.partition C))=Sum.inl 1 at image
    exact congrArg Sum.inl (Sum.inl.inj image)
  | inr value =>
    by_cases member : Quotient.mk data.partition value=C
    · simp only [electionPhysicalParallelOneWayChildRetraction,dite_eq_left member] at image
      cases image
    · have atFirst := election_parallel_oneway_ENTIRE_actual_NATIVE_D_CUT_ALL_other_PRIVATE_vertices_ARE_FIRST
        vertices data C (Quotient.mk data.partition value) member (others _ member) ⟨value,rfl⟩
      have impossible : (Sum.inl 0 : Sum (Fin 2) (PartitionBlock data.partition C))=Sum.inl 1 := atFirst.symm.trans image
      have values := congrArg Fin.val (Sum.inl.inj impossible)
      omega

theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_CUT_avoids_ALL_retained_NONFIRST_deletions {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0)
    (v : Sum (Fin 2) U) (safe : v≠electionPhysicalParallelBranchEmbedding _ C deleted) :
    electionPhysicalParallelOneWayChildRetraction data C v≠deleted := by
  cases deleted with
  | inr point => exact election_parallel_oneway_ENTIRE_directed_CUT_avoids_EVERY_retained_PRIVATE_deletion data C point v safe
  | inl pole =>
    rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
    · exact False.elim (notFirst rfl)
    · intro image
      exact safe (election_parallel_oneway_ENTIRE_actual_NATIVE_D_CUT_SECOND_fibre_IS_literal_SECOND vertices data C others v image)

/-- EVERY parent endpoint is allowed: original deleted paths project
to A after ANY retained deletion other than FIRST, including SECOND. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_deleted_ALL_endpoint_FORWARD_projection {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0)
    (a b : Sum (Fin 2) U)
    (path : Reach (deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted)) a b) :
    Reach (deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false) deleted)
      (electionPhysicalParallelOneWayChildRetraction data C a) (electionPhysicalParallelOneWayChildRetraction data C b) := by
  have noReturn (D : Quotient data.partition) (different : D≠C) :=
    election_parallel_oneway_ENTIRE_actual_NATIVE_D_DERIVES_raw_no_RETURN
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition D))
      (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) (others D different)
  exact reach_map_skipping (F:=deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false) deleted)
    (electionPhysicalParallelOneWayChildRetraction data C)
    (fun x y edge => (election_parallel_oneway_ENTIRE_directed_CUT_projects_ENTIRE_actual_FORWARD_PARENT data C backward noReturn x y edge.2.2).elim
      Or.inl (fun step => Or.inr ⟨election_parallel_oneway_ENTIRE_actual_NATIVE_D_CUT_avoids_ALL_retained_NONFIRST_deletions vertices data C others deleted notFirst x edge.1,
        election_parallel_oneway_ENTIRE_actual_NATIVE_D_CUT_avoids_ALL_retained_NONFIRST_deletions vertices data C others deleted notFirst y edge.2.1,step⟩)) path

theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_deleted_retained_REACH_IFF_FORWARD_child {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0)
    (a b : Sum (Fin 2) (PartitionBlock data.partition C)) :
    Reach (deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted))
      (electionPhysicalParallelBranchEmbedding _ C a) (electionPhysicalParallelBranchEmbedding _ C b) ↔
      Reach (deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false) deleted) a b := by
  constructor
  · intro path
    have projected := election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_deleted_ALL_endpoint_FORWARD_projection
      vertices data C backward others deleted notFirst _ _ path
    rw [election_parallel_oneway_ENTIRE_directed_CUT_retraction_FIXES_ALL_retained_physical_VERTICES,
      election_parallel_oneway_ENTIRE_directed_CUT_retraction_FIXES_ALL_retained_physical_VERTICES] at projected
    exact projected
  · exact reach_map (electionPhysicalParallelBranchEmbedding _ C)
      (fun x y edge => ⟨(fun same => edge.1 (election_physical_parallel_ENTIRE_branch_embedding_injective _ C _ _ same)),
        (fun same => edge.2.1 (election_physical_parallel_ENTIRE_branch_embedding_injective _ C _ _ same)),
        (election_parallel_oneway_ENTIRE_actual_FORWARD_CHILD_IFF_WHOLE_parent_INDUCED data C backward x y).mp edge.2.2⟩)

theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_deleted_retained_SCC_IFF_FORWARD_child {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0)
    (anchor v : Sum (Fin 2) (PartitionBlock data.partition C)) :
    DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) (electionPhysicalParallelBranchEmbedding _ C anchor) (electionPhysicalParallelBranchEmbedding _ C v) ↔
      DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false) deleted anchor v := by
  unfold DeletedSCC SameSCC
  rw [election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_deleted_retained_REACH_IFF_FORWARD_child vertices data C backward others deleted notFirst,
    election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_deleted_retained_REACH_IFF_FORWARD_child vertices data C backward others deleted notFirst]
  exact and_congr ⟨fun ne same => ne (congrArg (electionPhysicalParallelBranchEmbedding _ C) same),
    fun ne same => ne (election_physical_parallel_ENTIRE_branch_embedding_injective _ C _ _ same)⟩ Iff.rfl

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Cut fibres have genuine surviving routes after EVERY retained
non-FIRST deletion, including SECOND. Actual D's sink property prevents
a route to a private vertex from passing through the deleted SECOND. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_CUT_fibres_HAVE_surviving_routes {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0)
    (v : Sum (Fin 2) U) :
    Reach (deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted))
      (electionPhysicalParallelBranchEmbedding _ C (electionPhysicalParallelOneWayChildRetraction data C v)) v := by
  cases deleted with
  | inr point => exact election_parallel_oneway_ENTIRE_actual_NATIVE_D_directed_CUT_fibres_HAVE_surviving_FORWARD_routes vertices data C others point v
  | inl pole =>
    rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
    · exact False.elim (notFirst rfl)
    · cases v with
      | inl pole => exact .refl
      | inr value =>
        by_cases member : Quotient.mk data.partition value=C
        · simp only [electionPhysicalParallelOneWayChildRetraction,dite_eq_left member,electionPhysicalParallelBranchEmbedding]
          exact .refl
        · let D := Quotient.mk data.partition value
          let point : Sum (Fin 2) (PartitionBlock data.partition D) := Sum.inr ⟨value,rfl⟩
          let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition D)
          have atFirst := election_parallel_oneway_ENTIRE_actual_NATIVE_D_CUT_ALL_other_PRIVATE_vertices_ARE_FIRST
            vertices data C D member (others D member) ⟨value,rfl⟩
          rw [atFirst]
          have raw := (election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_vertices_HAVE_BOTH_raw_POLE_ROUTES
            listing (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) (others D member) point).1
          have outgoing := election_parallel_oneway_ENTIRE_actual_NATIVE_D_SECOND_HAS_NO_raw_OUTGOING
            listing (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) (others D member)
          have path := election_parallel_oneway_ENTIRE_actual_SINK_raw_PATHS_avoid_deleted_SINK
            (electionPhysicalParallelLocalBranch data D) (Sum.inl 1) outgoing (Sum.inl 0) point raw
              (by intro same;change (Sum.inr ⟨value,rfl⟩ : Sum (Fin 2) (PartitionBlock data.partition D))=Sum.inl 1 at same;cases same)
          exact reach_map (electionPhysicalParallelBranchEmbedding _ D)
            (fun a b edge => ⟨(fun same => edge.1 (election_physical_parallel_ENTIRE_branch_embedding_injective _ D _ _ same)),
              (fun same => edge.2.1 (election_physical_parallel_ENTIRE_branch_embedding_injective _ D _ _ same)),
              Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data D a b).mp edge.2.2).1⟩) path

/-- If an original root-deleted SCC meets A, projecting ANY of its
physical vertices gives another retained vertex of that SAME SCC. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_SCC_meeting_A_CONTAINS_ALL_directed_CUT_images {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0)
    (anchor v : Sum (Fin 2) U)
    (meeting : ∃ a : Sum (Fin 2) (PartitionBlock data.partition C),
      DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
        (electionPhysicalParallelBranchEmbedding _ C deleted) anchor (electionPhysicalParallelBranchEmbedding _ C a))
    (inside : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor v) :
    DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor
      (electionPhysicalParallelBranchEmbedding _ C (electionPhysicalParallelOneWayChildRetraction data C v)) := by
  obtain ⟨a,inA⟩ := meeting
  have between := sameSCC_trans (sameSCC_symm inA.2) inside.2
  have forward := election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_deleted_ALL_endpoint_FORWARD_projection
    vertices data C backward others deleted notFirst _ _ between.1
  have reverse := election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_deleted_ALL_endpoint_FORWARD_projection
    vertices data C backward others deleted notFirst _ _ between.2
  rw [election_parallel_oneway_ENTIRE_directed_CUT_retraction_FIXES_ALL_retained_physical_VERTICES] at forward reverse
  have forwardParent := (election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_deleted_retained_REACH_IFF_FORWARD_child
    vertices data C backward others deleted notFirst a (electionPhysicalParallelOneWayChildRetraction data C v)).mpr forward
  have reverseParent := (election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_deleted_retained_REACH_IFF_FORWARD_child
    vertices data C backward others deleted notFirst (electionPhysicalParallelOneWayChildRetraction data C v) a).mpr reverse
  have safe := election_parallel_oneway_ENTIRE_actual_NATIVE_D_CUT_avoids_ALL_retained_NONFIRST_deletions
    vertices data C others deleted notFirst v inside.1
  exact ⟨(fun same => safe (election_physical_parallel_ENTIRE_branch_embedding_injective _ C _ _ same)),
    sameSCC_trans inA.2 ⟨forwardParent,reverseParent⟩⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original arbitrary-source retained-target SEM extends to SECOND deletion and every A-private deletion. -/
theorem election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ALL_NONFIRST_ALL_sources_retained_TARGETS_satisfy_original_SEM {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (chosenTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=2)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0) (anchor u p : Sum (Fin 2) U)
    (v q : Sum (Fin 2) (PartitionBlock data.partition C))
    (outsideU : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor u)
    (insideV : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor (electionPhysicalParallelBranchEmbedding _ C v))
    (outsideP : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor p)
    (insideQ : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor (electionPhysicalParallelBranchEmbedding _ C q))
    (firstEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false
      u (electionPhysicalParallelBranchEmbedding _ C v))
    (secondEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false
      p (electionPhysicalParallelBranchEmbedding _ C q)) :
    electionPhysicalParallelBranchEmbedding _ C v=electionPhysicalParallelBranchEmbedding _ C q := by
  let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false
  let child := electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) true false
  let project := electionPhysicalParallelOneWayChildRetraction data C
  have noReturn (D : Quotient data.partition) (different : D≠C) :=
    election_parallel_oneway_ENTIRE_actual_NATIVE_D_DERIVES_raw_no_RETURN
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition D))
      (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) (others D different)
  have reanchor (w : Sum (Fin 2) U) : DeletedSCC parent (electionPhysicalParallelBranchEmbedding _ C deleted) (electionPhysicalParallelBranchEmbedding _ C v) w ↔
      DeletedSCC parent (electionPhysicalParallelBranchEmbedding _ C deleted) anchor w :=
    ⟨fun member => ⟨member.1,sameSCC_trans insideV.2 member.2⟩,
     fun member => ⟨member.1,sameSCC_trans (sameSCC_symm insideV.2) member.2⟩⟩
  have sccIff := election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_deleted_retained_SCC_IFF_FORWARD_child
    vertices data C backward others deleted notFirst v
  have inV : DeletedSCC child deleted v v := (sccIff v).mp ((reanchor _).mpr insideV)
  have inQ : DeletedSCC child deleted v q := (sccIff q).mp ((reanchor _).mpr insideQ)
  have sourceOutside (x : Sum (Fin 2) U) (y : Sum (Fin 2) (PartitionBlock data.partition C))
      (outside : ¬DeletedSCC parent (electionPhysicalParallelBranchEmbedding _ C deleted) anchor x)
      (inside : DeletedSCC parent (electionPhysicalParallelBranchEmbedding _ C deleted) anchor (electionPhysicalParallelBranchEmbedding _ C y))
      (edge : parent x (electionPhysicalParallelBranchEmbedding _ C y)) :
      ¬DeletedSCC child deleted v (project x) := by
    intro member
    have globalMember := (sccIff (project x)).mpr member
    have fibrePath := election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_NONFIRST_CUT_fibres_HAVE_surviving_routes
      vertices data C others deleted notFirst x
    have safeX := deleted_reach_endpoint_ne fibrePath globalMember.1
    exact outside ⟨safeX,
      reach_trans insideV.2.1 (reach_trans globalMember.2.1 fibrePath),
      reach_trans (reach_edge ⟨safeX,inside.1,edge⟩) inside.2.2⟩
  have outU := sourceOutside u v outsideU insideV firstEdge
  have outP := sourceOutside p q outsideP insideQ secondEdge
  have projectedEdge (x : Sum (Fin 2) U) (y : Sum (Fin 2) (PartitionBlock data.partition C))
      (outside : ¬DeletedSCC child deleted v (project x))
      (inside : DeletedSCC child deleted v y)
      (edge : parent x (electionPhysicalParallelBranchEmbedding _ C y)) : child (project x) y := by
    have step := election_parallel_oneway_ENTIRE_directed_CUT_projects_ENTIRE_actual_FORWARD_PARENT data C backward noReturn x
      (electionPhysicalParallelBranchEmbedding _ C y) edge
    rw [election_parallel_oneway_ENTIRE_directed_CUT_retraction_FIXES_ALL_retained_physical_VERTICES] at step
    rcases step with stationary | arc
    · change project x=y at stationary
      exact False.elim (outside (stationary.symm ▸ inside))
    · exact arc
  have original := (election_parallel_oneway_ENTIRE_actual_A_TAG_IFF_original_FORWARD_AND_not_BIDIRECTED
    (sumListing (finListing 2) (partitionBlockListing vertices data.partition C))
    (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)).mp chosenTag
  let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition C)
  have sem := all_root_hu_implies_sem listing.elements listing.complete original.1.1.2.1
    (fun root => collapse_hu (original.1.1.2.2.2 root))
  exact congrArg (electionPhysicalParallelBranchEmbedding _ C)
    (sem deleted v inV.1 (project u) v (project p) q outU inV outP inQ
      (projectedEdge u v outU inV firstEdge) (projectedEdge p q outP inQ secondEdge))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A raw route in a DIFFERENT physical child which avoids SECOND
survives EVERY retained non-FIRST deletion of the selected child. -/
theorem election_parallel_oneway_ENTIRE_other_CHILD_raw_SECOND_deleted_PATHS_survive_ALL_A_NONFIRST_deletions {U : Type}
    (data : ElectionPhysicalParallelData U) (C D : Quotient data.partition) (different : D≠C)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0)
    (a b : Sum (Fin 2) (PartitionBlock data.partition D))
    (path : Reach (deleteVertex (electionPhysicalParallelLocalBranch data D) (Sum.inl 1)) a b) :
    Reach (deleteVertex (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted))
      (electionPhysicalParallelBranchEmbedding _ D a) (electionPhysicalParallelBranchEmbedding _ D b) := by
  have safe (w : Sum (Fin 2) (PartitionBlock data.partition D)) (notSecond : w≠Sum.inl 1) :
      electionPhysicalParallelBranchEmbedding _ D w≠electionPhysicalParallelBranchEmbedding _ C deleted := by
    cases deleted with
    | inl pole =>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
      · exact False.elim (notFirst rfl)
      · exact fun same => notSecond (election_physical_parallel_ENTIRE_branch_embedding_injective _ D _ _ same)
    | inr point =>
      cases w with
      | inl pole => exact fun same => by cases same
      | inr value =>
        intro same
        exact different (value.property.symm.trans ((congrArg (Quotient.mk data.partition) (Sum.inr.inj same)).trans point.property))
  exact reach_map (electionPhysicalParallelBranchEmbedding _ D)
    (fun x y edge => ⟨safe x edge.1,safe y edge.2.1,
      Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data D x y).mp edge.2.2).1⟩) path

/-- For any selected non-FIRST deletion, an original SCC meeting A
receives NO entry at an exterior private D vertex. All actual entry
targets are retained A vertices, DERIVED from the original populations. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_ENTRIES_to_SCC_meeting_A_HAVE_retained_TARGETS {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0)
    (anchor u v : Sum (Fin 2) U)
    (meeting : ∃ a : Sum (Fin 2) (PartitionBlock data.partition C),
      DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
        (electionPhysicalParallelBranchEmbedding _ C deleted) anchor (electionPhysicalParallelBranchEmbedding _ C a))
    (outside : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor u)
    (inside : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor v)
    (edge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false u v) :
    ∃ target : Sum (Fin 2) (PartitionBlock data.partition C),electionPhysicalParallelBranchEmbedding _ C target=v := by
  cases v with
  | inl pole => exact ⟨Sum.inl pole,rfl⟩
  | inr value =>
    by_cases member : Quotient.mk data.partition value=C
    · exact ⟨Sum.inr ⟨value,member⟩,rfl⟩
    · let D := Quotient.mk data.partition value
      let point : Sum (Fin 2) (PartitionBlock data.partition D) := Sum.inr ⟨value,rfl⟩
      let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition D)
      have firstInside := election_parallel_oneway_ENTIRE_actual_NATIVE_D_SCC_meeting_A_CONTAINS_ALL_directed_CUT_images
        vertices data C backward others deleted notFirst anchor (Sum.inr value) meeting inside
      have atFirst := election_parallel_oneway_ENTIRE_actual_NATIVE_D_CUT_ALL_other_PRIVATE_vertices_ARE_FIRST
        vertices data C D member (others D member) ⟨value,rfl⟩
      rw [atFirst] at firstInside
      have old : electionPhysicalParallelAssemble data u (Sum.inr value) := by
        rcases edge with old | forward | impossible
        · exact old
        · cases forward.2.2
        · cases impossible.1
      rcases election_factor_ENTIRE_actual_parallel_INCOMING_incidence data D u point old with atFirstPole | atSecondPole | ⟨source,hs,arc⟩
      · have impossible := congrArg (electionPhysicalParallelBranchEmbedding _ D) atFirstPole
        change (Sum.inr value : Sum (Fin 2) U)=Sum.inl 0 at impossible
        cases impossible
      · have impossible := congrArg (electionPhysicalParallelBranchEmbedding _ D) atSecondPole
        change (Sum.inr value : Sum (Fin 2) U)=Sum.inl 1 at impossible
        cases impossible
      · have outgoing := election_parallel_oneway_ENTIRE_actual_NATIVE_D_SECOND_HAS_NO_raw_OUTGOING
          listing (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) (others D member)
        have sourceNotSecond : source≠Sum.inl 1 := fun same => outgoing point (same ▸ arc)
        have rawRoute := (election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_vertices_HAVE_BOTH_raw_POLE_ROUTES
          listing (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) (others D member) source).1
        have avoiding := election_parallel_oneway_ENTIRE_actual_SINK_raw_PATHS_avoid_deleted_SINK
          (electionPhysicalParallelLocalBranch data D) (Sum.inl 1) outgoing (Sum.inl 0) source rawRoute sourceNotSecond
        have route := election_parallel_oneway_ENTIRE_other_CHILD_raw_SECOND_deleted_PATHS_survive_ALL_A_NONFIRST_deletions
          data C D member deleted notFirst (Sum.inl 0) source avoiding
        rw [hs] at route
        have sourceSafe := deleted_reach_endpoint_ne route firstInside.1
        exact False.elim (outside ⟨sourceSafe,reach_trans firstInside.2.1 route,
          reach_trans (reach_edge ⟨sourceSafe,inside.1,edge⟩) inside.2.2⟩)

/-- The COMPLETE original SEM clause for EVERY SCC meeting A, after
SECOND deletion or ANY A-private deletion. All sources AND targets are
the actual unrestricted parent vertices; target localization is proved. -/
theorem election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ALL_NONFIRST_SCCS_meeting_A_satisfy_WHOLE_original_SEM {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (chosenTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=2)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0)
    (anchor u v p q : Sum (Fin 2) U)
    (meeting : ∃ a : Sum (Fin 2) (PartitionBlock data.partition C),
      DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
        (electionPhysicalParallelBranchEmbedding _ C deleted) anchor (electionPhysicalParallelBranchEmbedding _ C a))
    (outsideU : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor u)
    (insideV : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor v)
    (outsideP : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor p)
    (insideQ : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor q)
    (firstEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false u v)
    (secondEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false p q) : v=q := by
  obtain ⟨b,hb⟩ := election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_ENTRIES_to_SCC_meeting_A_HAVE_retained_TARGETS
    vertices data C backward others deleted notFirst anchor u v meeting outsideU insideV firstEdge
  obtain ⟨d,hd⟩ := election_parallel_oneway_ENTIRE_actual_NATIVE_D_ALL_ENTRIES_to_SCC_meeting_A_HAVE_retained_TARGETS
    vertices data C backward others deleted notFirst anchor p q meeting outsideP insideQ secondEdge
  have equal := election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ALL_NONFIRST_ALL_sources_retained_TARGETS_satisfy_original_SEM
    vertices data C backward chosenTag others deleted notFirst anchor u p b d outsideU
    (hb ▸ insideV) outsideP (hd ▸ insideQ) (hb ▸ firstEdge) (hd ▸ secondEdge)
  exact hb.symm.trans (equal.trans hd)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The OTHER remaining original case: an SCC avoiding ALL of A is
contained in ONE actual D branch. BOTH original SCC path maps and every
entry source are recovered there; D's SECOND-root SEM gives equality.
This covers SECOND and EVERY A-private deletion without a grammar. -/
theorem election_parallel_oneway_ENTIRE_actual_NATIVE_D_SCCS_disjoint_A_satisfy_WHOLE_original_SEM {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0)
    (anchor u v p q : Sum (Fin 2) U)
    (absent : ¬∃ a : Sum (Fin 2) (PartitionBlock data.partition C),
      DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
        (electionPhysicalParallelBranchEmbedding _ C deleted) anchor (electionPhysicalParallelBranchEmbedding _ C a))
    (outsideU : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor u)
    (insideV : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor v)
    (outsideP : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor p)
    (insideQ : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor q)
    (firstEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false u v)
    (secondEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false p q) : v=q := by
  let parent := electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false
  let root := electionPhysicalParallelBranchEmbedding data.partition C deleted
  let region := DeletedSCC parent root anchor
  have outsidePole (pole : Fin 2) : ¬region (Sum.inl pole) := fun member => absent ⟨Sum.inl pole,member⟩
  have privateVertex (w : Sum (Fin 2) U) (member : region w) : ∃ value : U,Sum.inr value=w := by
    cases w with
    | inl pole => exact False.elim (outsidePole pole member)
    | inr value => exact ⟨value,rfl⟩
  obtain ⟨value,hv⟩ := privateVertex v insideV
  let D := Quotient.mk data.partition value
  let b : Sum (Fin 2) (PartitionBlock data.partition D) := Sum.inr ⟨value,rfl⟩
  have hb : electionPhysicalParallelBranchEmbedding _ D b=v := hv
  have different : D≠C := fun same => absent ⟨Sum.inr ⟨value,same⟩,
    (by change region (Sum.inr value);rw [hv];exact insideV)⟩
  have rawLeaving (x y : Sum (Fin 2) U) (member : region x) (edge : parent x y) :
      electionPhysicalParallelAssemble data x y := by
    rcases edge with old | forward | impossible
    · exact old
    · exact False.elim (outsidePole 0 (forward.2.1 ▸ member))
    · cases impossible.1
  have rawEntering (x y : Sum (Fin 2) U) (member : region y) (edge : parent x y) :
      electionPhysicalParallelAssemble data x y := by
    rcases edge with old | forward | impossible
    · exact old
    · exact False.elim (outsidePole 1 (forward.2.2 ▸ member))
    · cases impossible.1
  have pathLocal (w : Sum (Fin 2) U) (path : Reach (inside parent region) v w) :
      ∃ z : Sum (Fin 2) (PartitionBlock data.partition D),electionPhysicalParallelBranchEmbedding _ D z=w := by
    induction path with
    | refl => exact ⟨b,hb⟩
    | @tail before after path edge ih =>
      obtain ⟨a,ha⟩ := ih
      have old := rawLeaving before after edge.1 edge.2.2
      rcases election_factor_ENTIRE_actual_parallel_OUTGOING_incidence data D a after (ha ▸ old) with atFirst | atSecond | ⟨z,hz,_⟩
      · have member := edge.1
        rw [←ha,atFirst] at member
        exact False.elim (outsidePole 0 member)
      · have member := edge.1
        rw [←ha,atSecond] at member
        exact False.elim (outsidePole 1 member)
      · exact ⟨z,hz⟩
  have allLocal (w : Sum (Fin 2) U) (member : region w) :
      ∃ z : Sum (Fin 2) (PartitionBlock data.partition D),electionPhysicalParallelBranchEmbedding _ D z=w :=
    pathLocal w (deleted_scc_strong insideV member)
  obtain ⟨d,hd⟩ := allLocal q insideQ
  have sourceLocal (x : Sum (Fin 2) U) (y : Sum (Fin 2) (PartitionBlock data.partition D))
      (member : region (electionPhysicalParallelBranchEmbedding _ D y))
      (edge : parent x (electionPhysicalParallelBranchEmbedding _ D y)) :
      ∃ a : Sum (Fin 2) (PartitionBlock data.partition D),electionPhysicalParallelBranchEmbedding _ D a=x := by
    rcases election_factor_ENTIRE_actual_parallel_INCOMING_incidence data D x y (rawEntering _ _ member edge) with atFirst | atSecond | ⟨a,ha,_⟩
    · rw [atFirst] at member;exact False.elim (outsidePole 0 member)
    · rw [atSecond] at member;exact False.elim (outsidePole 1 member)
    · exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := sourceLocal u b (hb ▸ insideV) (hb ▸ firstEdge)
  obtain ⟨c,hc⟩ := sourceLocal p d (hd ▸ insideQ) (hd ▸ secondEdge)
  have safe (x : Sum (Fin 2) (PartitionBlock data.partition D)) (member : region (electionPhysicalParallelBranchEmbedding _ D x)) : x≠Sum.inl 1 := by
    intro same
    rw [same] at member
    exact outsidePole 1 member
  have includeForward (x y : Sum (Fin 2) U) (edge : parent x y) :
      electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true true x y :=
    edge.elim Or.inl (fun arc => arc.elim (fun forward => Or.inr (Or.inl forward))
      (fun impossible => False.elim (Bool.false_ne_true impossible.1)))
  have projectedPath (x y : Sum (Fin 2) (PartitionBlock data.partition D))
      (mx : region (electionPhysicalParallelBranchEmbedding _ D x)) (my : region (electionPhysicalParallelBranchEmbedding _ D y)) :
      Reach (deleteVertex (electionPhysicalParallelAugmentedChild data D) (Sum.inl 1)) x y := by
    have path := deleted_scc_strong mx my
    have projected := reach_map (F:=deleteVertex (electionPhysicalParallelAugmentedChild data D) (Sum.inl 1))
      (electionPhysicalParallelChildRetraction data D 0)
      (fun before after edge => by
        obtain ⟨i,hi⟩ := allLocal before edge.1
        obtain ⟨j,hj⟩ := allLocal after edge.2.1
        have mi : region (electionPhysicalParallelBranchEmbedding _ D i) := hi ▸ edge.1
        have mj : region (electionPhysicalParallelBranchEmbedding _ D j) := hj ▸ edge.2.1
        have step := (election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data D i j).mpr
          (by rw [hi,hj];exact includeForward before after edge.2.2)
        rw [←hi,←hj,election_physical_child_ENTIRE_retraction_fixes_embedding,election_physical_child_ENTIRE_retraction_fixes_embedding]
        exact ⟨safe i mi,safe j mj,step⟩) path
    rw [election_physical_child_ENTIRE_retraction_fixes_embedding,election_physical_child_ENTIRE_retraction_fixes_embedding] at projected
    exact projected
  have rawStep (x y : Sum (Fin 2) (PartitionBlock data.partition D))
      (edge : deleteVertex (electionPhysicalParallelAugmentedChild data D) (Sum.inl 1) x y) :
      deleteVertex (electionPhysicalParallelLocalBranch data D) (Sum.inl 1) x y := by
    refine ⟨edge.1,edge.2.1,?_⟩
    rcases edge.2.2 with old | forward | reverse
    · exact old
    · exact False.elim (edge.2.1 forward.2.2)
    · exact False.elim (edge.1 reverse.2.1)
  have out (x : Sum (Fin 2) (PartitionBlock data.partition D)) (hx : electionPhysicalParallelBranchEmbedding _ D x=u)
      (outside : ¬region u) : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data D) (Sum.inl 1) b x := by
    intro member
    have forward := election_parallel_oneway_ENTIRE_other_CHILD_raw_SECOND_deleted_PATHS_survive_ALL_A_NONFIRST_deletions
      data C D different deleted notFirst b x (reach_mono rawStep member.2.1)
    have reverse := election_parallel_oneway_ENTIRE_other_CHILD_raw_SECOND_deleted_PATHS_survive_ALL_A_NONFIRST_deletions
      data C D different deleted notFirst x b (reach_mono rawStep member.2.2)
    rw [hb,hx] at forward reverse
    exact outside ⟨deleted_reach_endpoint_ne forward insideV.1,sameSCC_trans insideV.2 ⟨forward,reverse⟩⟩
  have outA := out a ha outsideU
  have outC : ¬DeletedSCC (electionPhysicalParallelAugmentedChild data D) (Sum.inl 1) b c := by
    intro member
    have forward := election_parallel_oneway_ENTIRE_other_CHILD_raw_SECOND_deleted_PATHS_survive_ALL_A_NONFIRST_deletions
      data C D different deleted notFirst b c (reach_mono rawStep member.2.1)
    have reverse := election_parallel_oneway_ENTIRE_other_CHILD_raw_SECOND_deleted_PATHS_survive_ALL_A_NONFIRST_deletions
      data C D different deleted notFirst c b (reach_mono rawStep member.2.2)
    rw [hb,hc] at forward reverse
    exact outsideP ⟨deleted_reach_endpoint_ne forward insideV.1,sameSCC_trans insideV.2 ⟨forward,reverse⟩⟩
  have inB : DeletedSCC (electionPhysicalParallelAugmentedChild data D) (Sum.inl 1) b b := ⟨safe b (hb ▸ insideV),.refl,.refl⟩
  have inD : DeletedSCC (electionPhysicalParallelAugmentedChild data D) (Sum.inl 1) b d :=
    ⟨safe d (hd ▸ insideQ),projectedPath b d (hb ▸ insideV) (hd ▸ insideQ),projectedPath d b (hd ▸ insideQ) (hb ▸ insideV)⟩
  have table : ∀ f r z : Bool,electionOriginalNetworkClosureTag (f,r,z)=12→z=true := by
    intro f r z
    cases f <;> cases r <;> cases z <;> simp [electionOriginalNetworkClosureTag]
  let listing := sumListing (finListing 2) (partitionBlockListing vertices data.partition D)
  have signature := election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits listing
    (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)
  have proper : ElectionOriginalProperBlockCondition (electionPhysicalParallelAugmentedChild data D) :=
    of_decide_eq_true ((congrArg (fun s : Bool×Bool×Bool => s.2.2) signature).symm.trans (table _ _ _ (others D different)))
  have sem := all_root_hu_implies_sem listing.elements listing.complete proper.1.2.1
    (fun root => collapse_hu (proper.1.2.2.2 root))
  have equal := sem (Sum.inl 1) b inB.1 a b c d outA inB outC inD
    ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data D a b).mpr (by rw [ha,hb];exact includeForward _ _ firstEdge))
    ((election_parallel_ENTIRE_augmented_child_IS_WHOLE_parent_INDUCED data D c d).mpr (by rw [hc,hd];exact includeForward _ _ secondEdge))
  exact hb.symm.trans ((congrArg (electionPhysicalParallelBranchEmbedding _ D) equal).trans hd)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH original SCC cases yield full SEM after SECOND or ANY A-private deletion. -/
theorem election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ALL_NONFIRST_deletions_satisfy_WHOLE_original_SEM {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (chosenTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=2)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12)
    (deleted : Sum (Fin 2) (PartitionBlock data.partition C)) (notFirst : deleted≠Sum.inl 0)
    (anchor u v p q : Sum (Fin 2) U)
    (outsideU : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor u)
    (insideV : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor v)
    (outsideP : ¬DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor p)
    (insideQ : DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
      (electionPhysicalParallelBranchEmbedding _ C deleted) anchor q)
    (firstEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false u v)
    (secondEdge : electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false p q) : v=q := by
  by_cases meeting : ∃ a : Sum (Fin 2) (PartitionBlock data.partition C),
      DeletedSCC (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false)
        (electionPhysicalParallelBranchEmbedding _ C deleted) anchor (electionPhysicalParallelBranchEmbedding _ C a)
  · exact election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ALL_NONFIRST_SCCS_meeting_A_satisfy_WHOLE_original_SEM
      vertices data C backward chosenTag others deleted notFirst anchor u v p q meeting outsideU insideV outsideP insideQ firstEdge secondEdge
  · exact election_parallel_oneway_ENTIRE_actual_NATIVE_D_SCCS_disjoint_A_satisfy_WHOLE_original_SEM
      vertices data C others deleted notFirst anchor u v p q meeting outsideU insideV outsideP insideQ firstEdge secondEdge

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- ENTIRE original every-deleted-root SEM for independent A/D physical
assemblies. FIRST, SECOND, A-private and every OTHER private root are
all covered, with every original SCC and both complete entry arcs. -/
theorem election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ASSEMBLY_has_FULL_original_SEM {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (chosenTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=2)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12) :
    SingleEntryAfterDeletion (electionOriginalPoleClosure (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) true false) := by
  intro root anchor notRoot u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
  cases root with
  | inl pole =>
    rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
    · exact election_parallel_oneway_ENTIRE_independent_A_D_FIRST_POLE_satisfies_original_SEM
        vertices data C chosenTag others anchor notRoot u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
    · exact election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ALL_NONFIRST_deletions_satisfy_WHOLE_original_SEM
        vertices data C backward chosenTag others (Sum.inl 1)
        (by intro same;have values:=congrArg Fin.val (Sum.inl.inj same);omega)
        anchor u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
  | inr value =>
    by_cases member : Quotient.mk data.partition value=C
    · exact election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ALL_NONFIRST_deletions_satisfy_WHOLE_original_SEM
        vertices data C backward chosenTag others (Sum.inr ⟨value,member⟩) (by intro same;cases same)
        anchor u v p q outsideU insideV outsideP insideQ firstEdge secondEdge
    · exact election_parallel_oneway_ENTIRE_independent_A_D_ALL_other_CHILD_private_ROOTS_satisfy_original_SEM
        vertices data C chosenTag others value member anchor notRoot u v p q outsideU insideV outsideP insideQ firstEdge secondEdge

/-- The genuine independent A/D constructor is VALID on the ENTIRE
original graph domain: full SEM gives EVERY root's literal collapse,
and the actual full native parent output is A. No validity premise is
carried into the independent source population. -/
theorem election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ASSEMBLY_RETURNS_original_A {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (backward : data.backward=false)
    (chosenTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=2)
    (others : ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=2 := by
  have clauses := election_parallel_oneway_ENTIRE_independent_A_D_ASSEMBLY_structural_CLAUSES_AND_exact_remaining_ROOT_test
    vertices data C chosenTag others
  have sem := election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ASSEMBLY_has_FULL_original_SEM vertices data C backward chosenTag others
  let listing := sumListing (finListing 2) vertices
  apply clauses.2.2.2.2.mpr
  intro root
  exact (finite_collapse_iff_hu listing.elements listing.complete (clauses.2.1 root)).mpr
    (sem_implies_all_root_hu listing.elements listing.complete clauses.2.1 sem root)

/-- BOTH directions of the ENTIRE original one-way A P constructor:
exactly ONE actual A child, ALL others D, and no reverse pole flag.
The distinguished child and domains are DERIVED from actual parents;
the reverse population has full original SEM/HU/collapse proved above. -/
theorem election_parallel_oneway_ENTIRE_original_WHOLE_P_A_IFF_literal_BACKWARD_FALSE_UNIQUE_A_AND_other_D {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=2 ↔
    data.backward=false ∧ ∃ C : Quotient data.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=2 ∧
      ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12 := by
  constructor
  · intro tag
    have forbidden := election_parallel_oneway_ENTIRE_original_A_FORBIDS_actual_REVERSE_POLE_ARC
      (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) tag
    have backward : data.backward=false := by
      cases flag : data.backward with
      | false => rfl
      | true => exact False.elim (forbidden (Or.inl (Or.inr ⟨rfl,rfl,flag⟩)))
    obtain ⟨C,chosen,others,_⟩ := election_parallel_oneway_ENTIRE_original_PARENT_RECOVERS_UNIQUE_A_AND_ALL_other_D
      vertices data 0 1 (by intro same;have values:=congrArg Fin.val same;omega) tag
    exact ⟨backward,C,chosen,others⟩
  · rintro ⟨backward,C,chosen,others⟩
    exact election_parallel_oneway_ENTIRE_independent_NATIVE_A_D_ASSEMBLY_RETURNS_original_A vertices data C backward chosen others

/-- The SAME complete native P source implements the exact original
A constructor IFF under ANY physical quotient listing. This is a
constructor theorem, not yet its multiset/pole-weight counting formula. -/
theorem election_parallel_oneway_ENTIRE_WHOLE_actual_NATIVE_P_SOURCE_A_IFF_exact_original_A_D_CONSTRUCTOR {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (classes : FiniteListing (Quotient data.partition)) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalExecutablePoleClosureMap data.forward data.backward
        (electionSPNativeParallelFold (fun C => electionOriginalBlockFiniteCode
          (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)) classes.elements)))=2 ↔
    data.backward=false ∧ ∃ C : Quotient data.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=2 ∧
      ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12 := by
  rw [←election_sp_native_ENTIRE_actual_P_graph_ANY_class_listing vertices data domain classes]
  exact election_parallel_oneway_ENTIRE_original_WHOLE_P_A_IFF_literal_BACKWARD_FALSE_UNIQUE_A_AND_other_D vertices data

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual pole exchange commutes with EVERY original physical child
restriction, on its SAME private population and SAME actual class. -/
theorem election_parallel_oneway_ENTIRE_actual_POLE_EXCHANGE_preserves_ALL_physical_CHILD_graphs {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition) :
    electionPhysicalParallelLocalBranch (electionPhysicalParallelExchange data) C=
      transportedRelation (electionSPPoleSwapLabels (PartitionBlock data.partition C)) (electionPhysicalParallelLocalBranch data C) := by
  induction C using Quotient.inductionOn with
  | h anchor =>
    funext a b
    rcases a with a | a <;> rcases b with b | b
    all_goals try rcases election_mso_series_ENTIRE_two_pole_cases a with rfl | rfl
    all_goals try rcases election_mso_series_ENTIRE_two_pole_cases b with rfl | rfl
    all_goals rfl

theorem election_parallel_oneway_ENTIRE_actual_POLE_EXCHANGE_ALL_physical_CHILD_full_NATIVE_CODES {U : Type}
    (data : ElectionPhysicalParallelData U) (C : Quotient data.partition) :
    electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch (electionPhysicalParallelExchange data) C) (Sum.inl 0) (Sum.inl 1)=
      electionOriginalExecutablePoleSwap (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)) := by
  rw [election_parallel_oneway_ENTIRE_actual_POLE_EXCHANGE_preserves_ALL_physical_CHILD_graphs]
  exact (election_sp_states_ENTIRE_actual_normalized_exchange _).symm

/-- BOTH directions of the ENTIRE original mirror B P constructor:
exactly ONE actual B child, ALL others C, and no forward pole flag.
The proof transports the full independent A/D validity through ACTUAL
pole exchange, never an assumed edge-reversal invariance. -/
theorem election_parallel_oneway_ENTIRE_original_WHOLE_P_B_IFF_literal_FORWARD_FALSE_UNIQUE_B_AND_other_C {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=4 ↔
    data.forward=false ∧ ∃ C : Quotient data.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=4 ∧
      ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=10 := by
  have parentSwap : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble (electionPhysicalParallelExchange data)) (Sum.inl 0) (Sum.inl 1)))=2 ↔
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=4 := by
    rw [election_physical_parallel_ENTIRE_exchange_original_native_code,election_mso_native_poles_ENTIRE_original_swap_code]
    exact (election_parallel_oneway_ENTIRE_actual_POLE_SWAP_A_B_AND_C_D_TAGS
      (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)).1
  have childSwap (C : Quotient data.partition) :
      (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch (electionPhysicalParallelExchange data) C) (Sum.inl 0) (Sum.inl 1)))=2 ↔
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=4) ∧
      (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch (electionPhysicalParallelExchange data) C) (Sum.inl 0) (Sum.inl 1)))=12 ↔
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=10) := by
    rw [election_parallel_oneway_ENTIRE_actual_POLE_EXCHANGE_ALL_physical_CHILD_full_NATIVE_CODES,election_mso_native_poles_ENTIRE_original_swap_code]
    exact election_parallel_oneway_ENTIRE_actual_POLE_SWAP_A_B_AND_C_D_TAGS
      (sumListing (finListing 2) (partitionBlockListing vertices data.partition C)) (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
  constructor
  · intro tag
    obtain ⟨flag,C,chosen,others⟩ := (election_parallel_oneway_ENTIRE_original_WHOLE_P_A_IFF_literal_BACKWARD_FALSE_UNIQUE_A_AND_other_D
      vertices (electionPhysicalParallelExchange data)).mp (parentSwap.mpr tag)
    exact ⟨flag,C,(childSwap C).1.mp chosen,(fun D different => (childSwap D).2.mp (others D different))⟩
  · rintro ⟨flag,C,chosen,others⟩
    apply parentSwap.mp
    exact (election_parallel_oneway_ENTIRE_original_WHOLE_P_A_IFF_literal_BACKWARD_FALSE_UNIQUE_A_AND_other_D
      vertices (electionPhysicalParallelExchange data)).mpr
      ⟨flag,C,(childSwap C).1.mpr chosen,(fun D different => (childSwap D).2.mpr (others D different))⟩

/-- The SAME complete native P source implements the exact original
B/C mirror constructor under ANY complete physical quotient word. -/
theorem election_parallel_oneway_ENTIRE_WHOLE_actual_NATIVE_P_SOURCE_B_IFF_exact_original_B_C_CONSTRUCTOR {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (classes : FiniteListing (Quotient data.partition)) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalExecutablePoleClosureMap data.forward data.backward
        (electionSPNativeParallelFold (fun C => electionOriginalBlockFiniteCode
          (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)) classes.elements)))=4 ↔
    data.forward=false ∧ ∃ C : Quotient data.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=4 ∧
      ∀ D : Quotient data.partition,D≠C→electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=10 := by
  rw [←election_sp_native_ENTIRE_actual_P_graph_ANY_class_listing vertices data domain classes]
  exact election_parallel_oneway_ENTIRE_original_WHOLE_P_B_IFF_literal_FORWARD_FALSE_UNIQUE_B_AND_other_C vertices data

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionOriginalParallelProfileSetFlags {U : Type} (profile : ElectionSPParallelSeriesProfile U)
    (forward backward : Bool) : ElectionSPParallelSeriesProfile U := {profile with forward:=forward,backward:=backward}

/-- Independent actual unordered S-branch stock: ONE original A
branch and EVERY other original D branch; no parent graph is tested. -/
def ElectionOriginalParallelAChildPattern {U : Type} (profile : ElectionSPParallelSeriesProfile U) : Prop :=
  ∃ C : Quotient profile.partition,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch C).val))=2 ∧
    ∀ D : Quotient profile.partition,D≠C→
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch D).val))=12

/-- Flag-free physical child frames retain every actual quotient cell
and independent genuine S spine. Literal flags are independently counted. -/
abbrev ElectionOriginalParallelAChildFrame (U : Type) :=
  {profile : ElectionSPParallelSeriesProfile U //
    profile.forward=false ∧ profile.backward=false ∧ ElectionOriginalParallelAChildPattern profile}

def ElectionOriginalParallelFrameMultiple {U : Type} (frame : ElectionOriginalParallelAChildFrame U) : Prop :=
  ∃ C D : Quotient frame.val.partition,C≠D

abbrev ElectionOriginalParallelAFlagChoices {U : Type} (frame : ElectionOriginalParallelAChildFrame U) :=
  {flag : Bool // flag=true ∨ ElectionOriginalParallelFrameMultiple frame}

/-- Exact original native P constructor on the genuine unordered
physical S-spine profile, with every child graph/code bridge retained. -/
theorem election_parallel_flags_ENTIRE_actual_PROFILE_A_IFF_independent_CHILD_pattern {U : Type}
    (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile))=2 ↔
      profile.backward=false ∧ ElectionOriginalParallelAChildPattern profile := by
  rw [election_sp_profile_ENTIRE_native_SAME_actual_graph,←election_sp_profile_ENTIRE_literal_quotient_union vertices profile]
  let data := electionSPParallelSeriesProfileData vertices profile
  have codes (C : Quotient profile.partition) :
      electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)=
        electionSPSeriesSpineNative (profile.branch C).val := by
    rw [election_sp_profile_ENTIRE_data_local_graph]
    exact (election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph (profile.branch C).val).symm
  have law := election_parallel_oneway_ENTIRE_original_WHOLE_P_A_IFF_literal_BACKWARD_FALSE_UNIQUE_A_AND_other_D vertices data
  change _ ↔profile.backward=false ∧ ∃ C : Quotient profile.partition,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch C).val))=2 ∧
    ∀ D : Quotient profile.partition,D≠C→
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch D).val))=12
  constructor
  · intro tag
    obtain ⟨flag,C,chosen,others⟩ := law.mp tag
    rw [codes C] at chosen
    refine ⟨flag,C,chosen,?_⟩
    intro D different
    have item := others D different
    rw [codes D] at item
    exact item
  · rintro ⟨flag,C,chosen,others⟩
    apply law.mpr
    refine ⟨flag,C,?_,?_⟩
    · rw [codes C];exact chosen
    · intro D different
      rw [codes D]
      exact others D different

/-- BOTH complete physical primitive-P-A/profile-to-independent-frame
maps. Empty D remainder has ONE literal flag; nonempty remainder has
BOTH. No parent-validity test is stored in the independent stock. -/
noncomputable def electionOriginalParallelAProfileFlagLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso {profile : ElectionSPParallelSeriesProfile U // ElectionSPParallelSeriesProfileFactorShape profile ∧
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile))=2}
      (Sigma (fun frame : ElectionOriginalParallelAChildFrame U => ElectionOriginalParallelAFlagChoices frame)) where
  forward profile := by
    have original := (election_parallel_flags_ENTIRE_actual_PROFILE_A_IFF_independent_CHILD_pattern vertices profile.val).mp profile.property.2
    let frame : ElectionOriginalParallelAChildFrame U :=
      ⟨electionOriginalParallelProfileSetFlags profile.val false false,rfl,rfl,original.2⟩
    have allowed : profile.val.forward=true ∨ ElectionOriginalParallelFrameMultiple frame := by
      rcases profile.property.1 with (forward | backward) | multiple
      · exact Or.inl forward
      · exact False.elim (Bool.false_ne_true (original.1.symm.trans backward))
      · exact Or.inr multiple
    exact ⟨frame,⟨profile.val.forward,allowed⟩⟩
  backward pair := by
    let profile := electionOriginalParallelProfileSetFlags pair.fst.val pair.snd.val false
    have shape : ElectionSPParallelSeriesProfileFactorShape profile :=
      pair.snd.property.elim (fun yes => Or.inl (Or.inl yes)) Or.inr
    have tag := (election_parallel_flags_ENTIRE_actual_PROFILE_A_IFF_independent_CHILD_pattern vertices profile).mpr
      ⟨rfl,pair.fst.property.2.2⟩
    exact ⟨profile,shape,tag⟩
  left_inverse profile := by
    apply Subtype.ext
    change electionOriginalParallelProfileSetFlags (electionOriginalParallelProfileSetFlags profile.val false false) profile.val.forward false=profile.val
    exact election_sp_profile_ENTIRE_profile_ext
      (first:=electionOriginalParallelProfileSetFlags (electionOriginalParallelProfileSetFlags profile.val false false) profile.val.forward false)
      (second:=profile.val) rfl rfl
      ((election_parallel_flags_ENTIRE_actual_PROFILE_A_IFF_independent_CHILD_pattern vertices profile.val).mp profile.property.2).1.symm HEq.rfl
  right_inverse pair := by
    rcases pair with ⟨⟨⟨partition,forward,backward,branch⟩,frameProof⟩,⟨flag,flagProof⟩⟩
    rcases frameProof with ⟨noForward,noBackward,children⟩
    change forward=false at noForward
    change backward=false at noBackward
    cases noForward
    cases noBackward
    rfl

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_parallel_flags_ENTIRE_actual_PRIMITIVE_SOURCE_profile_EVALUATION {U : Type}
    (vertices : FiniteListing U) (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionSPParallelSeriesProfileEvaluate ((electionSPPrimitiveFactorSeriesProfileLabels vertices).forward factor).val=factor.val :=
  (election_sp_profile_ENTIRE_literal_quotient_union vertices _).symm.trans
    (congrArg Subtype.val ((electionSPPrimitiveFactorSeriesProfileLabels vertices).left_inverse factor))

theorem election_parallel_flags_ENTIRE_actual_PRIMITIVE_SOURCE_profile_full_NATIVE_CODE {U : Type}
    (vertices : FiniteListing U) (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionSPParallelSeriesProfileNative vertices ((electionSPPrimitiveFactorSeriesProfileLabels vertices).forward factor).val=
      electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1) :=
  (election_sp_profile_ENTIRE_native_SAME_actual_graph vertices _).trans
    (congrArg (fun G => electionOriginalBlockFiniteCode G (Sum.inl 0) (Sum.inl 1))
      (election_parallel_flags_ENTIRE_actual_PRIMITIVE_SOURCE_profile_EVALUATION vertices factor))

/-- BOTH original primitive graph/independent physical frame-plus-flag
maps, with the SAME actual native P source and every source graph pin. -/
noncomputable def electionOriginalParallelAGraphFlagLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso {factor : ElectionSPTerminalIrreducibleFactor U //
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2}
      (Sigma (fun frame : ElectionOriginalParallelAChildFrame U => ElectionOriginalParallelAFlagChoices frame)) := by
  let profiles := electionSPPrimitiveFactorSeriesProfileLabels vertices
  let restricted := markedSubtypeLabels profiles
    (fun factor => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2)
    (fun profile => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPParallelSeriesProfileNative vertices profile.val))=2)
    (fun factor => by rw [election_parallel_flags_ENTIRE_actual_PRIMITIVE_SOURCE_profile_full_NATIVE_CODE])
  let flatten : LabelIso
      {profile : {p : ElectionSPParallelSeriesProfile U // ElectionSPParallelSeriesProfileFactorShape p} //
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile.val))=2}
      {profile : ElectionSPParallelSeriesProfile U // ElectionSPParallelSeriesProfileFactorShape profile ∧
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile))=2} := {
    forward := fun profile => ⟨profile.val.val,profile.val.property,profile.property⟩
    backward := fun profile => ⟨⟨profile.val,profile.property.1⟩,profile.property.2⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact restricted.trans (flatten.trans (electionOriginalParallelAProfileFlagLabels vertices))

theorem election_parallel_flags_ENTIRE_ORDINARY_action_commutes_ALL_literal_FLAG_settings {U W : Type}
    (labels : LabelIso U W) (profile : ElectionSPParallelSeriesProfile U) (forward backward : Bool) :
    electionSPParallelSeriesProfileAction false labels (electionOriginalParallelProfileSetFlags profile forward backward)=
      electionOriginalParallelProfileSetFlags (electionSPParallelSeriesProfileAction false labels profile) forward backward := rfl

/-- Ordinary fixedness depends on the actual physical partition and
branch objects, independently of BOTH literal pole flags. -/
theorem election_parallel_flags_ENTIRE_ORDINARY_actual_PROFILE_FIXED_IFF_flag_erased_PROFILE_FIXED {U : Type}
    (labels : LabelIso U U) (profile : ElectionSPParallelSeriesProfile U) :
    electionSPParallelSeriesProfileAction false labels profile=profile ↔
      electionSPParallelSeriesProfileAction false labels (electionOriginalParallelProfileSetFlags profile false false)=
        electionOriginalParallelProfileSetFlags profile false false := by
  constructor
  · intro fixed
    rw [election_parallel_flags_ENTIRE_ORDINARY_action_commutes_ALL_literal_FLAG_settings,fixed]
  · intro fixed
    have restored := congrArg (fun p => electionOriginalParallelProfileSetFlags p profile.forward profile.backward) fixed
    rw [election_parallel_flags_ENTIRE_ORDINARY_action_commutes_ALL_literal_FLAG_settings] at restored
    have left : electionOriginalParallelProfileSetFlags
        (electionOriginalParallelProfileSetFlags (electionSPParallelSeriesProfileAction false labels profile) false false)
        profile.forward profile.backward=electionSPParallelSeriesProfileAction false labels profile := by
      cases profile
      rfl
    have right : electionOriginalParallelProfileSetFlags
        (electionOriginalParallelProfileSetFlags profile false false) profile.forward profile.backward=profile := by
      cases profile
      rfl
    exact left.symm.trans (restored.trans right)

theorem election_parallel_flags_ENTIRE_actual_GRAPH_FRAME_maps_preserve_ORDINARY_FIXED_objects {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (graph : {factor : ElectionSPTerminalIrreducibleFactor U //
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2}) :
    electionSPParallelSeriesProfileAction false labels ((electionOriginalParallelAGraphFlagLabels vertices).forward graph).fst.val=
      ((electionOriginalParallelAGraphFlagLabels vertices).forward graph).fst.val ↔
      transportedRelation (electionSPPhysicalPoleActionLabels false labels) graph.val.val=graph.val.val := by
  let profile := ((electionSPPrimitiveFactorSeriesProfileLabels vertices).forward graph.val).val
  have graphProfile := election_sp_profile_action_ENTIRE_actual_fixed_OBJECT_iff vertices false labels profile
  rw [election_parallel_flags_ENTIRE_actual_PRIMITIVE_SOURCE_profile_EVALUATION] at graphProfile
  have erased := election_parallel_flags_ENTIRE_ORDINARY_actual_PROFILE_FIXED_IFF_flag_erased_PROFILE_FIXED labels profile
  exact erased.symm.trans graphProfile.symm

/-- BOTH actual original ordinary-fixed P-A graph/independent fixed
child-frame maps. The fixedness constraint reads literal physical
objects, not equality of native codes or separately fixed children. -/
noncomputable def electionOriginalParallelAOrdinaryFixedGraphFlagLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso
      {graph : {factor : ElectionSPTerminalIrreducibleFactor U //
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2} //
        transportedRelation (electionSPPhysicalPoleActionLabels false labels) graph.val.val=graph.val.val}
      (Sigma (fun frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val} =>
        ElectionOriginalParallelAFlagChoices frame.val)) := by
  let iso := electionOriginalParallelAGraphFlagLabels vertices
  let restricted := markedSubtypeLabels iso
    (fun graph => transportedRelation (electionSPPhysicalPoleActionLabels false labels) graph.val.val=graph.val.val)
    (fun pair => electionSPParallelSeriesProfileAction false labels pair.fst.val=pair.fst.val)
    (election_parallel_flags_ENTIRE_actual_GRAPH_FRAME_maps_preserve_ORDINARY_FIXED_objects vertices labels)
  let regroup : LabelIso
      {pair : Sigma (fun frame : ElectionOriginalParallelAChildFrame U => ElectionOriginalParallelAFlagChoices frame) //
        electionSPParallelSeriesProfileAction false labels pair.fst.val=pair.fst.val}
      (Sigma (fun frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val} =>
        ElectionOriginalParallelAFlagChoices frame.val)) := {
    forward := fun pair => ⟨⟨pair.val.fst,pair.property⟩,pair.val.snd⟩
    backward := fun pair => ⟨⟨pair.fst.val,pair.snd⟩,pair.fst.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact restricted.trans regroup

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete original graph listing is a finiteness witness for the
population count, not a replacement production counting evaluator. -/
noncomputable def electionOriginalParallelAGraphListing {U : Type} (vertices : FiniteListing U) :
    FiniteListing {factor : ElectionSPTerminalIrreducibleFactor U //
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2} :=
  let whole := sumListing (finListing 2) vertices
  let factors : FiniteListing (ElectionSPTerminalIrreducibleFactor U) :=
    subtypeListing (relationListing whole.elements whole.complete)
      (fun E => ElectionPhysicalTwoTerminalDomain E ∧ Strong (UndirectedSupport E) ∧ ∀ joint,¬ElectionPhysicalTerminalSeparator E joint)
  subtypeListing factors (fun factor => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
    (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2)

/-- The frame population is independently defined by its physical
children. The proved graph/frame bijection supplies finite coverage. -/
noncomputable def electionOriginalParallelAChildFrameListing {U : Type} (vertices : FiniteListing U) :
    FiniteListing (ElectionOriginalParallelAChildFrame U) :=
  let graphs := electionOriginalParallelAGraphListing vertices
  let iso := electionOriginalParallelAGraphFlagLabels vertices
  listingFromCover (graphs.elements.map (fun graph => (iso.forward graph).fst)) (fun frame => by
    let pair : Sigma (fun f : ElectionOriginalParallelAChildFrame U => ElectionOriginalParallelAFlagChoices f) := ⟨frame,⟨true,Or.inl rfl⟩⟩
    exact List.mem_map.mpr ⟨iso.backward pair,graphs.complete _,congrArg Sigma.fst (iso.right_inverse pair)⟩)

noncomputable def electionOriginalParallelAFlagListing {U : Type} (frame : ElectionOriginalParallelAChildFrame U) :
    FiniteListing (ElectionOriginalParallelAFlagChoices frame) :=
  subtypeListing boolListing (fun flag => flag=true ∨ ElectionOriginalParallelFrameMultiple frame)

theorem election_parallel_flags_ENTIRE_independent_CHILD_frame_literal_FLAG_count {U : Type}
    (frame : ElectionOriginalParallelAChildFrame U) :
    (electionOriginalParallelAFlagListing frame).elements.length=
      if ElectionOriginalParallelFrameMultiple frame then 2 else 1 := by
  unfold electionOriginalParallelAFlagListing
  rw [selection_size_listing]
  by_cases multiple : ElectionOriginalParallelFrameMultiple frame <;>
    simp [selectionSize,boolListing,multiple]

noncomputable def electionOriginalParallelATagFixedGraphListing {U : Type} (vertices : FiniteListing U)
    (labels : LabelIso U U) (exchange : Bool) :
    FiniteListing {graph : {factor : ElectionSPTerminalIrreducibleFactor U //
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2} //
      transportedRelation (electionSPPhysicalPoleActionLabels exchange labels) graph.val.val=graph.val.val} :=
  subtypeListing (electionOriginalParallelAGraphListing vertices)
    (fun graph => transportedRelation (electionSPPhysicalPoleActionLabels exchange labels) graph.val.val=graph.val.val)

noncomputable def electionOriginalParallelAOrdinaryFixedFrameListing {U : Type} (vertices : FiniteListing U)
    (labels : LabelIso U U) :
    FiniteListing {frame : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val} :=
  subtypeListing (electionOriginalParallelAChildFrameListing vertices)
    (fun frame => electionSPParallelSeriesProfileAction false labels frame.val=frame.val)

noncomputable def electionOriginalParallelAOrdinaryFixedNoDFrameListing {U : Type} (vertices : FiniteListing U)
    (labels : LabelIso U U) :=
  subtypeListing (electionOriginalParallelAOrdinaryFixedFrameListing vertices labels)
    (fun frame => ¬ElectionOriginalParallelFrameMultiple frame.val)

/-- The unique A cell exhausts the quotient IFF the D remainder is
empty. This identifies the subtraction population independently of flags. -/
theorem election_parallel_flags_ENTIRE_NO_two_CLASSES_IFF_actual_D_REMAINDER_empty {U : Type}
    (frame : ElectionOriginalParallelAChildFrame U) :
    ¬ElectionOriginalParallelFrameMultiple frame ↔
      ∃ C : Quotient frame.val.partition,
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (frame.val.branch C).val))=2 ∧
        ∀ D : Quotient frame.val.partition,D=C := by
  constructor
  · intro absent
    obtain ⟨C,chosen,_⟩ := frame.property.2.2
    exact ⟨C,chosen,fun D => Classical.byContradiction (fun different => absent ⟨D,C,different⟩)⟩
  · rintro ⟨C,_,single⟩ ⟨D,E,different⟩
    exact different ((single D).trans (single E).symm)

/-- ENTIRE original ordinary-fixed primitive P-A graph count, including
all independent label populations and all genuine S branch objects:
graph count + empty-D-frame count = TWO times all independent A/D frames.
This is the literal real-flag factor 2*SET(D)-1 BEFORE cycle-index grouping;
it does not assume a scalar multiset/counting equation. -/
/- Complete listings remain abstract inside the counting proof; no candidate graph enumerator is evaluated. -/
theorem election_parallel_flags_ENTIRE_original_ORDINARY_FIXED_P_A_graph_count_ALL_complete_LISTINGS {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (graphs : FiniteListing {graph : {factor : ElectionSPTerminalIrreducibleFactor U //
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2} //
      transportedRelation (electionSPPhysicalPoleActionLabels false labels) graph.val.val=graph.val.val})
    (frames : FiniteListing {frame : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}) :
    graphs.elements.length+
      (subtypeListing frames (fun frame => ¬ElectionOriginalParallelFrameMultiple frame.val)).elements.length=
      2*frames.elements.length := by
  let flags := fun frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val} =>
    electionOriginalParallelAFlagListing frame.val
  let iso := electionOriginalParallelAOrdinaryFixedGraphFlagLabels vertices labels
  have counted := bijection_listing_length graphs
    (sigmaListing frames flags) iso.forward iso.backward iso.left_inverse iso.right_inverse
  have sigmaSize : (sigmaListing frames flags).elements.length=
      (frames.elements.map (fun frame => (flags frame).elements.length)).sum :=
    listSigma_length frames.elements (fun frame => (flags frame).elements)
  have weights : (frames.elements.map (fun frame => (flags frame).elements.length))=
      frames.elements.map (fun frame => if ElectionOriginalParallelFrameMultiple frame.val then 2 else 1) :=
    List.map_congr_left (fun frame _ => election_parallel_flags_ENTIRE_independent_CHILD_frame_literal_FLAG_count frame.val)
  have graphCount := counted.trans (sigmaSize.trans (congrArg List.sum weights))
  have emptyCount : (subtypeListing frames (fun frame => ¬ElectionOriginalParallelFrameMultiple frame.val)).elements.length=
      selectionSize frames.elements (fun frame => ¬ElectionOriginalParallelFrameMultiple frame.val) :=
    selection_size_listing frames (fun frame => ¬ElectionOriginalParallelFrameMultiple frame.val)
  have algebra (xs : List {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val}) :
      (xs.map (fun frame => if ElectionOriginalParallelFrameMultiple frame.val then 2 else 1)).sum+
        selectionSize xs (fun frame => ¬ElectionOriginalParallelFrameMultiple frame.val)=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons frame xs ih =>
      by_cases multiple : ElectionOriginalParallelFrameMultiple frame.val <;>
        simp [selectionSize,multiple] at ih ⊢ <;> omega
  rw [graphCount,emptyCount]
  exact algebra frames.elements

theorem election_parallel_flags_ENTIRE_original_ORDINARY_FIXED_P_A_graph_count_PLUS_empty_D_EQUALS_TWO_actual_CHILD_frames {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelATagFixedGraphListing vertices labels false).elements.length+
      (electionOriginalParallelAOrdinaryFixedNoDFrameListing vertices labels).elements.length=
      2*(electionOriginalParallelAOrdinaryFixedFrameListing vertices labels).elements.length := by
  exact election_parallel_flags_ENTIRE_original_ORDINARY_FIXED_P_A_graph_count_ALL_complete_LISTINGS vertices labels
    (electionOriginalParallelATagFixedGraphListing vertices labels false) (electionOriginalParallelAOrdinaryFixedFrameListing vertices labels)


/-- Exact integer form of the SAME whole original fixed-graph count.
The subtraction removes only the proved empty D remainder population. -/
theorem election_parallel_flags_ENTIRE_original_ORDINARY_FIXED_P_A_graph_count_IS_TWO_frames_MINUS_actual_empty_D {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    ((electionOriginalParallelATagFixedGraphListing vertices labels false).elements.length : Int)=
      2*((electionOriginalParallelAOrdinaryFixedFrameListing vertices labels).elements.length : Int)-
        ((electionOriginalParallelAOrdinaryFixedNoDFrameListing vertices labels).elements.length : Int) := by
  have counted := election_parallel_flags_ENTIRE_original_ORDINARY_FIXED_P_A_graph_count_PLUS_empty_D_EQUALS_TWO_actual_CHILD_frames vertices labels
  omega

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- NO actual one-way A/B network is fixed by physical pole exchange,
even together with an arbitrary permutation of its private population.
Both original closure directions are transported, not edge-reversed. -/
theorem election_parallel_flags_ENTIRE_original_ONE_WAY_A_B_NETWORKS_HAVE_NO_actual_POLE_EXCHANGING_FIXED_object {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)))∈[2,4]) :
    ¬transportedRelation (electionSPPhysicalPoleActionLabels true labels) network=network := by
  intro fixed
  have code := election_sp_profile_action_ENTIRE_ALL_graph_native_pole_action true labels network
  rw [fixed] at code
  change electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)=
    electionOriginalExecutablePoleSwap (electionOriginalBlockFiniteCode network (Sum.inl 0) (Sum.inl 1)) at code
  rw [election_mso_native_poles_ENTIRE_original_swap_code] at code
  have same := congrArg (fun state => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)) code
  have swap := (election_parallel_oneway_ENTIRE_actual_POLE_SWAP_A_B_AND_C_D_TAGS
    (sumListing (finListing 2) vertices) network (Sum.inl 0) (Sum.inl 1)).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tag
  rcases tag with first | second
  · have other := swap.mp (same.symm.trans first)
    omega
  · have other := same.trans (swap.mpr second)
    omega

/-- The ENTIRE original P-A pole-exchanging fixed graph population
has count ZERO, at every order and every physical permutation. -/
theorem election_parallel_flags_ENTIRE_original_POLE_EXCHANGING_FIXED_P_A_graph_count_ZERO {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelATagFixedGraphListing vertices labels true).elements.length=0 := by
  have empty (xs : List {graph : {factor : ElectionSPTerminalIrreducibleFactor U //
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2} //
      transportedRelation (electionSPPhysicalPoleActionLabels true labels) graph.val.val=graph.val.val}) : xs.length=0 := by
    cases xs with
    | nil => rfl
    | cons graph tail =>
      exact False.elim (election_parallel_flags_ENTIRE_original_ONE_WAY_A_B_NETWORKS_HAVE_NO_actual_POLE_EXCHANGING_FIXED_object
        vertices labels graph.val.val.val (by simp only [List.mem_cons];exact Or.inl graph.val.property) graph.property)
  exact empty _

noncomputable def electionOriginalParallelBTagFixedGraphListing {U : Type} (vertices : FiniteListing U)
    (labels : LabelIso U U) (exchange : Bool) :=
  let whole := sumListing (finListing 2) vertices
  let factors : FiniteListing (ElectionSPTerminalIrreducibleFactor U) :=
    subtypeListing (relationListing whole.elements whole.complete)
      (fun E => ElectionPhysicalTwoTerminalDomain E ∧ Strong (UndirectedSupport E) ∧ ∀ joint,¬ElectionPhysicalTerminalSeparator E joint)
  let graphs := subtypeListing factors (fun factor => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
    (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=4)
  subtypeListing graphs (fun graph => transportedRelation (electionSPPhysicalPoleActionLabels exchange labels) graph.val.val=graph.val.val)

theorem election_parallel_flags_ENTIRE_original_POLE_EXCHANGING_FIXED_P_B_graph_count_ZERO {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelBTagFixedGraphListing vertices labels true).elements.length=0 := by
  have empty (xs : List {graph : {factor : ElectionSPTerminalIrreducibleFactor U //
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=4} //
      transportedRelation (electionSPPhysicalPoleActionLabels true labels) graph.val.val=graph.val.val}) : xs.length=0 := by
    cases xs with
    | nil => rfl
    | cons graph tail =>
      exact False.elim (election_parallel_flags_ENTIRE_original_ONE_WAY_A_B_NETWORKS_HAVE_NO_actual_POLE_EXCHANGING_FIXED_object
        vertices labels graph.val.val.val (by simp only [List.mem_cons,List.not_mem_nil,or_false];exact Or.inr graph.val.property) graph.property)
  exact empty _

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionOriginalParallelASelectedClass {U : Type} (frame : ElectionOriginalParallelAChildFrame U) :
    Quotient frame.val.partition := Classical.choose frame.property.2.2

theorem election_parallel_A_support_ENTIRE_actual_SELECTED_class_native_A_AND_ALL_other_D {U : Type}
    (frame : ElectionOriginalParallelAChildFrame U) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative (frame.val.branch (electionOriginalParallelASelectedClass frame)).val))=2 ∧
    ∀ D : Quotient frame.val.partition,D≠electionOriginalParallelASelectedClass frame→
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (frame.val.branch D).val))=12 :=
  Classical.choose_spec frame.property.2.2

theorem election_parallel_A_support_ENTIRE_actual_A_class_IS_UNIQUE {U : Type}
    (frame : ElectionOriginalParallelAChildFrame U) (C : Quotient frame.val.partition)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (frame.val.branch C).val))=2) :
    C=electionOriginalParallelASelectedClass frame := by
  by_cases same : C=electionOriginalParallelASelectedClass frame
  · exact same
  · have other := (election_parallel_A_support_ENTIRE_actual_SELECTED_class_native_A_AND_ALL_other_D frame).2 C same
    omega

def electionOriginalParallelASelectedSupport {U : Type} (frame : ElectionOriginalParallelAChildFrame U) (v : U) : Prop :=
  Quotient.mk frame.val.partition v=electionOriginalParallelASelectedClass frame

theorem election_parallel_A_support_ENTIRE_actual_SELECTED_physical_SUPPORT_nonempty {U : Type}
    (frame : ElectionOriginalParallelAChildFrame U) : ∃ v : U,electionOriginalParallelASelectedSupport frame v := by
  have represented (C : Quotient frame.val.partition) : ∃ v : U,Quotient.mk frame.val.partition v=C := by
    induction C using Quotient.inductionOn with
    | h v => exact ⟨v,rfl⟩
  exact represented _

def electionOriginalParallelFixedFramePartition {U : Type} (labels : LabelIso U U)
    (frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val}) :
    EquivariantSetPartition labels :=
  (electionSPFixedProfileFrameOfFixed ⟨frame.val.val,frame.property⟩).partition

/-- Actual ordinary-fixed branch objects preserve their ENTIRE native
code along the true physical quotient step. No child-fixedness premise
or selected-class invariance is supplied. -/
theorem election_parallel_A_support_ENTIRE_actual_FIXED_frame_ALL_quotient_steps_preserve_FULL_child_CODE {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val})
    (C : Quotient frame.val.val.partition) :
    electionSPSeriesSpineNative (frame.val.val.branch ((equivariantPartitionBlockPermutation
      (electionOriginalParallelFixedFramePartition labels frame)).forward C)).val=
      electionSPSeriesSpineNative (frame.val.val.branch C).val := by
  let partition := electionOriginalParallelFixedFramePartition labels frame
  have coherent := (election_sp_section_ENTIRE_fixed_frame_IFF_section vertices false partition
    frame.val.val.forward frame.val.val.backward rfl rfl frame.val.val.branch).mp frame.property
  have values := congrArg (fun spine : ElectionSPBranchSpineFiber partition.val ((equivariantPartitionBlockPermutation partition).forward C) =>
    electionSPSeriesSpineNative spine.val) (coherent C)
  change electionSPSeriesSpineNative (electionSPPhysicalSpineAction false (frame.val.val.branch C).val (equivariantPartitionFiberStep partition C))=_ at values
  exact values.symm.trans (election_sp_reverse_ENTIRE_ALL_raw_action_native false (frame.val.val.branch C).val (equivariantPartitionFiberStep partition C))

/-- The unique actual A class has quotient orbit length ONE. This is
derived from whole-object fixedness and full native covariance. -/
theorem election_parallel_A_support_ENTIRE_actual_SELECTED_A_class_IS_fixed_by_original_QUOTIENT_action {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val}) :
    (equivariantPartitionBlockPermutation (electionOriginalParallelFixedFramePartition labels frame)).forward
      (electionOriginalParallelASelectedClass frame.val)=electionOriginalParallelASelectedClass frame.val := by
  apply election_parallel_A_support_ENTIRE_actual_A_class_IS_UNIQUE frame.val
  rw [election_parallel_A_support_ENTIRE_actual_FIXED_frame_ALL_quotient_steps_preserve_FULL_child_CODE vertices labels frame]
  exact (election_parallel_A_support_ENTIRE_actual_SELECTED_class_native_A_AND_ALL_other_D frame.val).1

/-- BOTH directions of actual physical support invariance, retaining
every private label. No invariant-support or fixed-child oracle occurs. -/
theorem election_parallel_A_support_ENTIRE_actual_SELECTED_physical_SUPPORT_IS_INVARIANT {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val})
    (v : U) : electionOriginalParallelASelectedSupport frame.val v ↔
      electionOriginalParallelASelectedSupport frame.val (labels.forward v) := by
  let quotient := equivariantPartitionBlockPermutation (electionOriginalParallelFixedFramePartition labels frame)
  have fixed := election_parallel_A_support_ENTIRE_actual_SELECTED_A_class_IS_fixed_by_original_QUOTIENT_action vertices labels frame
  constructor
  · intro member
    exact (congrArg quotient.forward member).trans fixed
  · intro member
    exact label_iso_injective quotient (member.trans fixed.symm)

noncomputable def electionOriginalParallelASelectedInvariantSupport {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val}) :
    InvariantPredicate labels :=
  ⟨electionOriginalParallelASelectedSupport frame.val,
    election_parallel_A_support_ENTIRE_actual_SELECTED_physical_SUPPORT_IS_INVARIANT vertices labels frame⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionOriginalParallelFixedClassPredicate {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    InvariantPredicate (equivariantPartitionBlockPermutation partition) :=
  ⟨fun C => C=selected.val,fun _C =>
    ⟨fun same => (congrArg (equivariantPartitionBlockPermutation partition).forward same).trans selected.property,
     fun same => label_iso_injective (equivariantPartitionBlockPermutation partition) (same.trans selected.property.symm)⟩⟩

abbrev ElectionOriginalParallelSelectedADSection {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :=
  {payload : ElectionSPBranchSpineSection false partition // ∀ C : Quotient partition.val,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=
      if C=selected.val then 2 else 12}

abbrev ElectionOriginalParallelSelectedASection {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :=
  {payload : EquivariantSection
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition) (electionOriginalParallelFixedClassPredicate partition selected))
      (fun C => ElectionSPBranchSpineFiber partition.val C.val)
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition) (electionOriginalParallelFixedClassPredicate partition selected)
        (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep false partition)) //
    ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=2}

abbrev ElectionOriginalParallelRemainderDSection {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :=
  {payload : EquivariantSection
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) (electionOriginalParallelFixedClassPredicate partition selected)))
      (fun C => ElectionSPBranchSpineFiber partition.val C.val)
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
        (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) (electionOriginalParallelFixedClassPredicate partition selected))
        (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep false partition)) //
    ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=12}

/-- BOTH independent selected-A/remainder-D section maps on the SAME
actual physical partition. The complete remainder quotient action is
retained, so nontrivial cycles of D branches are included. -/
noncomputable def electionOriginalParallelADSectionSplitLabels {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    LabelIso (ElectionOriginalParallelSelectedADSection partition selected)
      (ElectionOriginalParallelSelectedASection partition selected × ElectionOriginalParallelRemainderDSection partition selected) := by
  let quotient := equivariantPartitionBlockPermutation partition
  let pick := electionOriginalParallelFixedClassPredicate partition selected
  let splitLabels := equivariantSectionSplitLabels quotient pick (ElectionSPBranchSpineFiber partition.val)
    (electionSPBranchSpineSectionStep false partition)
  let leftMark := fun (payload : EquivariantSection (invariantSubsetPermutation quotient pick)
    (fun C => ElectionSPBranchSpineFiber partition.val C.val)
    (restrictedSectionStep quotient pick (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep false partition))) =>
    ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=2
  let rightMark := fun (payload : EquivariantSection (invariantSubsetPermutation quotient (complementInvariantPredicate quotient pick))
    (fun C => ElectionSPBranchSpineFiber partition.val C.val)
    (restrictedSectionStep quotient (complementInvariantPredicate quotient pick) (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep false partition))) =>
    ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=12
  let sourceMark := fun (payload : ElectionSPBranchSpineSection false partition) => ∀ C : Quotient partition.val,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=
      if C=selected.val then 2 else 12
  have marks (payload : ElectionSPBranchSpineSection false partition) :
      leftMark (splitLabels.forward payload).fst ∧ rightMark (splitLabels.forward payload).snd ↔sourceMark payload := by
    constructor
    · rintro ⟨left,right⟩ C
      by_cases member : C=selected.val
      · exact (left ⟨C,member⟩).trans (ite_eq_left member).symm
      · exact (right ⟨C,member⟩).trans (ite_eq_right member).symm
    · intro all
      exact ⟨fun C => (all C.val).trans (ite_eq_left C.property),fun C => (all C.val).trans (ite_eq_right C.property)⟩
  let restricted := markedSubtypeLabels splitLabels sourceMark (fun pair => leftMark pair.fst ∧ rightMark pair.snd) marks
  let separate : LabelIso {pair // leftMark (Prod.fst pair) ∧ rightMark (Prod.snd pair)}
      (ElectionOriginalParallelSelectedASection partition selected × ElectionOriginalParallelRemainderDSection partition selected) := {
    forward := fun pair => ⟨⟨pair.val.fst,pair.property.1⟩,⟨pair.val.snd,pair.property.2⟩⟩
    backward := fun pair => ⟨⟨pair.fst.val,pair.snd.val⟩,pair.fst.property,pair.snd.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact restricted.trans separate

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionOriginalParallelFixedADSectionData {U : Type} (labels : LabelIso U U) :=
  Sigma (fun partition : EquivariantSetPartition labels =>
    Sigma (fun selected : {C : Quotient partition.val //
      (equivariantPartitionBlockPermutation partition).forward C=C} =>
      ElectionOriginalParallelSelectedADSection partition selected))

noncomputable def electionOriginalParallelFixedADSectionExtract {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val}) :
    ElectionOriginalParallelFixedADSectionData labels := by
  let partition := electionOriginalParallelFixedFramePartition labels frame
  let selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C} :=
    ⟨electionOriginalParallelASelectedClass frame.val,
      election_parallel_A_support_ENTIRE_actual_SELECTED_A_class_IS_fixed_by_original_QUOTIENT_action vertices labels frame⟩
  let payload : ElectionSPBranchSpineSection false partition :=
    ⟨frame.val.val.branch,(election_sp_section_ENTIRE_fixed_frame_IFF_section vertices false partition
      frame.val.val.forward frame.val.val.backward rfl rfl frame.val.val.branch).mp frame.property⟩
  refine ⟨partition,selected,payload,?_⟩
  intro C
  by_cases same : C=selected.val
  · have values := congrArg (fun D => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative (frame.val.val.branch D).val))) same
    exact (values.trans (election_parallel_A_support_ENTIRE_actual_SELECTED_class_native_A_AND_ALL_other_D frame.val).1).trans
      (ite_eq_left same).symm
  · exact ((election_parallel_A_support_ENTIRE_actual_SELECTED_class_native_A_AND_ALL_other_D frame.val).2 C same).trans
      (ite_eq_right same).symm

noncomputable def electionOriginalParallelFixedADSectionRecover {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (data : ElectionOriginalParallelFixedADSectionData labels) :
    {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val} := by
  let partition := data.fst
  let selected := data.snd.fst
  let payload := data.snd.snd
  let profile := electionSPProfileFromBranchFamily partition.val false false payload.val.val
  have atA : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative (profile.branch selected.val).val))=2 :=
    (payload.property selected.val).trans (ite_eq_left rfl)
  have atD (D : Quotient profile.partition) (different : D≠selected.val) :
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionSPSeriesSpineNative (profile.branch D).val))=12 :=
    (payload.property D).trans (ite_eq_right different)
  exact ⟨⟨profile,rfl,rfl,selected.val,atA,atD⟩,
    (election_sp_section_ENTIRE_fixed_frame_IFF_section vertices false partition false false rfl rfl payload.val.val).mpr payload.val.property⟩

/-- BOTH whole fixed A/D frame and independently chosen invariant
partition/fixed A class/actual branch-section inverses. The independent
stock contains no parent graph or validity oracle. -/
noncomputable def electionOriginalParallelFixedFrameADSectionLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val}
      (ElectionOriginalParallelFixedADSectionData labels) where
  forward := electionOriginalParallelFixedADSectionExtract vertices labels
  backward := electionOriginalParallelFixedADSectionRecover vertices labels
  left_inverse frame := by
    apply Subtype.ext
    apply Subtype.ext
    exact election_sp_profile_ENTIRE_profile_ext rfl frame.val.property.1.symm frame.val.property.2.1.symm HEq.rfl
  right_inverse data := by
    let recovered := electionOriginalParallelFixedADSectionRecover vertices labels data
    have sameClass : electionOriginalParallelASelectedClass recovered.val=data.snd.fst.val := by
      apply Eq.symm
      apply election_parallel_A_support_ENTIRE_actual_A_class_IS_UNIQUE recovered.val data.snd.fst.val
      exact (data.snd.snd.property data.snd.fst.val).trans (ite_eq_left rfl)
    have sameSelected :
        (electionOriginalParallelFixedADSectionExtract vertices labels recovered).snd.fst=data.snd.fst :=
      Subtype.ext sameClass
    have payloadTransport (partition : EquivariantSetPartition labels)
        (a b : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
        (same : a=b) (x : ElectionOriginalParallelSelectedADSection partition a)
        (y : ElectionOriginalParallelSelectedADSection partition b) (values : x.val=y.val) : HEq x y := by
      cases same
      exact heq_of_eq (Subtype.ext values)
    refine Sigma.ext (show (electionOriginalParallelFixedADSectionExtract vertices labels recovered).fst=data.fst from rfl) ?_
    apply heq_of_eq
    apply Sigma.ext sameSelected
    apply payloadTransport _ _ _ sameSelected
    rfl

abbrev ElectionOriginalParallelFixedAProductDSectionData {U : Type} (labels : LabelIso U U) :=
  Sigma (fun partition : EquivariantSetPartition labels =>
    Sigma (fun selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C} =>
      ElectionOriginalParallelSelectedASection partition selected × ElectionOriginalParallelRemainderDSection partition selected))

noncomputable def electionOriginalParallelFixedADProductSectionLabels {U : Type} (labels : LabelIso U U) :
    LabelIso (ElectionOriginalParallelFixedADSectionData labels) (ElectionOriginalParallelFixedAProductDSectionData labels) where
  forward data := ⟨data.fst,data.snd.fst,(electionOriginalParallelADSectionSplitLabels data.fst data.snd.fst).forward data.snd.snd⟩
  backward data := ⟨data.fst,data.snd.fst,(electionOriginalParallelADSectionSplitLabels data.fst data.snd.fst).backward data.snd.snd⟩
  left_inverse data := congrArg (fun payload => (Sigma.mk data.fst (Sigma.mk data.snd.fst payload) : ElectionOriginalParallelFixedADSectionData labels))
    ((electionOriginalParallelADSectionSplitLabels data.fst data.snd.fst).left_inverse data.snd.snd)
  right_inverse data := congrArg (fun payload => (Sigma.mk data.fst (Sigma.mk data.snd.fst payload) : ElectionOriginalParallelFixedAProductDSectionData labels))
    ((electionOriginalParallelADSectionSplitLabels data.fst data.snd.fst).right_inverse data.snd.snd)

/-- BOTH original fixed frame and selected-A times FULL unordered-D
section maps. The genuine D quotient action, including nontrivial
branch cycles, survives the complete forward/backward allocation. -/
noncomputable def electionOriginalParallelFixedFrameAProductDSectionLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val}
      (ElectionOriginalParallelFixedAProductDSectionData labels) :=
  (electionOriginalParallelFixedFrameADSectionLabels vertices labels).trans
    (electionOriginalParallelFixedADProductSectionLabels labels)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionOriginalParallelFixedClassListing {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels) :
    FiniteListing {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C} :=
  subtypeListing (quotientListing vertices partition.val) _

noncomputable def electionOriginalParallelSelectedASectionListing {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    FiniteListing (ElectionOriginalParallelSelectedASection partition selected) :=
  let quotient := equivariantPartitionBlockPermutation partition
  let pick := electionOriginalParallelFixedClassPredicate partition selected
  let indices := subtypeListing (quotientListing vertices partition.val) pick.val
  let fibers := fun C : {C : Quotient partition.val // pick.val C} => electionSPBranchSpineFiberListing vertices partition.val C.val
  subtypeListing (equivariantSectionListing indices (invariantSubsetPermutation quotient pick)
    (fun C => ElectionSPBranchSpineFiber partition.val C.val) fibers
    (restrictedSectionStep quotient pick (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep false partition))) _

noncomputable def electionOriginalParallelRemainderDSectionListing {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    FiniteListing (ElectionOriginalParallelRemainderDSection partition selected) :=
  let quotient := equivariantPartitionBlockPermutation partition
  let rest := complementInvariantPredicate quotient (electionOriginalParallelFixedClassPredicate partition selected)
  let indices := subtypeListing (quotientListing vertices partition.val) rest.val
  let fibers := fun C : {C : Quotient partition.val // rest.val C} => electionSPBranchSpineFiberListing vertices partition.val C.val
  subtypeListing (equivariantSectionListing indices (invariantSubsetPermutation quotient rest)
    (fun C => ElectionSPBranchSpineFiber partition.val C.val) fibers
    (restrictedSectionStep quotient rest (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep false partition))) _

/-- The whole actual independent fixed-frame census is the sum of
products of selected-A sections and FULL unordered-D sections, over
EVERY physical invariant partition and its fixed A class. Listings
are complete finite proof witnesses, kept abstract in the proof. -/
theorem election_parallel_A_support_ENTIRE_original_FIXED_frame_count_ALL_PARTITIONS_SELECTED_A_times_WHOLE_D_ALL_LISTINGS {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (frames : FiniteListing {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val})
    (partitions : FiniteListing (EquivariantSetPartition labels))
    (selectedClasses : ∀ partition : EquivariantSetPartition labels,
      FiniteListing {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (aSections : ∀ partition selected,FiniteListing (ElectionOriginalParallelSelectedASection partition selected))
    (dSections : ∀ partition selected,FiniteListing (ElectionOriginalParallelRemainderDSection partition selected)) :
    frames.elements.length=(partitions.elements.map (fun partition =>
      ((selectedClasses partition).elements.map (fun selected =>
        (aSections partition selected).elements.length*(dSections partition selected).elements.length)).sum)).sum := by
  let rows := fun partition : EquivariantSetPartition labels => sigmaListing (selectedClasses partition)
    (fun selected => productListing (aSections partition selected) (dSections partition selected))
  let independent := sigmaListing partitions rows
  let iso := electionOriginalParallelFixedFrameAProductDSectionLabels vertices labels
  have counted := bijection_listing_length frames independent iso.forward iso.backward iso.left_inverse iso.right_inverse
  have rowCount (partition : EquivariantSetPartition labels) :
      (rows partition).elements.length=((selectedClasses partition).elements.map (fun selected =>
        (aSections partition selected).elements.length*(dSections partition selected).elements.length)).sum := by
    have sigmaSize := listSigma_length (selectedClasses partition).elements
      (fun selected => (productListing (aSections partition selected) (dSections partition selected)).elements)
    exact sigmaSize.trans (congrArg List.sum (List.map_congr_left (fun selected _ =>
      listProduct_length (aSections partition selected).elements (dSections partition selected).elements)))
  exact counted.trans ((listSigma_length partitions.elements (fun partition => (rows partition).elements)).trans
    (congrArg List.sum (List.map_congr_left (fun partition _ => rowCount partition))))

/-- Exact independent physical-partition census, not a production
scalar evaluator or a cycle-profile/Adams formula. -/
noncomputable def electionOriginalParallelAIndependentADSectionCensus {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  ((equivariantSetPartitionListing vertices labels).elements.map (fun partition =>
    ((electionOriginalParallelFixedClassListing vertices partition).elements.map (fun selected =>
      (electionOriginalParallelSelectedASectionListing vertices partition selected).elements.length*
        (electionOriginalParallelRemainderDSectionListing vertices partition selected).elements.length)).sum)).sum

theorem election_parallel_A_support_ENTIRE_original_FIXED_frame_count_EQUALS_independent_SELECTED_A_WHOLE_D_CENSUS {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelAOrdinaryFixedFrameListing vertices labels).elements.length=
      electionOriginalParallelAIndependentADSectionCensus vertices labels :=
  election_parallel_A_support_ENTIRE_original_FIXED_frame_count_ALL_PARTITIONS_SELECTED_A_times_WHOLE_D_ALL_LISTINGS vertices labels
    (electionOriginalParallelAOrdinaryFixedFrameListing vertices labels) (equivariantSetPartitionListing vertices labels)
    (electionOriginalParallelFixedClassListing vertices) (electionOriginalParallelSelectedASectionListing vertices)
    (electionOriginalParallelRemainderDSectionListing vertices)

/-- Whole original P-A GRAPH count joined to BOTH genuine frame/
independent A-times-D section maps, for EVERY private population and
permutation. No branchwise fixedness or assumed count grammar occurs. -/
theorem election_parallel_A_support_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPHS_PLUS_empty_D_EQUALS_TWO_independent_A_times_WHOLE_D {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelATagFixedGraphListing vertices labels false).elements.length+
      (electionOriginalParallelAOrdinaryFixedNoDFrameListing vertices labels).elements.length=
      2*electionOriginalParallelAIndependentADSectionCensus vertices labels := by
  exact (election_parallel_flags_ENTIRE_original_ORDINARY_FIXED_P_A_graph_count_PLUS_empty_D_EQUALS_TWO_actual_CHILD_frames vertices labels).trans
    (congrArg (fun n => 2*n)
      (election_parallel_A_support_ENTIRE_original_FIXED_frame_count_EQUALS_independent_SELECTED_A_WHOLE_D_CENSUS vertices labels))

theorem election_parallel_A_support_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPHS_IS_TWO_independent_A_times_WHOLE_D_MINUS_empty_D {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    ((electionOriginalParallelATagFixedGraphListing vertices labels false).elements.length : Int)=
      2*(electionOriginalParallelAIndependentADSectionCensus vertices labels : Int)-
        ((electionOriginalParallelAOrdinaryFixedNoDFrameListing vertices labels).elements.length : Int) := by
  have counted := election_parallel_A_support_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPHS_PLUS_empty_D_EQUALS_TWO_independent_A_times_WHOLE_D vertices labels
  omega

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionOriginalParallelFixedClassSupport {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    InvariantPredicate labels :=
  ⟨fun v => Quotient.mk partition.val v=selected.val,fun _v =>
    ⟨fun same => (congrArg (equivariantPartitionBlockPermutation partition).forward same).trans selected.property,
      fun same => label_iso_injective (equivariantPartitionBlockPermutation partition) (same.trans selected.property.symm)⟩⟩

theorem election_parallel_A_physical_ENTIRE_actual_FIXED_class_SUPPORT_nonempty {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    ∃ v : U,(electionOriginalParallelFixedClassSupport partition selected).val v := by
  have represented (C : Quotient partition.val) : ∃ v : U,Quotient.mk partition.val v=C := by
    induction C using Quotient.inductionOn with
    | h v => exact ⟨v,rfl⟩
  exact represented selected.val

abbrev ElectionOriginalFixedSeriesASpine {U : Type} (labels : LabelIso U U) :=
  {spine : {s : ElectionSPPhysicalSeriesSpine U // 2≤(electionSPSeriesSpineFactorWord s).length} //
    electionSPPhysicalSpineAction false spine.val labels=spine.val ∧
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative spine.val))=2}

/-- Equality transport between quotient classes retains the actual
physical labels of a whole spine; no native-code equality substitutes
for object fixedness. -/
theorem election_parallel_A_physical_ENTIRE_same_CLASS_step_HEQ_IFF_actual_SUPPORT_ACTION_FIXED {U : Type}
    (partition : Setoid U) (C D : Quotient partition) (same : D=C)
    (move : LabelIso (PartitionBlock partition C) (PartitionBlock partition D))
    (remain : LabelIso (PartitionBlock partition C) (PartitionBlock partition C))
    (coordinates : ∀ v,(move.forward v).val=(remain.forward v).val)
    (spine : ElectionSPBranchSpineFiber partition C) (moved : ElectionSPBranchSpineFiber partition D)
    (value : moved.val=electionSPPhysicalSpineAction false spine.val move) :
    HEq moved spine ↔ electionSPPhysicalSpineAction false spine.val remain=spine.val := by
  cases same
  have maps : move=remain := label_iso_ext (fun v => Subtype.ext (coordinates v))
  rw [maps] at value
  constructor
  · intro eqv
    exact value.symm.trans (congrArg Subtype.val (eq_of_heq eqv))
  · intro fixed
    exact heq_of_eq (Subtype.ext (value.trans fixed))

theorem election_parallel_A_physical_ENTIRE_class_EQUALITY_transport_preserves_FULL_native_CODE {U : Type}
    (partition : Setoid U) (C D : Quotient partition) (same : C=D)
    (spine : ElectionSPBranchSpineFiber partition D) :
    electionSPSeriesSpineNative ((same.symm ▸ spine : ElectionSPBranchSpineFiber partition C)).val=
      electionSPSeriesSpineNative spine.val := by
  cases same
  rfl

noncomputable def electionOriginalParallelSelectedAFixedSpineExtract {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (payload : ElectionOriginalParallelSelectedASection partition selected) :
    ElectionOriginalFixedSeriesASpine (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected)) := by
  let quotient := equivariantPartitionBlockPermutation partition
  let pick := electionOriginalParallelFixedClassPredicate partition selected
  let base : {C : Quotient partition.val // pick.val C} := ⟨selected.val,rfl⟩
  have same : (invariantSubsetPermutation quotient pick).forward base=base := Subtype.ext selected.property
  have coherent : HEq (electionSPBranchSpineSectionStep false partition selected.val (payload.val.val base)) (payload.val.val base) :=
    (heq_of_eq (payload.val.property base)).trans (dependent_values_heq payload.val.val same)
  have fixed := (election_parallel_A_physical_ENTIRE_same_CLASS_step_HEQ_IFF_actual_SUPPORT_ACTION_FIXED partition.val
    selected.val (quotient.forward selected.val) selected.property (equivariantPartitionFiberStep partition selected.val)
    (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))
    (fun _ => rfl) (payload.val.val base) (electionSPBranchSpineSectionStep false partition selected.val (payload.val.val base)) rfl).mp coherent
  exact ⟨payload.val.val base,fixed,payload.property base⟩

noncomputable def electionOriginalParallelSelectedAFixedSpineRecover {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (spine : ElectionOriginalFixedSeriesASpine
      (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))) :
    ElectionOriginalParallelSelectedASection partition selected := by
  let quotient := equivariantPartitionBlockPermutation partition
  let pick := electionOriginalParallelFixedClassPredicate partition selected
  let base : {C : Quotient partition.val // pick.val C} := ⟨selected.val,rfl⟩
  let family := fun C : {C : Quotient partition.val // pick.val C} =>
    (C.property.symm ▸ spine.val : ElectionSPBranchSpineFiber partition.val C.val)
  have familyHEq (C : {C : Quotient partition.val // pick.val C}) : HEq (family C) spine.val :=
    eqRec_heq (φ := ElectionSPBranchSpineFiber partition.val) C.property.symm spine.val
  have baseStep : HEq (electionSPBranchSpineSectionStep false partition selected.val spine.val) spine.val :=
    (election_parallel_A_physical_ENTIRE_same_CLASS_step_HEQ_IFF_actual_SUPPORT_ACTION_FIXED partition.val
      selected.val (quotient.forward selected.val) selected.property (equivariantPartitionFiberStep partition selected.val)
      (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))
      (fun _ => rfl) spine.val (electionSPBranchSpineSectionStep false partition selected.val spine.val) rfl).mpr spine.property.1
  have coherent (C : {C : Quotient partition.val // pick.val C}) :
      electionSPBranchSpineSectionStep false partition C.val (family C)=family ((invariantSubsetPermutation quotient pick).forward C) := by
    have atBase : HEq (electionSPBranchSpineSectionStep false partition C.val (family C))
        (electionSPBranchSpineSectionStep false partition base.val (family base)) :=
      dependent_values_heq (fun D : {C : Quotient partition.val // pick.val C} =>
        electionSPBranchSpineSectionStep false partition D.val (family D)) (Subtype.ext C.property)
    exact eq_of_heq (atBase.trans (baseStep.trans (familyHEq ((invariantSubsetPermutation quotient pick).forward C)).symm))
  refine ⟨⟨family,coherent⟩,?_⟩
  intro C
  exact (congrArg (fun state => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state))
    (election_parallel_A_physical_ENTIRE_class_EQUALITY_transport_preserves_FULL_native_CODE partition.val C.val selected.val C.property spine.val)).trans spine.property.2

/-- BOTH selected-A section/actual fixed S-A spine inverses on the
exact invariant physical support of the selected quotient class. -/
noncomputable def electionOriginalParallelSelectedAFixedSpineLabels {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    LabelIso (ElectionOriginalParallelSelectedASection partition selected)
      (ElectionOriginalFixedSeriesASpine
        (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))) where
  forward := electionOriginalParallelSelectedAFixedSpineExtract partition selected
  backward := electionOriginalParallelSelectedAFixedSpineRecover partition selected
  left_inverse payload := by
    apply Subtype.ext
    apply Subtype.ext
    funext C
    exact eq_of_heq ((eqRec_heq (φ := ElectionSPBranchSpineFiber partition.val) C.property.symm (payload.val.val ⟨selected.val,rfl⟩)).trans
      (dependent_values_heq payload.val.val (show C=⟨selected.val,rfl⟩ from Subtype.ext C.property)).symm)
  right_inverse spine := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionOriginalFixedSeriesAGraph {U : Type} (labels : LabelIso U U) :=
  {graph : {g : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch G} //
    transportedRelation (electionSPPhysicalPoleActionLabels false labels) g.val=g.val} //
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=2}

/-- The original fixed S-branch SOURCE has its SAME full physical
graph code. Tag selection does not replace any original graph clause. -/
theorem election_parallel_A_physical_ENTIRE_actual_FIXED_S_SOURCE_full_NATIVE_CODE {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (graph : {g : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch G} //
      transportedRelation (electionSPPhysicalPoleActionLabels false labels) g.val=g.val}) :
    electionSPSeriesSpineNative ((electionSPActualFixedBranchSeriesLabels vertices labels false).forward graph).val.val=
      electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1) := by
  have evaluated := congrArg Subtype.val ((electionSPActualParallelBranchSeriesLabels vertices).left_inverse graph.val)
  exact (election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph
    ((electionSPActualFixedBranchSeriesLabels vertices labels false).forward graph).val.val).trans
      (congrArg (fun G => electionOriginalBlockFiniteCode G (Sum.inl 0) (Sum.inl 1)) evaluated)

noncomputable def electionOriginalFixedSeriesAGraphSpineLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionOriginalFixedSeriesAGraph labels) (ElectionOriginalFixedSeriesASpine labels) := by
  let iso := electionSPActualFixedBranchSeriesLabels vertices labels false
  let graphMark := fun graph : {g : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch G} //
    transportedRelation (electionSPPhysicalPoleActionLabels false labels) g.val=g.val} =>
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=2
  let spineMark := fun spine : {s : {spine : ElectionSPPhysicalSeriesSpine U // 2≤(electionSPSeriesSpineFactorWord spine).length} //
    electionSPPhysicalSpineAction false s.val labels=s.val} =>
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative spine.val.val))=2
  have marks graph : spineMark (iso.forward graph) ↔ graphMark graph := by
    change electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative (iso.forward graph).val.val))=2 ↔ _
    rw [election_parallel_A_physical_ENTIRE_actual_FIXED_S_SOURCE_full_NATIVE_CODE vertices labels graph]
  let restricted := markedSubtypeLabels iso graphMark spineMark marks
  let flatten : LabelIso {spine // spineMark spine} (ElectionOriginalFixedSeriesASpine labels) := {
    forward := fun spine => ⟨spine.val.val,spine.val.property,spine.property⟩
    backward := fun spine => ⟨⟨spine.val,spine.property.1⟩,spine.property.2⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact restricted.trans flatten

/-- BOTH selected-A section and genuine original fixed S-A GRAPH
maps on its actual physical support, with both object inverse laws. -/
noncomputable def electionOriginalParallelSelectedAFixedGraphLabels {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    LabelIso (ElectionOriginalParallelSelectedASection partition selected)
      (ElectionOriginalFixedSeriesAGraph
        (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))) :=
  (electionOriginalParallelSelectedAFixedSpineLabels partition selected).trans
    (electionOriginalFixedSeriesAGraphSpineLabels (partitionBlockListing vertices partition.val selected.val)
      (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))).symm

theorem election_parallel_A_physical_ENTIRE_selected_S_A_GRAPH_map_preserves_FULL_NATIVE_SOURCE {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (payload : ElectionOriginalParallelSelectedASection partition selected) :
    electionSPSeriesSpineNative (payload.val.val ⟨selected.val,rfl⟩).val=
      electionOriginalBlockFiniteCode ((electionOriginalParallelSelectedAFixedGraphLabels vertices partition selected).forward payload).val.val.val
        (Sum.inl 0) (Sum.inl 1) :=
  election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph (payload.val.val ⟨selected.val,rfl⟩).val

noncomputable def electionOriginalFixedSeriesAGraphListing {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : FiniteListing (ElectionOriginalFixedSeriesAGraph labels) :=
  let graphs := subtypeListing (relationListing (sumListing (finListing 2) vertices).elements (sumListing (finListing 2) vertices).complete)
    ElectionSPActualNonemptyParallelBranch
  let fixed := subtypeListing graphs (fun graph => transportedRelation (electionSPPhysicalPoleActionLabels false labels) graph.val=graph.val)
  subtypeListing fixed _

noncomputable def electionOriginalParallelSelectedAFixedGraphListing {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    FiniteListing (ElectionOriginalFixedSeriesAGraph
      (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))) :=
  electionOriginalFixedSeriesAGraphListing (partitionBlockListing vertices partition.val selected.val)
    (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))

theorem election_parallel_A_physical_ENTIRE_selected_S_A_section_count_EQUALS_actual_FIXED_S_A_GRAPH_count_ALL_LISTINGS {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (sections : FiniteListing (ElectionOriginalParallelSelectedASection partition selected))
    (graphs : FiniteListing (ElectionOriginalFixedSeriesAGraph
      (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected)))) :
    sections.elements.length=graphs.elements.length := by
  let iso := electionOriginalParallelSelectedAFixedGraphLabels vertices partition selected
  exact bijection_listing_length sections graphs iso.forward iso.backward iso.left_inverse iso.right_inverse

/-- The ENTIRE independent A/D frame census with its selected factor
now counted as the genuine original fixed S-A GRAPH population on the
exact nonempty invariant physical support. The full D action remains. -/
theorem election_parallel_A_physical_ENTIRE_original_FIXED_frame_count_ALL_PARTITIONS_actual_S_A_GRAPHS_times_WHOLE_D_ALL_LISTINGS {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (frames : FiniteListing {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val})
    (partitions : FiniteListing (EquivariantSetPartition labels))
    (selectedClasses : ∀ partition : EquivariantSetPartition labels,
      FiniteListing {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (aSections : ∀ (partition : EquivariantSetPartition labels) selected,FiniteListing (ElectionOriginalParallelSelectedASection partition selected))
    (aGraphs : ∀ (partition : EquivariantSetPartition labels) selected,FiniteListing (ElectionOriginalFixedSeriesAGraph
      (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))))
    (dSections : ∀ (partition : EquivariantSetPartition labels) selected,FiniteListing (ElectionOriginalParallelRemainderDSection partition selected)) :
    frames.elements.length=(partitions.elements.map (fun partition =>
      ((selectedClasses partition).elements.map (fun selected =>
        (aGraphs partition selected).elements.length*(dSections partition selected).elements.length)).sum)).sum := by
  have counted := election_parallel_A_support_ENTIRE_original_FIXED_frame_count_ALL_PARTITIONS_SELECTED_A_times_WHOLE_D_ALL_LISTINGS
    vertices labels frames partitions selectedClasses aSections dSections
  have row (partition : EquivariantSetPartition labels) :
      ((selectedClasses partition).elements.map (fun selected => (aSections partition selected).elements.length*(dSections partition selected).elements.length)).sum=
        ((selectedClasses partition).elements.map (fun selected => (aGraphs partition selected).elements.length*(dSections partition selected).elements.length)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    exact congrArg (fun n => n*(dSections partition selected).elements.length)
      (election_parallel_A_physical_ENTIRE_selected_S_A_section_count_EQUALS_actual_FIXED_S_A_GRAPH_count_ALL_LISTINGS
        vertices partition selected (aSections partition selected) (aGraphs partition selected))
  exact counted.trans (congrArg List.sum (List.map_congr_left (fun partition _ => row partition)))

noncomputable def electionOriginalParallelAPhysicalSAGraphFullDCensus {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  ((equivariantSetPartitionListing vertices labels).elements.map (fun partition =>
    ((electionOriginalParallelFixedClassListing vertices partition).elements.map (fun selected =>
      (electionOriginalParallelSelectedAFixedGraphListing vertices partition selected).elements.length*
          (electionOriginalParallelRemainderDSectionListing vertices partition selected).elements.length)).sum)).sum

theorem election_parallel_A_physical_ENTIRE_original_FIXED_frame_count_EQUALS_actual_PHYSICAL_S_A_GRAPH_WHOLE_D_CENSUS {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelAOrdinaryFixedFrameListing vertices labels).elements.length=
      electionOriginalParallelAPhysicalSAGraphFullDCensus vertices labels :=
  election_parallel_A_physical_ENTIRE_original_FIXED_frame_count_ALL_PARTITIONS_actual_S_A_GRAPHS_times_WHOLE_D_ALL_LISTINGS vertices labels
    (electionOriginalParallelAOrdinaryFixedFrameListing vertices labels) (equivariantSetPartitionListing vertices labels)
    (electionOriginalParallelFixedClassListing vertices) (electionOriginalParallelSelectedASectionListing vertices)
    (electionOriginalParallelSelectedAFixedGraphListing vertices)
    (electionOriginalParallelRemainderDSectionListing vertices)

/-- ALL original P-A graphs and real-flag/empty-D correction joined
to the actual S-A GRAPH census on invariant physical A supports. -/
theorem election_parallel_A_physical_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPHS_PLUS_empty_D_EQUALS_TWO_actual_S_A_GRAPH_times_WHOLE_D {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelATagFixedGraphListing vertices labels false).elements.length+
      (electionOriginalParallelAOrdinaryFixedNoDFrameListing vertices labels).elements.length=
        2*electionOriginalParallelAPhysicalSAGraphFullDCensus vertices labels :=
  (election_parallel_flags_ENTIRE_original_ORDINARY_FIXED_P_A_graph_count_PLUS_empty_D_EQUALS_TWO_actual_CHILD_frames vertices labels).trans
    (congrArg (fun n => 2*n) (election_parallel_A_physical_ENTIRE_original_FIXED_frame_count_EQUALS_actual_PHYSICAL_S_A_GRAPH_WHOLE_D_CENSUS vertices labels))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionOriginalParallelPhysicalSAGraphDSectionData {U : Type} (labels : LabelIso U U) :=
  Sigma (fun partition : EquivariantSetPartition labels =>
    Sigma (fun selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C} =>
      ElectionOriginalFixedSeriesAGraph
        (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected)) ×
          ElectionOriginalParallelRemainderDSection partition selected))

noncomputable def electionOriginalParallelFixedASectionPhysicalGraphDLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionOriginalParallelFixedAProductDSectionData labels)
      (ElectionOriginalParallelPhysicalSAGraphDSectionData labels) where
  forward data := ⟨data.fst,data.snd.fst,
    (electionOriginalParallelSelectedAFixedGraphLabels vertices data.fst data.snd.fst).forward data.snd.snd.fst,data.snd.snd.snd⟩
  backward data := ⟨data.fst,data.snd.fst,
    (electionOriginalParallelSelectedAFixedGraphLabels vertices data.fst data.snd.fst).backward data.snd.snd.fst,data.snd.snd.snd⟩
  left_inverse data := congrArg (fun a => (Sigma.mk data.fst (Sigma.mk data.snd.fst (a,data.snd.snd.snd)) :
    ElectionOriginalParallelFixedAProductDSectionData labels))
      ((electionOriginalParallelSelectedAFixedGraphLabels vertices data.fst data.snd.fst).left_inverse data.snd.snd.fst)
  right_inverse data := congrArg (fun a => (Sigma.mk data.fst (Sigma.mk data.snd.fst (a,data.snd.snd.snd)) :
    ElectionOriginalParallelPhysicalSAGraphDSectionData labels))
      ((electionOriginalParallelSelectedAFixedGraphLabels vertices data.fst data.snd.fst).right_inverse data.snd.snd.fst)

/-- BOTH complete original fixed A/D-frame and independently chosen
actual physical S-A GRAPH/full covariant-D section inverses. The
remainder section is preserved object for object in both directions. -/
noncomputable def electionOriginalParallelFixedFramePhysicalSAGraphDLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val}
      (ElectionOriginalParallelPhysicalSAGraphDSectionData labels) :=
  (electionOriginalParallelFixedFrameAProductDSectionLabels vertices labels).trans
    (electionOriginalParallelFixedASectionPhysicalGraphDLabels vertices labels)

def ElectionOriginalParallelPhysicalSAFlagPredicate {U : Type} {labels : LabelIso U U}
    (data : ElectionOriginalParallelPhysicalSAGraphDSectionData labels) (flag : Bool) : Prop :=
  flag=true ∨ ∃ C D : Quotient data.fst.val,C≠D

noncomputable def electionOriginalParallelFixedFramePhysicalSAFlagLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso
      (Sigma (fun frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val} =>
        ElectionOriginalParallelAFlagChoices frame.val))
      (Sigma (fun data : ElectionOriginalParallelPhysicalSAGraphDSectionData labels =>
        {flag : Bool // ElectionOriginalParallelPhysicalSAFlagPredicate data flag})) where
  forward data := ⟨(electionOriginalParallelFixedFramePhysicalSAGraphDLabels vertices labels).forward data.fst,⟨data.snd.val,data.snd.property⟩⟩
  backward data := ⟨(electionOriginalParallelFixedFramePhysicalSAGraphDLabels vertices labels).backward data.fst,⟨data.snd.val,data.snd.property⟩⟩
  left_inverse data := by
    apply sigma_subtype_components_ext (fun (frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val}) (flag : Bool) => flag=true ∨ ElectionOriginalParallelFrameMultiple frame.val)
    · exact (electionOriginalParallelFixedFramePhysicalSAGraphDLabels vertices labels).left_inverse data.fst
    · rfl
  right_inverse data := by
    apply sigma_subtype_components_ext ElectionOriginalParallelPhysicalSAFlagPredicate
    · exact (electionOriginalParallelFixedFramePhysicalSAGraphDLabels vertices labels).right_inverse data.fst
    · rfl

/-- BOTH whole original ordinary-fixed primitive P-A GRAPH and
independent physical S-A graph/full D section/literal pole-flag maps.
The nonempty invariant A support is derived, every physical label and
actual D quotient cycle survives, and both whole graph inverses hold. -/
noncomputable def electionOriginalParallelAOrdinaryFixedGraphPhysicalSAFlagLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso
      {graph : {factor : ElectionSPTerminalIrreducibleFactor U //
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2} //
        transportedRelation (electionSPPhysicalPoleActionLabels false labels) graph.val.val=graph.val.val}
      (Sigma (fun data : ElectionOriginalParallelPhysicalSAGraphDSectionData labels =>
        {flag : Bool // ElectionOriginalParallelPhysicalSAFlagPredicate data flag})) :=
  (electionOriginalParallelAOrdinaryFixedGraphFlagLabels vertices labels).trans
    (electionOriginalParallelFixedFramePhysicalSAFlagLabels vertices labels)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionOriginalParallelSelectedBranchSection {U : Type} {labels : LabelIso U U}
    (exchange : Bool) (partition : EquivariantSetPartition labels) (support : InvariantPredicate labels)
    (saturated : PartitionSaturated partition.val support.val) :=
  EquivariantSection
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition support saturated))
    (fun C => ElectionSPBranchSpineFiber partition.val C.val)
    (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition support saturated)
      (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep exchange partition))

noncomputable def electionOriginalParallelRestrictedBranchFiberLabels {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (support : InvariantPredicate labels) (saturated : PartitionSaturated partition.val support.val)
    (C : Quotient (restrictSetPartition partition.val support.val)) :
    LabelIso (ElectionSPBranchSpineFiber (restrictSetPartition partition.val support.val) C)
      (ElectionSPBranchSpineFiber partition.val (restrictedPartitionBlockEmbedding partition.val support.val C)) :=
  electionSPActualBranchSeriesActionLabels
    (partitionBlockListing (subtypeListing vertices support.val) (restrictSetPartition partition.val support.val) C)
    (partitionBlockListing vertices partition.val (restrictedPartitionBlockEmbedding partition.val support.val C))
    false (restrictedPartitionFiberLabels partition support saturated C)

/-- Actual whole branch covariance commutes with BOTH the physical
fibre transport and the complete quotient action. Every branch cycle
is retained; no separately fixed branch premise occurs. -/
theorem election_parallel_D_complement_ENTIRE_actual_RESTRICTED_branch_STEPS_COMMUTE {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (support : InvariantPredicate labels) (saturated : PartitionSaturated partition.val support.val) (exchange : Bool)
    (C : Quotient (restrictSetPartition partition.val support.val))
    (branch : ElectionSPBranchSpineFiber (restrictSetPartition partition.val support.val) C) :
    reindexedSectionStep (restrictedPartitionBlockLabels partition support saturated)
      (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition support))
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition support saturated))
      (restricted_partition_block_labels_commutes partition support saturated)
      (fun C => ElectionSPBranchSpineFiber partition.val C.val)
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition support saturated)
        (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep exchange partition)) C
      ((electionOriginalParallelRestrictedBranchFiberLabels vertices partition support saturated C).forward branch)=
    (electionOriginalParallelRestrictedBranchFiberLabels vertices partition support saturated
      ((equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition support)).forward C)).forward
      (electionSPBranchSpineSectionStep exchange (equivariantPartitionRestriction partition support) C branch) := by
  revert branch
  induction C using Quotient.inductionOn with
  | h v =>
    intro branch
    change electionSPBranchTransport exchange (equivariantPartitionFiberStep partition (Quotient.mk partition.val v.val))
      (electionSPBranchTransport false (restrictedPartitionFiberLabels partition support saturated (Quotient.mk _ v)) branch)=
        electionSPBranchTransport false (restrictedPartitionFiberLabels partition support saturated
          (Quotient.mk _ ((invariantSubsetPermutation labels support).forward v)))
          (electionSPBranchTransport exchange (equivariantPartitionFiberStep (equivariantPartitionRestriction partition support)
            (Quotient.mk _ v)) branch)
    apply election_sp_phase_ENTIRE_branch_square
      (partitionBlockListing vertices partition.val (Quotient.mk partition.val (labels.forward v.val)))
    apply label_iso_ext
    intro point
    exact Subtype.ext rfl

/-- BOTH whole equivariant branch-section/restricted physical
population maps, with the entire original quotient action. -/
noncomputable def electionOriginalParallelRestrictedBranchSectionLabels {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (support : InvariantPredicate labels) (saturated : PartitionSaturated partition.val support.val) (exchange : Bool) :
    LabelIso (ElectionSPBranchSpineSection exchange (equivariantPartitionRestriction partition support))
      (ElectionOriginalParallelSelectedBranchSection exchange partition support saturated) :=
  (equivariantSectionFiberLabels
    (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition support))
    (ElectionSPBranchSpineFiber (restrictSetPartition partition.val support.val))
    (fun C => ElectionSPBranchSpineFiber partition.val (restrictedPartitionBlockEmbedding partition.val support.val C))
    (electionSPBranchSpineSectionStep exchange (equivariantPartitionRestriction partition support))
    (reindexedSectionStep (restrictedPartitionBlockLabels partition support saturated) _ _
      (restricted_partition_block_labels_commutes partition support saturated)
      (fun C => ElectionSPBranchSpineFiber partition.val C.val)
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition support saturated)
        (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep exchange partition)))
    (electionOriginalParallelRestrictedBranchFiberLabels vertices partition support saturated)
    (election_parallel_D_complement_ENTIRE_actual_RESTRICTED_branch_STEPS_COMMUTE vertices partition support saturated exchange)).trans
      (equivariantSectionReindexLabels (restrictedPartitionBlockLabels partition support saturated) _ _
        (restricted_partition_block_labels_commutes partition support saturated)
        (fun C => ElectionSPBranchSpineFiber partition.val C.val)
        (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
          (equivariantPartitionBlockSelection partition support saturated)
          (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep exchange partition))).symm

theorem election_parallel_D_complement_ENTIRE_restricted_SECTION_ALL_actual_BRANCH_full_NATIVE_CODE {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (support : InvariantPredicate labels) (saturated : PartitionSaturated partition.val support.val) (exchange : Bool)
    (payload : ElectionSPBranchSpineSection exchange (equivariantPartitionRestriction partition support))
    (C : Quotient (restrictSetPartition partition.val support.val)) :
    electionSPSeriesSpineNative (((electionOriginalParallelRestrictedBranchSectionLabels vertices partition support saturated exchange).forward payload).val
      ((restrictedPartitionBlockLabels partition support saturated).forward C)).val=
        electionSPSeriesSpineNative (payload.val C).val := by
  have coordinates :
      ((electionOriginalParallelRestrictedBranchSectionLabels vertices partition support saturated exchange).forward payload).val
        ((restrictedPartitionBlockLabels partition support saturated).forward C)=
      (electionOriginalParallelRestrictedBranchFiberLabels vertices partition support saturated C).forward (payload.val C) :=
    dependent_pi_pushforward_at_forward (restrictedPartitionBlockLabels partition support saturated)
      (fun D => ElectionSPBranchSpineFiber partition.val D.val) _ C
  exact (congrArg (fun branch : ElectionSPBranchSpineFiber partition.val
      (restrictedPartitionBlockEmbedding partition.val support.val C) => electionSPSeriesSpineNative branch.val) coordinates).trans
    (election_sp_reverse_ENTIRE_ALL_raw_action_native false (payload.val C).val (restrictedPartitionFiberLabels partition support saturated C))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionOriginalParallelHomogeneousBranchSection {U : Type} {labels : LabelIso U U}
    (exchange : Bool) (partition : EquivariantSetPartition labels) (nativeTag : Nat) :=
  {payload : ElectionSPBranchSpineSection exchange partition // ∀ C,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=nativeTag}

abbrev ElectionOriginalParallelSelectedHomogeneousBranchSection {U : Type} {labels : LabelIso U U}
    (exchange : Bool) (partition : EquivariantSetPartition labels) (support : InvariantPredicate labels)
    (saturated : PartitionSaturated partition.val support.val) (nativeTag : Nat) :=
  {payload : ElectionOriginalParallelSelectedBranchSection exchange partition support saturated // ∀ C,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=nativeTag}

noncomputable def electionOriginalParallelRestrictedHomogeneousSectionLabels {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (support : InvariantPredicate labels) (saturated : PartitionSaturated partition.val support.val) (exchange : Bool) (nativeTag : Nat) :
    LabelIso (ElectionOriginalParallelHomogeneousBranchSection exchange (equivariantPartitionRestriction partition support) nativeTag)
      (ElectionOriginalParallelSelectedHomogeneousBranchSection exchange partition support saturated nativeTag) := by
  let iso := electionOriginalParallelRestrictedBranchSectionLabels vertices partition support saturated exchange
  let indices := restrictedPartitionBlockLabels partition support saturated
  let before := fun payload : ElectionSPBranchSpineSection exchange (equivariantPartitionRestriction partition support) =>
    ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=nativeTag
  let after := fun payload : ElectionOriginalParallelSelectedBranchSection exchange partition support saturated =>
    ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=nativeTag
  have marks (payload : ElectionSPBranchSpineSection exchange (equivariantPartitionRestriction partition support)) :
      after (iso.forward payload) ↔ before payload := by
    have codes C := congrArg (fun code => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature code))
      (election_parallel_D_complement_ENTIRE_restricted_SECTION_ALL_actual_BRANCH_full_NATIVE_CODE
        vertices partition support saturated exchange payload C)
    constructor
    · intro all C
      exact (codes C).symm.trans (all (indices.forward C))
    · intro all D
      have atC := (codes (indices.backward D)).trans (all (indices.backward D))
      exact (congrArg (fun q => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionSPSeriesSpineNative ((iso.forward payload).val q).val))) (indices.right_inverse D)).symm.trans atC
  exact markedSubtypeLabels iso before after marks

theorem election_parallel_D_complement_ENTIRE_actual_A_CLASS_physical_SUPPORT_SATURATED {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    PartitionSaturated partition.val (electionOriginalParallelFixedClassSupport partition selected).val :=
  fun _ _ related => Iff.of_eq (congrArg (fun C => C=selected.val) (Quotient.sound related))

theorem election_parallel_D_complement_ENTIRE_actual_A_SUPPORT_block_SELECTION_exact {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    equivariantPartitionBlockSelection partition (electionOriginalParallelFixedClassSupport partition selected)
      (election_parallel_D_complement_ENTIRE_actual_A_CLASS_physical_SUPPORT_SATURATED partition selected)=
        electionOriginalParallelFixedClassPredicate partition selected := by
  apply Subtype.ext
  funext C
  induction C using Quotient.inductionOn with
  | h v => rfl

theorem election_parallel_D_complement_ENTIRE_actual_COMPLEMENT_SUPPORT_block_SELECTION_exact {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    equivariantPartitionBlockSelection partition
      (complementInvariantPredicate labels (electionOriginalParallelFixedClassSupport partition selected))
      (complementPartitionSaturated partition.val (electionOriginalParallelFixedClassSupport partition selected).val
        (election_parallel_D_complement_ENTIRE_actual_A_CLASS_physical_SUPPORT_SATURATED partition selected))=
      complementInvariantPredicate (equivariantPartitionBlockPermutation partition)
        (electionOriginalParallelFixedClassPredicate partition selected) :=
  (equivariant_partition_block_selection_complement partition (electionOriginalParallelFixedClassSupport partition selected)
    (election_parallel_D_complement_ENTIRE_actual_A_CLASS_physical_SUPPORT_SATURATED partition selected)).trans
      (congrArg (complementInvariantPredicate (equivariantPartitionBlockPermutation partition))
        (election_parallel_D_complement_ENTIRE_actual_A_SUPPORT_block_SELECTION_exact partition selected))

abbrev ElectionOriginalParallelComplementDSection {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :=
  ElectionOriginalParallelHomogeneousBranchSection false
    (equivariantPartitionRestriction partition (complementInvariantPredicate labels
      (electionOriginalParallelFixedClassSupport partition selected))) 12

/-- BOTH FULL original D-remainder section/actual complementary
physical partition D-section inverses. This transports every branch
object and all nontrivial quotient cycles, not merely their tags. -/
noncomputable def electionOriginalParallelRemainderComplementDSectionLabels {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    LabelIso (ElectionOriginalParallelRemainderDSection partition selected)
      (ElectionOriginalParallelComplementDSection partition selected) := by
  let support := electionOriginalParallelFixedClassSupport partition selected
  let saturated := election_parallel_D_complement_ENTIRE_actual_A_CLASS_physical_SUPPORT_SATURATED partition selected
  have iso := electionOriginalParallelRestrictedHomogeneousSectionLabels vertices partition
    (complementInvariantPredicate labels support) (complementPartitionSaturated partition.val support.val saturated) false 12
  unfold ElectionOriginalParallelSelectedHomogeneousBranchSection ElectionOriginalParallelSelectedBranchSection at iso
  rw [election_parallel_D_complement_ENTIRE_actual_COMPLEMENT_SUPPORT_block_SELECTION_exact partition selected] at iso
  exact iso.symm

noncomputable def electionOriginalParallelHomogeneousBranchSectionListing {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (exchange : Bool) (partition : EquivariantSetPartition labels) (nativeTag : Nat) :
    FiniteListing (ElectionOriginalParallelHomogeneousBranchSection exchange partition nativeTag) :=
  subtypeListing (electionSPBranchSpineSectionListing vertices exchange partition) _

noncomputable def electionOriginalParallelComplementDSectionListing {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    FiniteListing (ElectionOriginalParallelComplementDSection partition selected) :=
  electionOriginalParallelHomogeneousBranchSectionListing
    (subtypeListing vertices (fun v => ¬(electionOriginalParallelFixedClassSupport partition selected).val v)) false
    (equivariantPartitionRestriction partition (complementInvariantPredicate labels
      (electionOriginalParallelFixedClassSupport partition selected))) 12

theorem election_parallel_D_complement_ENTIRE_actual_WHOLE_D_remainder_count_EQUALS_complement_PHYSICAL_partition_count_ALL_LISTINGS {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (before : FiniteListing (ElectionOriginalParallelRemainderDSection partition selected))
    (after : FiniteListing (ElectionOriginalParallelComplementDSection partition selected)) :
    before.elements.length=after.elements.length := by
  let iso := electionOriginalParallelRemainderComplementDSectionLabels vertices partition selected
  exact bijection_listing_length before after iso.forward iso.backward iso.left_inverse iso.right_inverse

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal multiple-branch condition IFF the physical D population
is nonempty, for an independently chosen distinguished quotient class. -/
theorem election_parallel_D_complement_ENTIRE_actual_MULTIPLE_classes_IFF_nonempty_PHYSICAL_complement {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    (∃ C D : Quotient partition.val,C≠D) ↔
      ∃ v : U,¬(electionOriginalParallelFixedClassSupport partition selected).val v := by
  have represented (C : Quotient partition.val) : ∃ v : U,Quotient.mk partition.val v=C := by
    induction C using Quotient.inductionOn with
    | h v => exact ⟨v,rfl⟩
  constructor
  · rintro ⟨C,D,different⟩
    have other : ∃ E : Quotient partition.val,E≠selected.val := by
      by_cases same : C=selected.val
      · exact ⟨D,fun equal => different (same.trans equal.symm)⟩
      · exact ⟨C,same⟩
    obtain ⟨E,other⟩ := other
    obtain ⟨v,atClass⟩ := represented E
    exact ⟨v,fun member => other (atClass.symm.trans member)⟩
  · rintro ⟨v,other⟩
    exact ⟨Quotient.mk partition.val v,selected.val,other⟩

abbrev ElectionOriginalParallelPhysicalSAComplementData {U : Type} (labels : LabelIso U U) :=
  Sigma (fun partition : EquivariantSetPartition labels =>
    Sigma (fun selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C} =>
      ElectionOriginalFixedSeriesAGraph
        (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected)) ×
          ElectionOriginalParallelComplementDSection partition selected))

noncomputable def electionOriginalParallelPhysicalSAFullDComplementLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionOriginalParallelPhysicalSAGraphDSectionData labels)
      (ElectionOriginalParallelPhysicalSAComplementData labels) where
  forward data := ⟨data.fst,data.snd.fst,data.snd.snd.fst,
    (electionOriginalParallelRemainderComplementDSectionLabels vertices data.fst data.snd.fst).forward data.snd.snd.snd⟩
  backward data := ⟨data.fst,data.snd.fst,data.snd.snd.fst,
    (electionOriginalParallelRemainderComplementDSectionLabels vertices data.fst data.snd.fst).backward data.snd.snd.snd⟩
  left_inverse data := congrArg (fun d => (Sigma.mk data.fst (Sigma.mk data.snd.fst (data.snd.snd.fst,d)) :
    ElectionOriginalParallelPhysicalSAGraphDSectionData labels))
      ((electionOriginalParallelRemainderComplementDSectionLabels vertices data.fst data.snd.fst).left_inverse data.snd.snd.snd)
  right_inverse data := congrArg (fun d => (Sigma.mk data.fst (Sigma.mk data.snd.fst (data.snd.snd.fst,d)) :
    ElectionOriginalParallelPhysicalSAComplementData labels))
      ((electionOriginalParallelRemainderComplementDSectionLabels vertices data.fst data.snd.fst).right_inverse data.snd.snd.snd)

def ElectionOriginalParallelPhysicalComplementFlagPredicate {U : Type} {labels : LabelIso U U}
    (data : ElectionOriginalParallelPhysicalSAComplementData labels) (flag : Bool) : Prop :=
  flag=true ∨ ∃ v : U,¬(electionOriginalParallelFixedClassSupport data.fst data.snd.fst).val v

noncomputable def electionOriginalParallelPhysicalSAComplementFlagLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso
      (Sigma (fun data : ElectionOriginalParallelPhysicalSAGraphDSectionData labels =>
        {flag : Bool // ElectionOriginalParallelPhysicalSAFlagPredicate data flag}))
      (Sigma (fun data : ElectionOriginalParallelPhysicalSAComplementData labels =>
        {flag : Bool // ElectionOriginalParallelPhysicalComplementFlagPredicate data flag})) where
  forward data := ⟨(electionOriginalParallelPhysicalSAFullDComplementLabels vertices labels).forward data.fst,
    ⟨data.snd.val,Or.imp (fun same => same)
      (election_parallel_D_complement_ENTIRE_actual_MULTIPLE_classes_IFF_nonempty_PHYSICAL_complement data.fst.fst data.fst.snd.fst).mp data.snd.property⟩⟩
  backward data := ⟨(electionOriginalParallelPhysicalSAFullDComplementLabels vertices labels).backward data.fst,
    ⟨data.snd.val,Or.imp (fun same => same)
      (election_parallel_D_complement_ENTIRE_actual_MULTIPLE_classes_IFF_nonempty_PHYSICAL_complement data.fst.fst data.fst.snd.fst).mpr data.snd.property⟩⟩
  left_inverse data := by
    apply sigma_subtype_components_ext ElectionOriginalParallelPhysicalSAFlagPredicate
    · exact (electionOriginalParallelPhysicalSAFullDComplementLabels vertices labels).left_inverse data.fst
    · rfl
  right_inverse data := by
    apply sigma_subtype_components_ext ElectionOriginalParallelPhysicalComplementFlagPredicate
    · exact (electionOriginalParallelPhysicalSAFullDComplementLabels vertices labels).right_inverse data.fst
    · rfl

/-- BOTH whole original ordinary-fixed primitive P-A GRAPH maps to
actual fixed S-A on its physical support, FULL D on the complementary
physical restricted partition, and literal flag choice IFF that
complement is nonempty. All actual branch cycles and labels survive. -/
noncomputable def electionOriginalParallelAOrdinaryFixedGraphPhysicalSAComplementFlagLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso
      {graph : {factor : ElectionSPTerminalIrreducibleFactor U //
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2} //
        transportedRelation (electionSPPhysicalPoleActionLabels false labels) graph.val.val=graph.val.val}
      (Sigma (fun data : ElectionOriginalParallelPhysicalSAComplementData labels =>
        {flag : Bool // ElectionOriginalParallelPhysicalComplementFlagPredicate data flag})) :=
  (electionOriginalParallelAOrdinaryFixedGraphPhysicalSAFlagLabels vertices labels).trans
    (electionOriginalParallelPhysicalSAComplementFlagLabels vertices labels)

/-- The ENTIRE frame count now has the actual physical S-A GRAPH
factor and a FULL D-section on the COMPLEMENTARY physical partition.
Every original invariant partition/class is still counted once. -/
theorem election_parallel_D_complement_ENTIRE_original_FIXED_frame_count_ALL_PARTITIONS_actual_S_A_GRAPHS_times_COMPLEMENT_D_ALL_LISTINGS {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (frames : FiniteListing {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val})
    (partitions : FiniteListing (EquivariantSetPartition labels))
    (selectedClasses : ∀ partition : EquivariantSetPartition labels,
      FiniteListing {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (aSections : ∀ (partition : EquivariantSetPartition labels) selected,FiniteListing (ElectionOriginalParallelSelectedASection partition selected))
    (aGraphs : ∀ (partition : EquivariantSetPartition labels) selected,FiniteListing (ElectionOriginalFixedSeriesAGraph
      (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))))
    (dSections : ∀ (partition : EquivariantSetPartition labels) selected,FiniteListing (ElectionOriginalParallelRemainderDSection partition selected))
    (dComplements : ∀ (partition : EquivariantSetPartition labels) selected,FiniteListing (ElectionOriginalParallelComplementDSection partition selected)) :
    frames.elements.length=(partitions.elements.map (fun partition =>
      ((selectedClasses partition).elements.map (fun selected =>
        (aGraphs partition selected).elements.length*(dComplements partition selected).elements.length)).sum)).sum := by
  have counted := election_parallel_A_physical_ENTIRE_original_FIXED_frame_count_ALL_PARTITIONS_actual_S_A_GRAPHS_times_WHOLE_D_ALL_LISTINGS
    vertices labels frames partitions selectedClasses aSections aGraphs dSections
  have row (partition : EquivariantSetPartition labels) :
      ((selectedClasses partition).elements.map (fun selected => (aGraphs partition selected).elements.length*(dSections partition selected).elements.length)).sum=
        ((selectedClasses partition).elements.map (fun selected => (aGraphs partition selected).elements.length*(dComplements partition selected).elements.length)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    exact congrArg (fun n => (aGraphs partition selected).elements.length*n)
      (election_parallel_D_complement_ENTIRE_actual_WHOLE_D_remainder_count_EQUALS_complement_PHYSICAL_partition_count_ALL_LISTINGS
        vertices partition selected (dSections partition selected) (dComplements partition selected))
  exact counted.trans (congrArg List.sum (List.map_congr_left (fun partition _ => row partition)))

noncomputable def electionOriginalParallelAPhysicalSAComplementDCensus {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  ((equivariantSetPartitionListing vertices labels).elements.map (fun partition =>
    ((electionOriginalParallelFixedClassListing vertices partition).elements.map (fun selected =>
      (electionOriginalParallelSelectedAFixedGraphListing vertices partition selected).elements.length*
        (electionOriginalParallelComplementDSectionListing vertices partition selected).elements.length)).sum)).sum

theorem election_parallel_D_complement_ENTIRE_original_FIXED_frame_count_EQUALS_actual_S_A_GRAPH_COMPLEMENT_D_CENSUS {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelAOrdinaryFixedFrameListing vertices labels).elements.length=
      electionOriginalParallelAPhysicalSAComplementDCensus vertices labels :=
  election_parallel_D_complement_ENTIRE_original_FIXED_frame_count_ALL_PARTITIONS_actual_S_A_GRAPHS_times_COMPLEMENT_D_ALL_LISTINGS vertices labels
    (electionOriginalParallelAOrdinaryFixedFrameListing vertices labels) (equivariantSetPartitionListing vertices labels)
    (electionOriginalParallelFixedClassListing vertices) (electionOriginalParallelSelectedASectionListing vertices)
    (electionOriginalParallelSelectedAFixedGraphListing vertices) (electionOriginalParallelRemainderDSectionListing vertices)
    (electionOriginalParallelComplementDSectionListing vertices)

theorem election_parallel_D_complement_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPHS_PLUS_empty_D_EQUALS_TWO_actual_S_A_GRAPH_times_COMPLEMENT_D {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelATagFixedGraphListing vertices labels false).elements.length+
      (electionOriginalParallelAOrdinaryFixedNoDFrameListing vertices labels).elements.length=
        2*electionOriginalParallelAPhysicalSAComplementDCensus vertices labels :=
  (election_parallel_flags_ENTIRE_original_ORDINARY_FIXED_P_A_graph_count_PLUS_empty_D_EQUALS_TWO_actual_CHILD_frames vertices labels).trans
    (congrArg (fun n => 2*n) (election_parallel_D_complement_ENTIRE_original_FIXED_frame_count_EQUALS_actual_S_A_GRAPH_COMPLEMENT_D_CENSUS vertices labels))

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionOriginalParallelFixedClassFrame {U : Type} (labels : LabelIso U U) :=
  Sigma (fun partition : EquivariantSetPartition labels =>
    {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})

abbrev ElectionOriginalParallelNonemptyInvariantSupport {U : Type} (labels : LabelIso U U) :=
  {support : InvariantPredicate labels // ∃ v : U,support.val v}

abbrev ElectionOriginalParallelIndependentSupportFrame {U : Type} (labels : LabelIso U U) :=
  Sigma (fun support : ElectionOriginalParallelNonemptyInvariantSupport labels =>
    EquivariantSetPartition (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val)))

def electionOriginalParallelUniversalSupportPartition {U : Type} (labels : LabelIso U U)
    (support : InvariantPredicate labels) : EquivariantSetPartition (invariantSubsetPermutation labels support) :=
  ⟨electionRMTUniversalPartition {v : U // support.val v},fun _ _ => Iff.rfl⟩

noncomputable def electionOriginalParallelIndependentSupportFrameJoinPartition {U : Type} (labels : LabelIso U U)
    (frame : ElectionOriginalParallelIndependentSupportFrame labels) : EquivariantSetPartition labels :=
  joinEquivariantPartitions labels frame.fst.val (electionOriginalParallelUniversalSupportPartition labels frame.fst.val) frame.snd

noncomputable def electionOriginalParallelIndependentSupportFrameJoinClass {U : Type} (labels : LabelIso U U)
    (frame : ElectionOriginalParallelIndependentSupportFrame labels) :
    {C : Quotient (electionOriginalParallelIndependentSupportFrameJoinPartition labels frame).val //
      (equivariantPartitionBlockPermutation (electionOriginalParallelIndependentSupportFrameJoinPartition labels frame)).forward C=C} := by
  let anchor : {v : U // frame.fst.val.val v} := ⟨Classical.choose frame.fst.property,Classical.choose_spec frame.fst.property⟩
  refine ⟨Quotient.mk _ anchor.val,?_⟩
  apply Quotient.sound
  exact (joined_equivariant_partition_selected_relation labels frame.fst.val
    (electionOriginalParallelUniversalSupportPartition labels frame.fst.val) frame.snd
    ((invariantSubsetPermutation labels frame.fst.val).forward anchor) anchor).mpr trivial

/-- The joined distinguished class has EXACTLY the independently
chosen nonempty physical support, in both directions. -/
theorem election_parallel_support_ENTIRE_independent_JOIN_selected_class_SUPPORT_exact {U : Type}
    (labels : LabelIso U U) (frame : ElectionOriginalParallelIndependentSupportFrame labels) :
    electionOriginalParallelFixedClassSupport (electionOriginalParallelIndependentSupportFrameJoinPartition labels frame)
      (electionOriginalParallelIndependentSupportFrameJoinClass labels frame)=frame.fst.val := by
  let anchor : {v : U // frame.fst.val.val v} := ⟨Classical.choose frame.fst.property,Classical.choose_spec frame.fst.property⟩
  apply Subtype.ext
  funext v
  apply propext
  change Quotient.mk (electionOriginalParallelIndependentSupportFrameJoinPartition labels frame).val v=Quotient.mk _ anchor.val ↔ frame.fst.val.val v
  constructor
  · intro same
    exact (joined_equivariant_partition_saturated labels frame.fst.val
      (electionOriginalParallelUniversalSupportPartition labels frame.fst.val) frame.snd v anchor.val (Quotient.exact same)).mpr anchor.property
  · intro member
    exact Quotient.sound ((joined_equivariant_partition_selected_relation labels frame.fst.val
      (electionOriginalParallelUniversalSupportPartition labels frame.fst.val) frame.snd ⟨v,member⟩ anchor).mpr trivial)

noncomputable def electionOriginalParallelFixedClassSupportFrameExtract {U : Type} (labels : LabelIso U U)
    (frame : ElectionOriginalParallelFixedClassFrame labels) : ElectionOriginalParallelIndependentSupportFrame labels :=
  ⟨⟨electionOriginalParallelFixedClassSupport frame.fst frame.snd,
      election_parallel_A_physical_ENTIRE_actual_FIXED_class_SUPPORT_nonempty frame.fst frame.snd⟩,
    equivariantPartitionRestriction frame.fst (complementInvariantPredicate labels (electionOriginalParallelFixedClassSupport frame.fst frame.snd))⟩

noncomputable def electionOriginalParallelFixedClassSupportFrameRecover {U : Type} (labels : LabelIso U U)
    (frame : ElectionOriginalParallelIndependentSupportFrame labels) : ElectionOriginalParallelFixedClassFrame labels :=
  ⟨electionOriginalParallelIndependentSupportFrameJoinPartition labels frame,electionOriginalParallelIndependentSupportFrameJoinClass labels frame⟩

theorem election_parallel_support_ENTIRE_actual_SELECTED_class_RESTRICTION_universal {U : Type} {labels : LabelIso U U}
    (frame : ElectionOriginalParallelFixedClassFrame labels) :
    equivariantPartitionRestriction frame.fst (electionOriginalParallelFixedClassSupport frame.fst frame.snd)=
      electionOriginalParallelUniversalSupportPartition labels (electionOriginalParallelFixedClassSupport frame.fst frame.snd) := by
  apply Subtype.ext
  apply setoid_relation_ext
  intro a b
  exact ⟨fun _ => trivial,fun _ => (show frame.fst.val.r a.val b.val from Quotient.exact (a.property.trans b.property.symm))⟩

/-- A physical partition and its distinguished class are determined
by the original partition and exact selected physical support. -/
theorem election_parallel_support_ENTIRE_fixed_CLASS_frame_ext {U : Type} {labels : LabelIso U U}
    (first second : ElectionOriginalParallelFixedClassFrame labels) (partitions : first.fst=second.fst)
    (supports : electionOriginalParallelFixedClassSupport first.fst first.snd=
      electionOriginalParallelFixedClassSupport second.fst second.snd) : first=second := by
  rcases first with ⟨partition,C⟩
  rcases second with ⟨other,D⟩
  cases partitions
  have selectedSame : C=D := by
    apply Subtype.ext
    have represented (E : Quotient partition.val) : ∃ v : U,Quotient.mk partition.val v=E := by
      induction E using Quotient.inductionOn with
      | h v => exact ⟨v,rfl⟩
    obtain ⟨v,atC⟩ := represented C.val
    have samePredicates := congrArg (fun predicate : InvariantPredicate labels => predicate.val v) supports
    have atD : Quotient.mk partition.val v=D.val := (Iff.of_eq samePredicates).mp atC
    exact atC.symm.trans atD
  exact congrArg (fun chosen => (Sigma.mk partition chosen : ElectionOriginalParallelFixedClassFrame labels)) selectedSame

/-- BOTH independently chosen nonempty invariant A-support/complement
partition and original fixed distinguished-class partition inverses.
Joining makes ONE universal A block and keeps the independent D
partition literally; no parent graph or SOURCE inverse defines it. -/
noncomputable def electionOriginalParallelFixedClassIndependentSupportFrameLabels {U : Type}
    (labels : LabelIso U U) :
    LabelIso (ElectionOriginalParallelFixedClassFrame labels) (ElectionOriginalParallelIndependentSupportFrame labels) where
  forward := electionOriginalParallelFixedClassSupportFrameExtract labels
  backward := electionOriginalParallelFixedClassSupportFrameRecover labels
  left_inverse frame := by
    apply election_parallel_support_ENTIRE_fixed_CLASS_frame_ext
    · have only := election_parallel_support_ENTIRE_actual_SELECTED_class_RESTRICTION_universal frame
      have joined := join_restrict_saturated_equivariant_partition frame.fst
        (electionOriginalParallelFixedClassSupport frame.fst frame.snd)
        (election_parallel_D_complement_ENTIRE_actual_A_CLASS_physical_SUPPORT_SATURATED frame.fst frame.snd)
      exact (congrArg (fun part => joinEquivariantPartitions labels
        (electionOriginalParallelFixedClassSupport frame.fst frame.snd) part
        (equivariantPartitionRestriction frame.fst (complementInvariantPredicate labels
          (electionOriginalParallelFixedClassSupport frame.fst frame.snd)))) only.symm).trans joined
    · exact election_parallel_support_ENTIRE_independent_JOIN_selected_class_SUPPORT_exact labels
        (electionOriginalParallelFixedClassSupportFrameExtract labels frame)
  right_inverse frame := by
    have supportSame :
        (electionOriginalParallelFixedClassSupportFrameExtract labels
          (electionOriginalParallelFixedClassSupportFrameRecover labels frame)).fst=frame.fst :=
      Subtype.ext (election_parallel_support_ENTIRE_independent_JOIN_selected_class_SUPPORT_exact labels frame)
    apply Sigma.ext supportSame
    have transported := dependent_values_heq (fun support : ElectionOriginalParallelNonemptyInvariantSupport labels =>
      equivariantPartitionRestriction (electionOriginalParallelIndependentSupportFrameJoinPartition labels frame)
        (complementInvariantPredicate labels support.val)) supportSame
    exact transported.trans (heq_of_eq (restrict_join_equivariant_partition_right labels frame.fst.val
      (electionOriginalParallelUniversalSupportPartition labels frame.fst.val) frame.snd))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionOriginalParallelPhysicalDAssembly {U : Type} (labels : LabelIso U U) :=
  Sigma (fun partition : EquivariantSetPartition labels => ElectionOriginalParallelHomogeneousBranchSection false partition 12)

abbrev ElectionOriginalParallelIndependentSupportAllocation {U : Type} (labels : LabelIso U U) :=
  Sigma (fun support : ElectionOriginalParallelNonemptyInvariantSupport labels =>
    ElectionOriginalFixedSeriesAGraph (invariantSubsetPermutation labels support.val) ×
      ElectionOriginalParallelPhysicalDAssembly (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val)))

/-- BOTH full physical S-A graph/complement D-section allocations
and the independent nonempty invariant support times whole unordered
D assembly maps. The independent stock has no parent partition,
distinguished quotient class, parent graph or validity oracle. -/
noncomputable def electionOriginalParallelPhysicalSAIndependentSupportAllocationLabels {U : Type}
    (labels : LabelIso U U) :
    LabelIso (ElectionOriginalParallelPhysicalSAComplementData labels)
      (ElectionOriginalParallelIndependentSupportAllocation labels) := by
  let frames := electionOriginalParallelFixedClassIndependentSupportFrameLabels labels
  let fiber := fun frame : ElectionOriginalParallelIndependentSupportFrame labels =>
    ElectionOriginalFixedSeriesAGraph (invariantSubsetPermutation labels frame.fst.val) ×
      ElectionOriginalParallelHomogeneousBranchSection false frame.snd 12
  let flattened : LabelIso (ElectionOriginalParallelPhysicalSAComplementData labels)
      (Sigma (fun frame : ElectionOriginalParallelFixedClassFrame labels => fiber (frames.forward frame))) := {
    forward := fun data => ⟨⟨data.fst,data.snd.fst⟩,data.snd.snd⟩
    backward := fun data => ⟨data.fst.fst,data.fst.snd,data.snd⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  let reindexed := dependentSigmaReindexLabels frames fiber
  let regroup : LabelIso (Sigma fiber) (ElectionOriginalParallelIndependentSupportAllocation labels) := {
    forward := fun data => ⟨data.fst.fst,data.snd.fst,⟨data.fst.snd,data.snd.snd⟩⟩
    backward := fun data => ⟨⟨data.fst,data.snd.snd.fst⟩,data.snd.fst,data.snd.snd.snd⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact flattened.trans (reindexed.trans regroup)

/-- The forward allocation retains the EXACT actual A support. -/
theorem election_parallel_support_ENTIRE_independent_ALLOCATION_actual_A_SUPPORT_literal {U : Type}
    (labels : LabelIso U U) (data : ElectionOriginalParallelPhysicalSAComplementData labels) :
    ((electionOriginalParallelPhysicalSAIndependentSupportAllocationLabels labels).forward data).fst.val=
      electionOriginalParallelFixedClassSupport data.fst data.snd.fst := rfl

noncomputable def electionOriginalParallelFixedFrameIndependentSupportAllocationLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val}
      (ElectionOriginalParallelIndependentSupportAllocation labels) :=
  (electionOriginalParallelFixedFramePhysicalSAGraphDLabels vertices labels).trans
    ((electionOriginalParallelPhysicalSAFullDComplementLabels vertices labels).trans
      (electionOriginalParallelPhysicalSAIndependentSupportAllocationLabels labels))

def ElectionOriginalParallelIndependentSupportFlagPredicate {U : Type} {labels : LabelIso U U}
    (data : ElectionOriginalParallelIndependentSupportAllocation labels) (flag : Bool) : Prop :=
  flag=true ∨ ∃ v : U,¬data.fst.val.val v

noncomputable def electionOriginalParallelPhysicalSAIndependentSupportFlagLabels {U : Type}
    (labels : LabelIso U U) :
    LabelIso
      (Sigma (fun data : ElectionOriginalParallelPhysicalSAComplementData labels =>
        {flag : Bool // ElectionOriginalParallelPhysicalComplementFlagPredicate data flag}))
      (Sigma (fun data : ElectionOriginalParallelIndependentSupportAllocation labels =>
        {flag : Bool // ElectionOriginalParallelIndependentSupportFlagPredicate data flag})) := by
  let iso := electionOriginalParallelPhysicalSAIndependentSupportAllocationLabels labels
  let paired : LabelIso (ElectionOriginalParallelPhysicalSAComplementData labels × Bool)
      (ElectionOriginalParallelIndependentSupportAllocation labels × Bool) := {
    forward := fun pair => (iso.forward pair.fst,pair.snd)
    backward := fun pair => (iso.backward pair.fst,pair.snd)
    left_inverse := fun pair => Prod.ext (iso.left_inverse pair.fst) rfl
    right_inverse := fun pair => Prod.ext (iso.right_inverse pair.fst) rfl }
  let before := fun pair : ElectionOriginalParallelPhysicalSAComplementData labels × Bool =>
    ElectionOriginalParallelPhysicalComplementFlagPredicate pair.fst pair.snd
  let after := fun pair : ElectionOriginalParallelIndependentSupportAllocation labels × Bool =>
    ElectionOriginalParallelIndependentSupportFlagPredicate pair.fst pair.snd
  let flatten : LabelIso
      (Sigma (fun data : ElectionOriginalParallelPhysicalSAComplementData labels => {flag : Bool // ElectionOriginalParallelPhysicalComplementFlagPredicate data flag}))
      {pair // before pair} := {
    forward := fun data => ⟨(data.fst,data.snd.val),data.snd.property⟩
    backward := fun pair => ⟨pair.val.fst,⟨pair.val.snd,pair.property⟩⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  let expand : LabelIso {pair // after pair}
      (Sigma (fun data : ElectionOriginalParallelIndependentSupportAllocation labels => {flag : Bool // ElectionOriginalParallelIndependentSupportFlagPredicate data flag})) := {
    forward := fun pair => ⟨pair.val.fst,⟨pair.val.snd,pair.property⟩⟩
    backward := fun data => ⟨(data.fst,data.snd.val),data.snd.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact flatten.trans ((markedSubtypeLabels paired before after (fun _ => Iff.rfl)).trans expand)

/-- BOTH ENTIRE original ordinary-fixed P-A GRAPH and independent
nonempty invariant A-support/actual S-A graph/FULL D assembly/literal
flag allocation inverses. There is no parent partition or selected
class in the independent stock. EVERY physical label, branch cycle,
whole child graph and literal flag remains present. -/
noncomputable def electionOriginalParallelAOrdinaryFixedGraphIndependentSupportFlagLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso
      {graph : {factor : ElectionSPTerminalIrreducibleFactor U //
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=2} //
        transportedRelation (electionSPPhysicalPoleActionLabels false labels) graph.val.val=graph.val.val}
      (Sigma (fun data : ElectionOriginalParallelIndependentSupportAllocation labels =>
        {flag : Bool // ElectionOriginalParallelIndependentSupportFlagPredicate data flag})) :=
  (electionOriginalParallelAOrdinaryFixedGraphPhysicalSAComplementFlagLabels vertices labels).trans
    (electionOriginalParallelPhysicalSAIndependentSupportFlagLabels labels)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionOriginalParallelNonemptyInvariantSupportListing {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    FiniteListing (ElectionOriginalParallelNonemptyInvariantSupport labels) :=
  subtypeListing (invariantPredicateListing vertices labels) (fun support => ∃ v : U,support.val v)

noncomputable def electionOriginalParallelPhysicalDAssemblyListing {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : FiniteListing (ElectionOriginalParallelPhysicalDAssembly labels) :=
  sigmaListing (equivariantSetPartitionListing vertices labels)
    (fun partition => electionOriginalParallelHomogeneousBranchSectionListing vertices false partition 12)

noncomputable def electionOriginalParallelSupportSAGraphListing {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (support : ElectionOriginalParallelNonemptyInvariantSupport labels) :
    FiniteListing (ElectionOriginalFixedSeriesAGraph (invariantSubsetPermutation labels support.val)) :=
  electionOriginalFixedSeriesAGraphListing (subtypeListing vertices support.val.val) (invariantSubsetPermutation labels support.val)

noncomputable def electionOriginalParallelSupportComplementDAssemblyListing {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (support : ElectionOriginalParallelNonemptyInvariantSupport labels) :
    FiniteListing (ElectionOriginalParallelPhysicalDAssembly
      (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val))) :=
  electionOriginalParallelPhysicalDAssemblyListing (subtypeListing vertices (fun v => ¬support.val.val v))
    (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val))

/-- The ENTIRE original fixed A/D frame count is the actual SUPPORT
CONVOLUTION of genuine fixed S-A GRAPH counts and independent FULL D
assembly counts on the complementary physical population. Both whole
allocation inverses justify the sum/product; no count grammar occurs. -/
theorem election_parallel_support_ENTIRE_original_FIXED_frame_count_EQUALS_actual_S_A_GRAPH_D_ASSEMBLY_SUPPORT_CONVOLUTION_ALL_LISTINGS {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (frames : FiniteListing {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val})
    (supports : FiniteListing (ElectionOriginalParallelNonemptyInvariantSupport labels))
    (aGraphs : ∀ support : ElectionOriginalParallelNonemptyInvariantSupport labels,
      FiniteListing (ElectionOriginalFixedSeriesAGraph (invariantSubsetPermutation labels support.val)))
    (dAssemblies : ∀ support : ElectionOriginalParallelNonemptyInvariantSupport labels,
      FiniteListing (ElectionOriginalParallelPhysicalDAssembly
        (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val)))) :
    frames.elements.length=(supports.elements.map (fun support =>
      (aGraphs support).elements.length*(dAssemblies support).elements.length)).sum := by
  let independent := sigmaListing supports (fun support => productListing (aGraphs support) (dAssemblies support))
  let iso := electionOriginalParallelFixedFrameIndependentSupportAllocationLabels vertices labels
  have counted := bijection_listing_length frames independent iso.forward iso.backward iso.left_inverse iso.right_inverse
  have total := listSigma_length supports.elements (fun support => (productListing (aGraphs support) (dAssemblies support)).elements)
  have products := List.map_congr_left (l := supports.elements) (fun support _ => listProduct_length (aGraphs support).elements (dAssemblies support).elements)
  exact counted.trans (total.trans (congrArg List.sum products))

/-- Actual all-support graph census. Complete listings serve only
as finite proof witnesses, not the production arithmetic evaluator. -/
noncomputable def electionOriginalParallelASupportConvolution {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  ((electionOriginalParallelNonemptyInvariantSupportListing vertices labels).elements.map (fun support =>
    (electionOriginalParallelSupportSAGraphListing vertices support).elements.length*
      (electionOriginalParallelSupportComplementDAssemblyListing vertices support).elements.length)).sum

theorem election_parallel_support_ENTIRE_original_FIXED_frame_count_EQUALS_actual_SUPPORT_CONVOLUTION {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelAOrdinaryFixedFrameListing vertices labels).elements.length=
      electionOriginalParallelASupportConvolution vertices labels :=
  election_parallel_support_ENTIRE_original_FIXED_frame_count_EQUALS_actual_S_A_GRAPH_D_ASSEMBLY_SUPPORT_CONVOLUTION_ALL_LISTINGS
    vertices labels (electionOriginalParallelAOrdinaryFixedFrameListing vertices labels)
    (electionOriginalParallelNonemptyInvariantSupportListing vertices labels)
    (electionOriginalParallelSupportSAGraphListing vertices) (electionOriginalParallelSupportComplementDAssemblyListing vertices)

/-- Whole original ordinary-fixed P-A graph census joined to BOTH
independent physical support/S-A graph/FULL D assembly allocation
inverses. The only correction is the genuine empty-D frame stock. -/
theorem election_parallel_support_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPHS_PLUS_empty_D_EQUALS_TWO_actual_SUPPORT_CONVOLUTION {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelATagFixedGraphListing vertices labels false).elements.length+
      (electionOriginalParallelAOrdinaryFixedNoDFrameListing vertices labels).elements.length=
        2*electionOriginalParallelASupportConvolution vertices labels :=
  (election_parallel_flags_ENTIRE_original_ORDINARY_FIXED_P_A_graph_count_PLUS_empty_D_EQUALS_TWO_actual_CHILD_frames vertices labels).trans
    (congrArg (fun n => 2*n) (election_parallel_support_ENTIRE_original_FIXED_frame_count_EQUALS_actual_SUPPORT_CONVOLUTION vertices labels))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionOriginalFixedSeriesASpineReturnLabels {U : Type} (labels : LabelIso U U) :
    LabelIso (ElectionOriginalFixedSeriesASpine labels)
      {branch : ElectionSPReturnFixedBranch labels false // electionOriginalNetworkClosureTag
        (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative branch.val.val))=2} where
  forward spine := ⟨⟨spine.val,Subtype.ext spine.property.1⟩,spine.property.2⟩
  backward branch := ⟨branch.val.val,congrArg Subtype.val branch.val.property,branch.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def electionOriginalFixedSeriesASpineConjugacyLabels {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (physical : LabelIso U W)
    (first : LabelIso U U) (second : LabelIso W W)
    (commutes : ∀ v,physical.forward (first.forward v)=second.forward (physical.forward v)) :
    LabelIso (ElectionOriginalFixedSeriesASpine first) (ElectionOriginalFixedSeriesASpine second) := by
  let iso := electionSPReturnBranchConjugacyLabels source target physical first second commutes false
  let before := fun branch : ElectionSPReturnFixedBranch first false => electionOriginalNetworkClosureTag
    (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative branch.val.val))=2
  let after := fun branch : ElectionSPReturnFixedBranch second false => electionOriginalNetworkClosureTag
    (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative branch.val.val))=2
  have marks branch : after (iso.forward branch) ↔ before branch := by
    change electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative (iso.forward branch).val.val))=2 ↔ _
    rw [election_sp_phase_ENTIRE_conjugacy_native source target physical first second commutes false branch]
  exact (electionOriginalFixedSeriesASpineReturnLabels first).trans
    ((markedSubtypeLabels iso before after marks).trans (electionOriginalFixedSeriesASpineReturnLabels second).symm)

noncomputable def electionOriginalFixedSeriesAGraphConjugacyLabels {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (physical : LabelIso U W)
    (first : LabelIso U U) (second : LabelIso W W)
    (commutes : ∀ v,physical.forward (first.forward v)=second.forward (physical.forward v)) :
    LabelIso (ElectionOriginalFixedSeriesAGraph first) (ElectionOriginalFixedSeriesAGraph second) :=
  (electionOriginalFixedSeriesAGraphSpineLabels source first).trans
    ((electionOriginalFixedSeriesASpineConjugacyLabels source target physical first second commutes).trans
      (electionOriginalFixedSeriesAGraphSpineLabels target second).symm)

noncomputable def electionOriginalParallelEmptyPhysicalDAssembly {U : Type} (labels : LabelIso U U)
    (empty : ∀ _v : U,False) : ElectionOriginalParallelPhysicalDAssembly labels := by
  let partition : EquivariantSetPartition labels := ⟨electionRMTUniversalPartition U,fun _ _ => Iff.rfl⟩
  have noClass (C : Quotient partition.val) : False := Quotient.inductionOn C empty
  exact ⟨partition,⟨⟨fun C => False.elim (noClass C),fun C => False.elim (noClass C)⟩,fun C => False.elim (noClass C)⟩⟩

theorem election_parallel_support_ENTIRE_EMPTY_physical_D_ASSEMBLY_unique {U : Type} (labels : LabelIso U U)
    (empty : ∀ _v : U,False) (first second : ElectionOriginalParallelPhysicalDAssembly labels) : first=second := by
  rcases first with ⟨partition,one⟩
  rcases second with ⟨other,two⟩
  have parts : partition=other := Subtype.ext (setoid_relation_ext (fun v _ => False.elim (empty v)))
  cases parts
  have values : one=two := by
    apply Subtype.ext
    apply Subtype.ext
    funext C
    exact False.elim (Quotient.inductionOn C empty)
  exact congrArg (fun payload => (Sigma.mk partition payload : ElectionOriginalParallelPhysicalDAssembly labels)) values

noncomputable def electionOriginalParallelFullSupportPhysicalLabels {U : Type} {labels : LabelIso U U}
    (support : ElectionOriginalParallelNonemptyInvariantSupport labels) (full : ∀ v : U,support.val.val v) :
    LabelIso {v : U // support.val.val v} U where
  forward := Subtype.val
  backward v := ⟨v,full v⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def electionOriginalParallelFullSupportSAEmptyDGraphLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (support : ElectionOriginalParallelNonemptyInvariantSupport labels) (full : ∀ v : U,support.val.val v) :
    LabelIso
      (ElectionOriginalFixedSeriesAGraph (invariantSubsetPermutation labels support.val) ×
        ElectionOriginalParallelPhysicalDAssembly (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val)))
      (ElectionOriginalFixedSeriesAGraph labels) := by
  let graphIso := electionOriginalFixedSeriesAGraphConjugacyLabels (subtypeListing vertices support.val.val) vertices
    (electionOriginalParallelFullSupportPhysicalLabels support full) (invariantSubsetPermutation labels support.val) labels (fun _ => rfl)
  have empty (v : {v : U // ¬support.val.val v}) : False := v.property (full v.val)
  let emptyAssembly := electionOriginalParallelEmptyPhysicalDAssembly
    (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val)) empty
  exact {
    forward := fun data => graphIso.forward data.fst
    backward := fun graph => (graphIso.backward graph,emptyAssembly)
    left_inverse := fun data => Prod.ext (graphIso.left_inverse data.fst)
      (election_parallel_support_ENTIRE_EMPTY_physical_D_ASSEMBLY_unique _ empty emptyAssembly data.snd)
    right_inverse := fun graph => graphIso.right_inverse graph }

abbrev ElectionOriginalParallelFullInvariantSupport {U : Type} (labels : LabelIso U U) :=
  {support : ElectionOriginalParallelNonemptyInvariantSupport labels // ∀ v : U,support.val.val v}

theorem election_parallel_support_ENTIRE_FULL_invariant_SUPPORT_unique {U : Type} (labels : LabelIso U U)
    (first second : ElectionOriginalParallelFullInvariantSupport labels) : first=second := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext v
  exact propext ⟨fun _ => second.property v,fun _ => first.property v⟩

theorem election_parallel_support_ENTIRE_actual_S_A_GRAPH_has_private_VERTEX {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (graph : ElectionOriginalFixedSeriesAGraph labels) : Nonempty U := by
  obtain ⟨joint,_⟩ := election_sp_branch_ENTIRE_actual_branch_has_separator vertices graph.val.val.val graph.val.val.property
  exact ⟨joint⟩

noncomputable def electionOriginalParallelFullSupportOfSAGraph {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (graph : ElectionOriginalFixedSeriesAGraph labels) :
    ElectionOriginalParallelFullInvariantSupport labels := by
  let v := Classical.choice (election_parallel_support_ENTIRE_actual_S_A_GRAPH_has_private_VERTEX vertices labels graph)
  exact ⟨⟨⟨fun _ => True,fun _ => Iff.rfl⟩,⟨v,trivial⟩⟩,fun _ => trivial⟩

/-- BOTH full-support independent S-A/empty-D allocation and whole
original fixed S-A GRAPH inverses, retaining the same physical private
labels. The empty D assembly is derived unique, including order zero. -/
noncomputable def electionOriginalParallelFullSupportAllocationWholeSAGraphLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {data : ElectionOriginalParallelIndependentSupportAllocation labels // ∀ v : U,data.fst.val.val v}
      (ElectionOriginalFixedSeriesAGraph labels) := by
  let fiber := fun support : ElectionOriginalParallelFullInvariantSupport labels =>
    ElectionOriginalFixedSeriesAGraph (invariantSubsetPermutation labels support.val.val) ×
      ElectionOriginalParallelPhysicalDAssembly (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val.val))
  let flatten : LabelIso
      {data : ElectionOriginalParallelIndependentSupportAllocation labels // ∀ v : U,data.fst.val.val v}
      (Sigma fiber) := {
    forward := fun data => ⟨⟨data.val.fst,data.property⟩,data.val.snd⟩
    backward := fun data => ⟨⟨data.fst.val,data.snd⟩,data.fst.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  let fibers : LabelIso (Sigma fiber)
      (Sigma (fun _ : ElectionOriginalParallelFullInvariantSupport labels => ElectionOriginalFixedSeriesAGraph labels)) := {
    forward := fun data => ⟨data.fst,(electionOriginalParallelFullSupportSAEmptyDGraphLabels vertices labels data.fst.val data.fst.property).forward data.snd⟩
    backward := fun data => ⟨data.fst,(electionOriginalParallelFullSupportSAEmptyDGraphLabels vertices labels data.fst.val data.fst.property).backward data.snd⟩
    left_inverse := fun data => congrArg (fun value => (Sigma.mk data.fst value : Sigma fiber))
      ((electionOriginalParallelFullSupportSAEmptyDGraphLabels vertices labels data.fst.val data.fst.property).left_inverse data.snd)
    right_inverse := fun data => congrArg (fun value =>
      (Sigma.mk data.fst value : Sigma (fun _ : ElectionOriginalParallelFullInvariantSupport labels => ElectionOriginalFixedSeriesAGraph labels)))
      ((electionOriginalParallelFullSupportSAEmptyDGraphLabels vertices labels data.fst.val data.fst.property).right_inverse data.snd) }
  let collapse : LabelIso (Sigma (fun _ : ElectionOriginalParallelFullInvariantSupport labels => ElectionOriginalFixedSeriesAGraph labels))
      (ElectionOriginalFixedSeriesAGraph labels) := {
    forward := fun data => data.snd
    backward := fun graph => ⟨electionOriginalParallelFullSupportOfSAGraph vertices labels graph,graph⟩
    left_inverse := fun data => congrArg (fun support =>
      (Sigma.mk support data.snd : Sigma (fun _ : ElectionOriginalParallelFullInvariantSupport labels => ElectionOriginalFixedSeriesAGraph labels)))
      (election_parallel_support_ENTIRE_FULL_invariant_SUPPORT_unique labels _ data.fst)
    right_inverse := fun _ => rfl }
  exact flatten.trans (fibers.trans collapse)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_parallel_support_ENTIRE_actual_FRAME_has_empty_D_IFF_independent_ALLOCATION_SUPPORT_full {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val}) :
    (∀ v : U,((electionOriginalParallelFixedFrameIndependentSupportAllocationLabels vertices labels).forward frame).fst.val.val v) ↔
      ¬ElectionOriginalParallelFrameMultiple frame.val := by
  let partition := electionOriginalParallelFixedFramePartition labels frame
  let selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C} :=
    ⟨electionOriginalParallelASelectedClass frame.val,
      election_parallel_A_support_ENTIRE_actual_SELECTED_A_class_IS_fixed_by_original_QUOTIENT_action vertices labels frame⟩
  change (∀ v : U,(electionOriginalParallelFixedClassSupport partition selected).val v) ↔
    ¬(∃ C D : Quotient partition.val,C≠D)
  have multiple := election_parallel_D_complement_ENTIRE_actual_MULTIPLE_classes_IFF_nonempty_PHYSICAL_complement partition selected
  constructor
  · intro full two
    obtain ⟨v,missing⟩ := multiple.mp two
    exact missing (full v)
  · intro single v
    by_cases member : (electionOriginalParallelFixedClassSupport partition selected).val v
    · exact member
    · exact False.elim (single (multiple.mpr ⟨v,member⟩))

/-- BOTH original empty-D fixed-frame and genuine WHOLE original
fixed S-A GRAPH inverses. The empty correction is identified on the
actual whole private population, not just a selected branch stock. -/
noncomputable def electionOriginalParallelEmptyDFrameWholeSAGraphLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso
      {frame : {f : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels f.val=f.val} //
        ¬ElectionOriginalParallelFrameMultiple frame.val}
      (ElectionOriginalFixedSeriesAGraph labels) :=
  (markedSubtypeLabels (electionOriginalParallelFixedFrameIndependentSupportAllocationLabels vertices labels)
    (fun frame => ¬ElectionOriginalParallelFrameMultiple frame.val)
    (fun data => ∀ v : U,data.fst.val.val v)
    (election_parallel_support_ENTIRE_actual_FRAME_has_empty_D_IFF_independent_ALLOCATION_SUPPORT_full vertices labels)).trans
      (electionOriginalParallelFullSupportAllocationWholeSAGraphLabels vertices labels)

theorem election_parallel_support_ENTIRE_original_EMPTY_D_fixed_FRAME_count_EQUALS_WHOLE_actual_FIXED_S_A_GRAPH_count {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelAOrdinaryFixedNoDFrameListing vertices labels).elements.length=
      (electionOriginalFixedSeriesAGraphListing vertices labels).elements.length := by
  let iso := electionOriginalParallelEmptyDFrameWholeSAGraphLabels vertices labels
  exact bijection_listing_length (electionOriginalParallelAOrdinaryFixedNoDFrameListing vertices labels)
    (electionOriginalFixedSeriesAGraphListing vertices labels) iso.forward iso.backward iso.left_inverse iso.right_inverse

/-- ENTIRE original ordinary-fixed P-A GRAPH count plus genuine
WHOLE fixed S-A GRAPH count equals TWO times the actual S-A*SET(D)
physical SUPPORT CONVOLUTION, at EVERY order/permutation. BOTH whole
graph/allocation inverses and the actual empty-D/S-A inverses justify
all populations and the correction. No scalar grammar is supplied. -/
theorem election_parallel_support_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPHS_PLUS_WHOLE_S_A_GRAPHS_EQUALS_TWO_actual_SUPPORT_CONVOLUTION {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelATagFixedGraphListing vertices labels false).elements.length+
      (electionOriginalFixedSeriesAGraphListing vertices labels).elements.length=
        2*electionOriginalParallelASupportConvolution vertices labels := by
  have corrected := election_parallel_support_ENTIRE_original_EMPTY_D_fixed_FRAME_count_EQUALS_WHOLE_actual_FIXED_S_A_GRAPH_count vertices labels
  exact (congrArg (fun n => (electionOriginalParallelATagFixedGraphListing vertices labels false).elements.length+n) corrected).symm.trans
    (election_parallel_support_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPHS_PLUS_empty_D_EQUALS_TWO_actual_SUPPORT_CONVOLUTION vertices labels)

/-- Exact signed form of the ORIGINAL ordinary P-A counting identity:
TWO times the actual S-A*SET(D) support convolution minus the WHOLE
S-A graph count. This is not yet a cycle-profile/Adams source equation. -/
theorem election_parallel_support_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPH_count_IS_TWO_actual_S_A_SET_D_SUPPORT_CONVOLUTION_MINUS_WHOLE_S_A {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    ((electionOriginalParallelATagFixedGraphListing vertices labels false).elements.length : Int)=
      2*(electionOriginalParallelASupportConvolution vertices labels : Int)-
        ((electionOriginalFixedSeriesAGraphListing vertices labels).elements.length : Int) := by
  have counted := election_parallel_support_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPHS_PLUS_WHOLE_S_A_GRAPHS_EQUALS_TWO_actual_SUPPORT_CONVOLUTION vertices labels
  omega

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionOriginalSAResidualKey :=
  {residual : ElectionOriginalElevenResidual // residual∈[.ras0,.ras1,.ra1]}

def electionOriginalSAResidualKeyListing : FiniteListing ElectionOriginalSAResidualKey where
  elements := [⟨.ras0,by simp⟩,⟨.ras1,by simp⟩,⟨.ra1,by simp⟩]
  nodup := by simp
  complete residual := by
    rcases residual with ⟨residual,member⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> simp

abbrev ElectionOriginalFixedSeriesResidualGraph {U : Type} (labels : LabelIso U U)
    (residual : ElectionOriginalElevenResidual) :=
  {graph : ElectionSPActualSeriesFixedGraph labels false // ElectionOriginalElevenGraphResidual graph.val.val residual}

theorem election_parallel_A_residual_ENTIRE_actual_S_A_GRAPH_has_TRUE_original_SERIES_bit {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (graph : ElectionOriginalFixedSeriesAGraph labels) :
    electionOriginalElevenGraphSeriesBit graph.val.val.val=true :=
  decide_eq_true (election_sp_branch_ENTIRE_actual_branch_has_separator vertices graph.val.val.val graph.val.val.property)

/-- Every genuine original S-A graph has one of the THREE literal
original S residuals. Promotion/survival read its actual full graph
queries; no residual grammar or congruence premise occurs. -/
theorem election_parallel_A_residual_ENTIRE_actual_FIXED_S_A_GRAPH_has_original_THREE_residual {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (graph : ElectionOriginalFixedSeriesAGraph labels) :
    ∃ key : ElectionOriginalSAResidualKey,ElectionOriginalElevenGraphResidual graph.val.val.val key.val := by
  let state := electionOriginalBlockFiniteCode graph.val.val.val (Sum.inl 0) (Sum.inl 1)
  have series := election_parallel_A_residual_ENTIRE_actual_S_A_GRAPH_has_TRUE_original_SERIES_bit vertices labels graph
  have chosen : ∃ key : ElectionOriginalSAResidualKey,electionOriginalElevenNativeClassify state true=some key.val := by
    cases promotion : electionOriginalOneWayPrefixPromotion state with
    | true =>
      refine ⟨⟨.ra1,by simp⟩,?_⟩
      simp [electionOriginalElevenNativeClassify,electionOriginalElevenResidualFromQueries,show electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=2 from graph.property,promotion]
    | false =>
      cases survived : electionOriginalBidirectedPrefixSurvival state with
      | false =>
        refine ⟨⟨.ras0,by simp⟩,?_⟩
        simp [electionOriginalElevenNativeClassify,electionOriginalElevenResidualFromQueries,show electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=2 from graph.property,promotion,survived]
      | true =>
        refine ⟨⟨.ras1,by simp⟩,?_⟩
        simp [electionOriginalElevenNativeClassify,electionOriginalElevenResidualFromQueries,show electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=2 from graph.property,promotion,survived]
  obtain ⟨key,encoded⟩ := chosen
  refine ⟨key,(election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate vertices graph.val.val.val key.val).mp ?_⟩
  rw [series]
  exact encoded

/-- Every one of the THREE independent original graph residuals
has the full original A closure tag; the A filter is DERIVED. -/
theorem election_parallel_A_residual_ENTIRE_original_THREE_S_residuals_DERIVE_actual_A_TAG {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (key : ElectionOriginalSAResidualKey)
    (graph : ElectionOriginalFixedSeriesResidualGraph labels key.val) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph.val.val.val (Sum.inl 0) (Sum.inl 1)))=2 := by
  have encoded := (election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate vertices graph.val.val.val key.val).mpr graph.property
  have matched := (election_eleven_residual_ENTIRE_query_ENCODER_IFF_exact_original_PREDICATE _ _ _ _ _ key.val).mp encoded
  rcases key with ⟨key,member⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> exact matched.1

noncomputable def electionOriginalFixedSAGraphThreeResidualLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionOriginalFixedSeriesAGraph labels)
      (Sigma (fun key : ElectionOriginalSAResidualKey => ElectionOriginalFixedSeriesResidualGraph labels key.val)) where
  forward graph := ⟨Classical.choose (election_parallel_A_residual_ENTIRE_actual_FIXED_S_A_GRAPH_has_original_THREE_residual vertices labels graph),
    ⟨graph.val,Classical.choose_spec (election_parallel_A_residual_ENTIRE_actual_FIXED_S_A_GRAPH_has_original_THREE_residual vertices labels graph)⟩⟩
  backward data := ⟨data.snd.val,election_parallel_A_residual_ENTIRE_original_THREE_S_residuals_DERIVE_actual_A_TAG vertices labels data.fst data.snd⟩
  left_inverse _ := rfl
  right_inverse data := by
    let graph : ElectionOriginalFixedSeriesAGraph labels :=
      ⟨data.snd.val,election_parallel_A_residual_ENTIRE_original_THREE_S_residuals_DERIVE_actual_A_TAG vertices labels data.fst data.snd⟩
    let selected := Classical.choose (election_parallel_A_residual_ENTIRE_actual_FIXED_S_A_GRAPH_has_original_THREE_residual vertices labels graph)
    let member := Classical.choose_spec (election_parallel_A_residual_ENTIRE_actual_FIXED_S_A_GRAPH_has_original_THREE_residual vertices labels graph)
    have same : selected=data.fst := Subtype.ext
      (election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT vertices graph.val.val.val selected.val data.fst.val member data.snd.property)
    have transport (a b : ElectionOriginalSAResidualKey) (eqv : a=b)
        (x : ElectionOriginalFixedSeriesResidualGraph labels a.val) (y : ElectionOriginalFixedSeriesResidualGraph labels b.val)
        (values : x.val=y.val) : HEq x y := by
      cases eqv
      exact heq_of_eq (Subtype.ext values)
    apply Sigma.ext same
    exact transport _ _ same _ _ rfl

noncomputable def electionOriginalFixedSeriesResidualGraphListing {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (residual : ElectionOriginalElevenResidual) :
    FiniteListing (ElectionOriginalFixedSeriesResidualGraph labels residual) :=
  subtypeListing (electionSPActualSeriesFixedGraphListing vertices labels false)
    (fun graph => ElectionOriginalElevenGraphResidual graph.val.val residual)

/-- ENTIRE actual original fixed S-A graph count is EXACTLY the sum
of the THREE original residual graph populations, at every order and
permutation, including all original promotion/survival clauses. -/
theorem election_parallel_A_residual_ENTIRE_actual_FIXED_S_A_count_EQUALS_three_ORIGINAL_residual_GRAPH_counts_ALL_LISTINGS {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (graphs : FiniteListing (ElectionOriginalFixedSeriesAGraph labels))
    (residuals : ∀ key : ElectionOriginalSAResidualKey,FiniteListing (ElectionOriginalFixedSeriesResidualGraph labels key.val)) :
    graphs.elements.length=(residuals ⟨.ras0,by simp⟩).elements.length+
      (residuals ⟨.ras1,by simp⟩).elements.length+(residuals ⟨.ra1,by simp⟩).elements.length := by
  let iso := electionOriginalFixedSAGraphThreeResidualLabels vertices labels
  have counted := bijection_listing_length graphs (sigmaListing electionOriginalSAResidualKeyListing residuals)
    iso.forward iso.backward iso.left_inverse iso.right_inverse
  have total := listSigma_length electionOriginalSAResidualKeyListing.elements (fun key => (residuals key).elements)
  exact counted.trans (total.trans (by simp [electionOriginalSAResidualKeyListing];omega))

theorem election_parallel_A_residual_ENTIRE_WHOLE_original_FIXED_S_A_GRAPH_count_IS_literal_A0_sum {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalFixedSeriesAGraphListing vertices labels).elements.length=
      (electionOriginalFixedSeriesResidualGraphListing vertices labels .ras0).elements.length+
      (electionOriginalFixedSeriesResidualGraphListing vertices labels .ras1).elements.length+
      (electionOriginalFixedSeriesResidualGraphListing vertices labels .ra1).elements.length :=
  election_parallel_A_residual_ENTIRE_actual_FIXED_S_A_count_EQUALS_three_ORIGINAL_residual_GRAPH_counts_ALL_LISTINGS vertices labels
    (electionOriginalFixedSeriesAGraphListing vertices labels) (fun key => electionOriginalFixedSeriesResidualGraphListing vertices labels key.val)

/-- BOTH exact original residual graph and genuine canonical SOURCE
classifier fibres, preserving actual whole object fixedness. -/
noncomputable def electionOriginalFixedSeriesResidualSourceLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (residual : ElectionOriginalElevenResidual) :
    LabelIso (ElectionOriginalFixedSeriesResidualGraph labels residual)
      {graph : ElectionSPActualSeriesFixedGraph labels false //
        electionOriginalElevenSeriesSourceClassify vertices (electionSPActualBranchConnectedGraph graph.val)=some residual} where
  forward graph := ⟨graph.val,(election_eleven_residual_ENTIRE_actual_SOURCE_CLASSIFIER_IFF_independent_original_GRAPH vertices
    (electionSPActualBranchConnectedGraph graph.val.val) residual).mpr graph.property⟩
  backward graph := ⟨graph.val,(election_eleven_residual_ENTIRE_actual_SOURCE_CLASSIFIER_IFF_independent_original_GRAPH vertices
    (electionSPActualBranchConnectedGraph graph.val.val) residual).mp graph.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH actual FULL unordered-D assembly conjugacy maps. Every
whole branch object and every native code is transported; full
quotient cycles remain, with no separate child-fixedness premise. -/
noncomputable def electionOriginalParallelPhysicalDAssemblyConjugacyLabels {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (physical : LabelIso U W)
    (first : LabelIso U U) (second : LabelIso W W)
    (commutes : ∀ v,physical.forward (first.forward v)=second.forward (physical.forward v)) :
    LabelIso (ElectionOriginalParallelPhysicalDAssembly first) (ElectionOriginalParallelPhysicalDAssembly second) := by
  let iso := electionSPBranchSetConjugacyLabels source target physical first second commutes false
  let before := fun data : ElectionSPBranchSetData first false => ∀ C,electionOriginalNetworkClosureTag
    (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (data.snd.val C).val))=12
  let after := fun data : ElectionSPBranchSetData second false => ∀ C,electionOriginalNetworkClosureTag
    (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (data.snd.val C).val))=12
  have marks (data : ElectionSPBranchSetData first false) : after (iso.forward data) ↔ before data := by
    let indices := unrootedQuotientLabels physical data.fst.val
    have codes C := congrArg (fun state => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state))
      (election_sp_native_conjugacy_ENTIRE_actual_cell_native source target physical first second commutes false data C)
    constructor
    · intro all C
      exact (codes C).symm.trans (all (indices.forward C))
    · intro all D
      have atC := (codes (indices.backward D)).trans (all (indices.backward D))
      exact (congrArg (fun q => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionSPSeriesSpineNative ((iso.forward data).snd.val q).val))) (indices.right_inverse D)).symm.trans atC
  let flatten : LabelIso (ElectionOriginalParallelPhysicalDAssembly first) {data // before data} := {
    forward := fun data => ⟨⟨data.fst,data.snd.val⟩,data.snd.property⟩
    backward := fun data => ⟨data.val.fst,⟨data.val.snd,data.property⟩⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  let expand : LabelIso {data // after data} (ElectionOriginalParallelPhysicalDAssembly second) := {
    forward := fun data => ⟨data.val.fst,⟨data.val.snd,data.property⟩⟩
    backward := fun data => ⟨⟨data.fst,data.snd.val⟩,data.snd.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact flatten.trans ((markedSubtypeLabels iso before after marks).trans expand)

theorem election_parallel_numeric_A0_ENTIRE_actual_FIXED_S_A_GRAPH_count_CONJUGACY {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (physical : LabelIso U W)
    (first : LabelIso U U) (second : LabelIso W W)
    (commutes : ∀ v,physical.forward (first.forward v)=second.forward (physical.forward v)) :
    (electionOriginalFixedSeriesAGraphListing source first).elements.length=
      (electionOriginalFixedSeriesAGraphListing target second).elements.length := by
  let iso := electionOriginalFixedSeriesAGraphConjugacyLabels source target physical first second commutes
  exact bijection_listing_length (electionOriginalFixedSeriesAGraphListing source first)
    (electionOriginalFixedSeriesAGraphListing target second) iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem election_parallel_numeric_D_ENTIRE_actual_FULL_D_ASSEMBLY_count_CONJUGACY {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (physical : LabelIso U W)
    (first : LabelIso U U) (second : LabelIso W W)
    (commutes : ∀ v,physical.forward (first.forward v)=second.forward (physical.forward v)) :
    (electionOriginalParallelPhysicalDAssemblyListing source first).elements.length=
      (electionOriginalParallelPhysicalDAssemblyListing target second).elements.length := by
  let iso := electionOriginalParallelPhysicalDAssemblyConjugacyLabels source target physical first second commutes
  exact bijection_listing_length (electionOriginalParallelPhysicalDAssemblyListing source first)
    (electionOriginalParallelPhysicalDAssemblyListing target second) iso.forward iso.backward iso.left_inverse iso.right_inverse

/-- Canonical numeric-profile actual S-A graph count. This is a
complete finite mathematical stock, not the supplied scalar evaluator. -/
noncomputable def electionOriginalNumericSAGraphCount (profile : NumericCycleProfile) : Nat :=
  (electionOriginalFixedSeriesAGraphListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements.length

/-- Canonical numeric-profile FULL D-assembly count, retaining ALL
physical partitions/objects/quotient cycles and the empty assembly. -/
noncomputable def electionOriginalNumericDAssemblyCount (profile : NumericCycleProfile) : Nat :=
  (electionOriginalParallelPhysicalDAssemblyListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements.length

theorem election_parallel_numeric_A0_ENTIRE_original_physical_FIXED_S_A_count_IS_actual_numeric_PROFILE {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalFixedSeriesAGraphListing vertices labels).elements.length=
      electionOriginalNumericSAGraphCount (actualPermutationNumericProfile vertices labels) :=
  election_parallel_numeric_A0_ENTIRE_actual_FIXED_S_A_GRAPH_count_CONJUGACY vertices
    (numericCycleProfileVertexListing (actualPermutationNumericProfile vertices labels))
    (numericCycleProfileSourceLabels vertices labels (actualPermutationNumericProfile vertices labels) rfl) labels
    (numericCycleProfilePermutation (actualPermutationNumericProfile vertices labels))
    (numeric_cycle_profile_source_labels_commutes vertices labels (actualPermutationNumericProfile vertices labels) rfl)

theorem election_parallel_numeric_D_ENTIRE_original_physical_FULL_D_ASSEMBLY_count_IS_actual_numeric_PROFILE {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelPhysicalDAssemblyListing vertices labels).elements.length=
      electionOriginalNumericDAssemblyCount (actualPermutationNumericProfile vertices labels) :=
  election_parallel_numeric_D_ENTIRE_actual_FULL_D_ASSEMBLY_count_CONJUGACY vertices
    (numericCycleProfileVertexListing (actualPermutationNumericProfile vertices labels))
    (numericCycleProfileSourceLabels vertices labels (actualPermutationNumericProfile vertices labels) rfl) labels
    (numericCycleProfilePermutation (actualPermutationNumericProfile vertices labels))
    (numeric_cycle_profile_source_labels_commutes vertices labels (actualPermutationNumericProfile vertices labels) rfl)

theorem election_parallel_numeric_A0_ENTIRE_actual_S_A_count_PROFILE_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionOriginalNumericSAGraphCount first=electionOriginalNumericSAGraphCount second :=
  let source := numericCycleProfileVertexListing first
  let permutation := numericCycleProfilePermutation first
  let inventory := (numeric_cycle_profile_permutation_inventory first).trans same
  election_parallel_numeric_A0_ENTIRE_actual_FIXED_S_A_GRAPH_count_CONJUGACY source (numericCycleProfileVertexListing second)
    (numericCycleProfileSourceLabels source permutation second inventory) permutation (numericCycleProfilePermutation second)
    (numeric_cycle_profile_source_labels_commutes source permutation second inventory)

theorem election_parallel_numeric_D_ENTIRE_actual_FULL_D_count_PROFILE_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionOriginalNumericDAssemblyCount first=electionOriginalNumericDAssemblyCount second :=
  let source := numericCycleProfileVertexListing first
  let permutation := numericCycleProfilePermutation first
  let inventory := (numeric_cycle_profile_permutation_inventory first).trans same
  election_parallel_numeric_D_ENTIRE_actual_FULL_D_ASSEMBLY_count_CONJUGACY source (numericCycleProfileVertexListing second)
    (numericCycleProfileSourceLabels source permutation second inventory) permutation (numericCycleProfilePermutation second)
    (numeric_cycle_profile_source_labels_commutes source permutation second inventory)

noncomputable def electionOriginalNumericSAAssemblyPairWeight (selected remainder : NumericCycleProfile) : Nat :=
  electionOriginalNumericSAGraphCount selected*electionOriginalNumericDAssemblyCount remainder

theorem election_parallel_numeric_A0_D_ENTIRE_actual_PAIR_weight_inventory_invariant
    (selected next remainder rest : NumericCycleProfile) (first : selected.multiplicity=next.multiplicity)
    (last : remainder.multiplicity=rest.multiplicity) :
    electionOriginalNumericSAAssemblyPairWeight selected remainder=electionOriginalNumericSAAssemblyPairWeight next rest :=
  (congrArg (fun a => a*electionOriginalNumericDAssemblyCount remainder)
    (election_parallel_numeric_A0_ENTIRE_actual_S_A_count_PROFILE_inventory_invariant selected next first)).trans
      (congrArg (fun d => electionOriginalNumericSAGraphCount next*d)
        (election_parallel_numeric_D_ENTIRE_actual_FULL_D_count_PROFILE_inventory_invariant remainder rest last))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_parallel_numeric_A0_ENTIRE_actual_S_A_GRAPH_count_EMPTY_population_ZERO {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (empty : ∀ _v : U,False) :
    (electionOriginalFixedSeriesAGraphListing vertices labels).elements.length=0 := by
  have emptyList (xs : List (ElectionOriginalFixedSeriesAGraph labels)) : xs.length=0 := by
    cases xs with
    | nil => rfl
    | cons graph _tail =>
      obtain ⟨v⟩ := election_parallel_support_ENTIRE_actual_S_A_GRAPH_has_private_VERTEX vertices labels graph
      exact False.elim (empty v)
  exact emptyList _

/-- Reindex the proved genuine nonempty-support convolution over ALL
invariant supports. The missing empty-A term is DERIVED zero from the
original S-branch graph domain, not omitted as a grammar convention. -/
theorem election_parallel_numeric_A0_D_ENTIRE_actual_SUPPORT_CONVOLUTION_IS_ALL_invariant_PROFILE_weight_SUM {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    electionOriginalParallelASupportConvolution vertices labels=
      ((invariantPredicateListing vertices labels).elements.map (fun support =>
        electionOriginalNumericSAAssemblyPairWeight (actualMarkedNumericProfile vertices labels support)
          (actualUnmarkedNumericProfile vertices labels support))).sum := by
  let weight := fun support : InvariantPredicate labels =>
    (electionOriginalFixedSeriesAGraphListing (subtypeListing vertices support.val) (invariantSubsetPermutation labels support)).elements.length*
      (electionOriginalParallelPhysicalDAssemblyListing (subtypeListing vertices (fun v => ¬support.val v))
        (invariantSubsetPermutation labels (complementInvariantPredicate labels support))).elements.length
  have normalized (support : InvariantPredicate labels) : weight support=
      electionOriginalNumericSAAssemblyPairWeight (actualMarkedNumericProfile vertices labels support)
        (actualUnmarkedNumericProfile vertices labels support) :=
    (congrArg (fun a => a*(electionOriginalParallelPhysicalDAssemblyListing
      (subtypeListing vertices (fun v => ¬support.val v))
      (invariantSubsetPermutation labels (complementInvariantPredicate labels support))).elements.length)
      (election_parallel_numeric_A0_ENTIRE_original_physical_FIXED_S_A_count_IS_actual_numeric_PROFILE
        (subtypeListing vertices support.val) (invariantSubsetPermutation labels support))).trans
        (congrArg (fun d => electionOriginalNumericSAGraphCount (actualMarkedNumericProfile vertices labels support)*d)
          (election_parallel_numeric_D_ENTIRE_original_physical_FULL_D_ASSEMBLY_count_IS_actual_numeric_PROFILE
            (subtypeListing vertices (fun v => ¬support.val v))
            (invariantSubsetPermutation labels (complementInvariantPredicate labels support))))
  have filtered := weighted_subtype_sum (invariantPredicateListing vertices labels)
    (fun support => ∃ v : U,support.val v) weight
  refine filtered.trans (congrArg List.sum (List.map_congr_left (fun support _ => ?_)))
  by_cases inhabited : ∃ v : U,support.val v
  · exact (ite_eq_left inhabited).trans (normalized support)
  · have emptyA := election_parallel_numeric_A0_ENTIRE_actual_S_A_GRAPH_count_EMPTY_population_ZERO
      (subtypeListing vertices support.val) (invariantSubsetPermutation labels support)
      (fun v => inhabited ⟨v.val,v.property⟩)
    have zero : weight support=0 := by
      change (electionOriginalFixedSeriesAGraphListing _ _).elements.length*_=0
      rw [emptyA,Nat.zero_mul]
    exact (ite_eq_right inhabited).trans (zero.symm.trans (normalized support))

/-- Numeric cycle-profile coefficient of the ACTUAL physical
S-A*SET(D) support product. The factors are genuine whole graph/full
assembly counts; exact cycle-binomial multiplicities are derived. -/
noncomputable def electionOriginalNumericSASetDSupportConvolution (profile : NumericCycleProfile) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    electionRMTSupportCycleBinomial profile selected*
      electionOriginalNumericSAAssemblyPairWeight (numericCycleSelectedProfile profile selected)
        (numericCycleRemainderProfile profile selected))).sum

theorem election_parallel_numeric_A0_D_ENTIRE_original_physical_SUPPORT_CONVOLUTION_IS_exact_CYCLE_BINOMIAL_coefficient {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    electionOriginalParallelASupportConvolution vertices labels=
      electionOriginalNumericSASetDSupportConvolution (actualPermutationNumericProfile vertices labels) :=
  (election_parallel_numeric_A0_D_ENTIRE_actual_SUPPORT_CONVOLUTION_IS_ALL_invariant_PROFILE_weight_SUM vertices labels).trans
    (election_rmt_native_profile_ENTIRE_actual_invariant_selection_NAT_binomial_SUM vertices labels
      electionOriginalNumericSAAssemblyPairWeight election_parallel_numeric_A0_D_ENTIRE_actual_PAIR_weight_inventory_invariant)

/-- EVERY canonical profile, irrespective of presentation bound,
uses its OWN exact vector range and literal product of cycle binomials. -/
theorem election_parallel_numeric_A0_D_ENTIRE_actual_CANONICAL_SUPPORT_CONVOLUTION_IS_given_PROFILE_coefficient
    (profile : NumericCycleProfile) :
    electionOriginalParallelASupportConvolution (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)=
      electionOriginalNumericSASetDSupportConvolution profile :=
  (election_parallel_numeric_A0_D_ENTIRE_actual_SUPPORT_CONVOLUTION_IS_ALL_invariant_PROFILE_weight_SUM
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).trans
      (election_rmt_native_profile_ENTIRE_canonical_selection_NAT_binomial_SUM profile
        electionOriginalNumericSAAssemblyPairWeight election_parallel_numeric_A0_D_ENTIRE_actual_PAIR_weight_inventory_invariant)

/-- ENTIRE original ordinary-fixed P-A GRAPH count, EVERY numeric
cycle profile, BOTH true physical convolution/empty-D inverse joins,
and exact cycle-binomial arithmetic. Adams/exp source evaluation is a
separate still-required clause, not an assumed hypothesis here. -/
theorem election_parallel_numeric_A0_D_ENTIRE_original_FIXED_P_A_GRAPH_count_PLUS_WHOLE_S_A_IS_TWO_exact_PROFILE_coefficient
    (profile : NumericCycleProfile) :
    (electionOriginalParallelATagFixedGraphListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) false).elements.length+
      electionOriginalNumericSAGraphCount profile=2*electionOriginalNumericSASetDSupportConvolution profile :=
  (election_parallel_support_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPHS_PLUS_WHOLE_S_A_GRAPHS_EQUALS_TWO_actual_SUPPORT_CONVOLUTION
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).trans
      (congrArg (fun n => 2*n) (election_parallel_numeric_A0_D_ENTIRE_actual_CANONICAL_SUPPORT_CONVOLUTION_IS_given_PROFILE_coefficient profile))

theorem election_parallel_numeric_A0_D_ENTIRE_original_FIXED_P_A_GRAPH_count_IS_TWO_exact_PROFILE_coefficient_MINUS_WHOLE_S_A
    (profile : NumericCycleProfile) :
    ((electionOriginalParallelATagFixedGraphListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) false).elements.length : Int)=
      2*(electionOriginalNumericSASetDSupportConvolution profile : Int)-(electionOriginalNumericSAGraphCount profile : Int) := by
  have counted := election_parallel_numeric_A0_D_ENTIRE_original_FIXED_P_A_GRAPH_count_PLUS_WHOLE_S_A_IS_TWO_exact_PROFILE_coefficient profile
  omega

/-- The numeric A0 factor in the exact profile coefficient is the
THREE original RAS0/RAS1/RA1 populations, each with its genuine SOURCE
classifier correspondence. No synthetic A alphabet is substituted. -/
theorem election_parallel_numeric_A0_ENTIRE_actual_PROFILE_S_A_count_IS_THREE_original_S_residual_counts
    (profile : NumericCycleProfile) :
    electionOriginalNumericSAGraphCount profile=
      (electionOriginalFixedSeriesResidualGraphListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) .ras0).elements.length+
      (electionOriginalFixedSeriesResidualGraphListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) .ras1).elements.length+
      (electionOriginalFixedSeriesResidualGraphListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) .ra1).elements.length :=
  election_parallel_A_residual_ENTIRE_WHOLE_original_FIXED_S_A_GRAPH_count_IS_literal_A0_sum
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_D_return_ENTIRE_ORDINARY_pole_PARITY_false (length : Nat) :
    electionSPOrbitPoleParity false length=false := by
  induction length with
  | zero => rfl
  | succ n ih => rw [electionSPOrbitPoleParity,ih];rfl

noncomputable def electionOriginalOrdinaryOrbitReturnGraphLabels {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (orbit : ElectionSPBranchBlockOrbit partition) :
    LabelIso (ElectionSPActualOrbitReturnGraph vertices false partition orbit)
      (ElectionSPActualSeriesFixedGraph (electionSPBranchOrbitReturn vertices partition orbit) false) where
  forward graph := ⟨graph.val,Eq.mp
    (congrArg (fun mode : Bool => transportedRelation (electionSPPhysicalPoleActionLabels mode
      (electionSPBranchOrbitReturn vertices partition orbit)) graph.val.val=graph.val.val)
      (election_D_return_ENTIRE_ORDINARY_pole_PARITY_false (ElectionSPBranchBlockCyclePeriod vertices partition orbit))) graph.property⟩
  backward graph := ⟨graph.val,Eq.mpr
    (congrArg (fun mode : Bool => transportedRelation (electionSPPhysicalPoleActionLabels mode
      (electionSPBranchOrbitReturn vertices partition orbit)) graph.val.val=graph.val.val)
      (election_D_return_ENTIRE_ORDINARY_pole_PARITY_false (ElectionSPBranchBlockCyclePeriod vertices partition orbit))) graph.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

noncomputable def electionOriginalOrdinaryWholeReturnGraphLabels {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels) :
    LabelIso (ElectionSPBranchSpineSection false partition)
      (∀ orbit : ElectionSPBranchBlockOrbit partition,
        ElectionSPActualSeriesFixedGraph (electionSPBranchOrbitReturn vertices partition orbit) false) :=
  (electionSPBranchWholeActualReturnLabels vertices false partition).trans
    (dependentPiFiberwiseLabels _ _ (electionOriginalOrdinaryOrbitReturnGraphLabels vertices partition))

/-- EVERY actual branch-cycle POSITION has the SAME full native
code as its genuine physical return GRAPH under the ordinary action.
This is obtained through the WHOLE recovered section maps. -/
theorem election_D_return_ENTIRE_WHOLE_actual_SECTION_EVERY_cycle_POSITION_full_NATIVE_CODE {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (family : ElectionSPBranchSpineSection false partition) (orbit : ElectionSPBranchBlockOrbit partition)
    (k : Fin (ElectionSPBranchBlockCyclePeriod vertices partition orbit)) :
    electionSPSeriesSpineNative (family.val ((electionSPBranchBlockCycleLabels vertices partition).forward ⟨orbit,k⟩)).val=
      electionOriginalBlockFiniteCode
        (((electionOriginalOrdinaryWholeReturnGraphLabels vertices partition).forward family) orbit).val.val (Sum.inl 0) (Sum.inl 1) := by
  let orbitFamily := (electionSPBranchOrbitProductLabels vertices false partition).forward family orbit
  let iso := electionSPBranchOrbitActualGraphLabels vertices false partition orbit
  have same := congrArg (fun data : ElectionSPBranchOrbitFamily vertices false partition orbit =>
    electionSPSeriesSpineNative (data.val k).val) (iso.left_inverse orbitFamily)
  have actual := election_sp_monodromy_ENTIRE_return_graph_ALL_position_native vertices false partition orbit
    (iso.forward orbitFamily) k
  rw [election_D_return_ENTIRE_ORDINARY_pole_PARITY_false] at actual
  exact same.symm.trans actual

/-- Original D means EXACTLY its three genuine pole-completion bits.
All native/graph queries agree, independently of a constructor model. -/
theorem election_D_return_ENTIRE_actual_D_TAG_IFF_original_D_GRAPH_residual {U : Type}
    (vertices : FiniteListing U) (graph : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph (Sum.inl 0) (Sum.inl 1)))=12 ↔
        ElectionOriginalElevenGraphResidual graph .d := by
  unfold ElectionOriginalElevenGraphResidual ElectionOriginalElevenResidualQueriesMatch
  rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]

/-- BOTH whole original D-section and independent product of genuine
original D return-GRAPH maps. EVERY actual branch position, physical
return permutation, original D predicate and complete quotient cycle
is retained. No native-state-fixedness or grammar oracle is supplied. -/
noncomputable def electionOriginalWholeDSectionActualReturnGraphLabels {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels) :
    LabelIso (ElectionOriginalParallelHomogeneousBranchSection false partition 12)
      (∀ orbit : ElectionSPBranchBlockOrbit partition,
        ElectionOriginalFixedSeriesResidualGraph (electionSPBranchOrbitReturn vertices partition orbit) .d) := by
  let iso := electionOriginalOrdinaryWholeReturnGraphLabels vertices partition
  let before := fun family : ElectionSPBranchSpineSection false partition => ∀ C,electionOriginalNetworkClosureTag
    (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (family.val C).val))=12
  let after := fun returns : ∀ orbit : ElectionSPBranchBlockOrbit partition,
      ElectionSPActualSeriesFixedGraph (electionSPBranchOrbitReturn vertices partition orbit) false =>
    ∀ orbit,ElectionOriginalElevenGraphResidual (returns orbit).val.val .d
  have marks (family : ElectionSPBranchSpineSection false partition) : after (iso.forward family) ↔ before family := by
    have codes orbit k := congrArg (fun state => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state))
      (election_D_return_ENTIRE_WHOLE_actual_SECTION_EVERY_cycle_POSITION_full_NATIVE_CODE vertices partition family orbit k)
    constructor
    · intro all C
      let point := (electionSPBranchBlockCycleLabels vertices partition).backward C
      have actual := codes point.fst point.snd
      have tag := (election_D_return_ENTIRE_actual_D_TAG_IFF_original_D_GRAPH_residual
        (partitionBlockListing vertices partition.val (strongSetOrbitBase partition point.fst))
        (iso.forward family point.fst).val.val).mpr (all point.fst)
      have positions := congrArg (fun cell => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionSPSeriesSpineNative (family.val cell).val))) ((electionSPBranchBlockCycleLabels vertices partition).right_inverse C)
      exact positions.symm.trans (actual.trans tag)
    · intro all orbit
      let zero : Fin (ElectionSPBranchBlockCyclePeriod vertices partition orbit) :=
        ⟨0,finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit⟩
      apply (election_D_return_ENTIRE_actual_D_TAG_IFF_original_D_GRAPH_residual
        (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
        (iso.forward family orbit).val.val).mp
      exact (codes orbit zero).symm.trans (all _)
  let marked := markedSubtypeLabels iso before after marks
  let distribute : LabelIso {returns // after returns}
      (∀ orbit : ElectionSPBranchBlockOrbit partition,
        ElectionOriginalFixedSeriesResidualGraph (electionSPBranchOrbitReturn vertices partition orbit) .d) := {
    forward := fun returns orbit => ⟨returns.val orbit,returns.property orbit⟩
    backward := fun returns => ⟨fun orbit => (returns orbit).val,fun orbit => (returns orbit).property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact marked.trans distribute

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionOriginalDNativeCode :=
  {state : ElectionOriginalBlockFiniteState // electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=12}

noncomputable def electionOriginalDNativeCodeListing : FiniteListing ElectionOriginalDNativeCode :=
  subtypeListing electionOriginalBlockFiniteStateListing _

/-- BOTH original fixed S-D GRAPH and actual FULL-native-code/graph
fibre maps. All physical graph/domain/fixedness clauses stay in the
fibres; original D membership and the code tag are proved equivalent. -/
noncomputable def electionOriginalFixedSDGraphNativeFiberLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionOriginalFixedSeriesResidualGraph labels .d)
      (Sigma (fun code : ElectionOriginalDNativeCode =>
        {graph : ElectionSPActualSeriesFixedGraph labels false //
          electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)=code.val})) where
  forward graph := ⟨⟨electionOriginalBlockFiniteCode graph.val.val.val (Sum.inl 0) (Sum.inl 1),
    (election_D_return_ENTIRE_actual_D_TAG_IFF_original_D_GRAPH_residual vertices graph.val.val.val).mpr graph.property⟩,⟨graph.val,rfl⟩⟩
  backward data := ⟨data.snd.val,(election_D_return_ENTIRE_actual_D_TAG_IFF_original_D_GRAPH_residual vertices data.snd.val.val.val).mp
    ((congrArg (fun state => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)) data.snd.property).trans data.fst.property)⟩
  left_inverse _ := rfl
  right_inverse data := by
    rcases data with ⟨⟨code,tag⟩,⟨graph,same⟩⟩
    cases same
    rfl

/-- Exact actual S-D count is the sum of ALL genuine full-state S
fibres with original tag D. The complete code listing is a proof
witness, not an assumed reduced alphabet or eleven-state grammar. -/
theorem election_D_return_ENTIRE_original_FIXED_S_D_GRAPH_count_EQUALS_ALL_full_NATIVE_S_fibres {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalFixedSeriesResidualGraphListing vertices labels .d).elements.length=
      (electionOriginalDNativeCodeListing.elements.map (fun code =>
        electionSPActualSeriesNativeCount vertices labels false code.val)).sum := by
  let codes := electionOriginalDNativeCodeListing
  let fibers := fun code : ElectionOriginalDNativeCode => subtypeListing (electionSPActualSeriesFixedGraphListing vertices labels false)
    (fun graph => electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)=code.val)
  let iso := electionOriginalFixedSDGraphNativeFiberLabels vertices labels
  have counted := cardinality_bijection ⟨electionOriginalFixedSeriesResidualGraphListing vertices labels .d⟩
    ⟨sigmaListing codes fibers⟩ iso.forward iso.backward iso.left_inverse iso.right_inverse
  have summed := cardinality_sigma codes (fun code => ⟨fibers code⟩) ⟨sigmaListing codes fibers⟩
  exact (cardinality_from_listing ⟨electionOriginalFixedSeriesResidualGraphListing vertices labels .d⟩
    (electionOriginalFixedSeriesResidualGraphListing vertices labels .d)).symm.trans (counted.trans summed)

/-- The protected unfuelled full-state numeric S evaluator aggregated
at the EXACT original D predicate. This is not the supplied eleven-
scalar Adams/exp MD loop; that correspondence is still required. -/
noncomputable def electionOriginalNumericSDSourceEvaluator (profile : NumericCycleProfile) : Nat :=
  (electionOriginalDNativeCodeListing.elements.map (fun code => electionSPNumericSeriesEvaluator profile false code.val)).sum

/-- ENTIRE genuine original fixed S-D graph count is the SAME
protected unfuelled native S evaluator at its actual numeric profile,
for EVERY physical population/permutation and every full D code. -/
theorem election_D_return_ENTIRE_original_physical_FIXED_S_D_count_IS_genuine_UNFUELLED_SOURCE_getter {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalFixedSeriesResidualGraphListing vertices labels .d).elements.length=
      electionOriginalNumericSDSourceEvaluator (actualPermutationNumericProfile vertices labels) := by
  refine (election_D_return_ENTIRE_original_FIXED_S_D_GRAPH_count_EQUALS_ALL_full_NATIVE_S_fibres vertices labels).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  exact election_sp_unfuelled_ENTIRE_original_physical_S_count vertices labels false code.val

/-- Every canonical profile gives EXACTLY the genuine whole S-D
stock and its unfuelled evaluator, with no profile-equality premise. -/
theorem election_D_return_ENTIRE_every_PROFILE_S_D_SOURCE_getter_IS_actual_original_GRAPH_count
    (profile : NumericCycleProfile) :
    electionOriginalNumericSDSourceEvaluator profile=
      (electionOriginalFixedSeriesResidualGraphListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) .d).elements.length := by
  apply Eq.symm
  refine (election_D_return_ENTIRE_original_FIXED_S_D_GRAPH_count_EQUALS_ALL_full_NATIVE_S_fibres
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  exact (election_sp_unfuelled_ENTIRE_BOTH_pole_S_evaluator_IS_actual_count profile false code.val).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH ENTIRE original FULL D assembly/independent physical
partition and original D return-GRAPH product inverses. There is no
extra branch ordering, separately fixed child, or parent validator. -/
noncomputable def electionOriginalDAssemblyActualReturnGraphProductLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionOriginalParallelPhysicalDAssembly labels)
      (Sigma (fun partition : EquivariantSetPartition labels =>
        ∀ orbit : ElectionSPBranchBlockOrbit partition,
          ElectionOriginalFixedSeriesResidualGraph (electionSPBranchOrbitReturn vertices partition orbit) .d)) :=
  fiberwiseLabelIso (fun partition => electionOriginalWholeDSectionActualReturnGraphLabels vertices partition)

theorem election_D_return_ENTIRE_original_D_SECTION_count_IS_product_of_ALL_actual_D_RETURN_GRAPH_counts_ALL_LISTINGS {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (sections : FiniteListing (ElectionOriginalParallelHomogeneousBranchSection false partition 12))
    (orbits : FiniteListing (ElectionSPBranchBlockOrbit partition))
    (returns : ∀ orbit : ElectionSPBranchBlockOrbit partition,
      FiniteListing (ElectionOriginalFixedSeriesResidualGraph (electionSPBranchOrbitReturn vertices partition orbit) .d)) :
    sections.elements.length=(orbits.elements.map (fun orbit => (returns orbit).elements.length)).prod := by
  let product := generalPiListing orbits returns
  let iso := electionOriginalWholeDSectionActualReturnGraphLabels vertices partition
  have counted := cardinality_bijection ⟨sections⟩ ⟨product⟩ iso.forward iso.backward iso.left_inverse iso.right_inverse
  have multiplied := cardinality_pi_general orbits (fun orbit => ⟨returns orbit⟩) ⟨product⟩
  have sizes := congrArg List.prod (List.map_congr_left (l := orbits.elements)
    (fun orbit _ => cardinality_from_listing ⟨returns orbit⟩ (returns orbit)))
  exact (cardinality_from_listing ⟨sections⟩ sections).symm.trans (counted.trans (multiplied.trans sizes))

/-- Every D branch-cycle return factor is the genuine original S-D
full native SOURCE getter at the ACTUAL physical return profile. -/
theorem election_D_return_ENTIRE_original_D_SECTION_count_IS_ALL_actual_return_UNFUELLED_S_D_SOURCE_product {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels) :
    (electionOriginalParallelHomogeneousBranchSectionListing vertices false partition 12).elements.length=
      ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
        electionOriginalNumericSDSourceEvaluator (actualPermutationNumericProfile
          (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
          (electionSPBranchOrbitReturn vertices partition orbit)))).prod := by
  let graphs := fun orbit : ElectionSPBranchBlockOrbit partition => electionOriginalFixedSeriesResidualGraphListing
    (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
    (electionSPBranchOrbitReturn vertices partition orbit) .d
  have counted := election_D_return_ENTIRE_original_D_SECTION_count_IS_product_of_ALL_actual_D_RETURN_GRAPH_counts_ALL_LISTINGS
    vertices partition (electionOriginalParallelHomogeneousBranchSectionListing vertices false partition 12)
    (equivariantPartitionBlockOrbitListing vertices partition) graphs
  refine counted.trans (congrArg List.prod (List.map_congr_left (fun orbit _ => ?_)))
  exact election_D_return_ENTIRE_original_physical_FIXED_S_D_count_IS_genuine_UNFUELLED_SOURCE_getter
    (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit)) (electionSPBranchOrbitReturn vertices partition orbit)

/-- Genuine original FULL D-assembly census over EVERY physical
partition and EVERY actual branch-return orbit. Its factors are the
protected unfuelled SOURCE evaluator counts, not graph enumerators or
assumed scalar MD coefficients. All complete finite stocks occur once. -/
noncomputable def electionOriginalDAssemblyActualReturnSourceCensus {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  ((equivariantSetPartitionListing vertices labels).elements.map (fun partition =>
    ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
      electionOriginalNumericSDSourceEvaluator (actualPermutationNumericProfile
        (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
        (electionSPBranchOrbitReturn vertices partition orbit)))).prod)).sum

theorem election_D_return_ENTIRE_original_FULL_D_ASSEMBLY_count_IS_ALL_partition_actual_UNFUELLED_S_D_RETURN_SOURCE_CENSUS {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionOriginalParallelPhysicalDAssemblyListing vertices labels).elements.length=
      electionOriginalDAssemblyActualReturnSourceCensus vertices labels := by
  have total := listSigma_length (equivariantSetPartitionListing vertices labels).elements
    (fun partition => (electionOriginalParallelHomogeneousBranchSectionListing vertices false partition 12).elements)
  exact total.trans (congrArg List.sum (List.map_congr_left (fun partition _ =>
    election_D_return_ENTIRE_original_D_SECTION_count_IS_ALL_actual_return_UNFUELLED_S_D_SOURCE_product vertices partition)))

/-- Every numeric cycle profile now has the actual complete D-SET
count in genuine unfuelled S-D return SOURCE factors. The remaining
centralizer/dilation/assembly regrouping must still DERIVE Adams/exp. -/
theorem election_D_return_ENTIRE_every_PROFILE_FULL_D_count_IS_actual_UNFUELLED_RETURN_SOURCE_CENSUS
    (profile : NumericCycleProfile) :
    electionOriginalNumericDAssemblyCount profile=
      electionOriginalDAssemblyActualReturnSourceCensus (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) :=
  election_D_return_ENTIRE_original_FULL_D_ASSEMBLY_count_IS_ALL_partition_actual_UNFUELLED_S_D_RETURN_SOURCE_CENSUS
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)

/-- The constant D-SET term is ONE because its actual empty physical
assembly is unique. No normalization seed is postulated. -/
theorem election_D_return_ENTIRE_original_EMPTY_physical_D_ASSEMBLY_count_ONE {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (empty : ∀ _v : U,False) :
    (electionOriginalParallelPhysicalDAssemblyListing vertices labels).elements.length=1 := by
  let witness := electionOriginalParallelEmptyPhysicalDAssembly labels empty
  let only : FiniteListing (ElectionOriginalParallelPhysicalDAssembly labels) := {
    elements := [witness]
    nodup := by simp
    complete := fun data => List.mem_singleton.mpr (election_parallel_support_ENTIRE_EMPTY_physical_D_ASSEMBLY_unique labels empty data witness) }
  exact listing_length_independent (electionOriginalParallelPhysicalDAssemblyListing vertices labels) only

/-- The genuine unfuelled primitive S-D source has empty coefficient
ZERO for EVERY zero-weight profile; the actual S graph domain forces it. -/
theorem election_D_return_ENTIRE_genuine_UNFUELLED_S_D_SOURCE_EMPTY_profile_ZERO
    (profile : NumericCycleProfile) (empty : numericCycleProfileWeight profile=0) :
    electionOriginalNumericSDSourceEvaluator profile=0 := by
  have noVertices : (numericCycleProfileVertexListing profile).elements.length=0 :=
    (numeric_cycle_profile_vertex_weight profile).trans empty
  have zero (code : ElectionOriginalDNativeCode) : electionSPNumericSeriesEvaluator profile false code.val=0 :=
    (election_sp_unfuelled_ENTIRE_BOTH_pole_S_evaluator_IS_actual_count profile false code.val).trans
      (election_sp_numeric_series_ENTIRE_actual_S_empty_private_stock_ZERO (numericCycleProfileVertexListing profile)
        (numericCycleProfilePermutation profile) false noVertices code.val)
  exact (congrArg List.sum (List.map_congr_left (fun code _ => zero code))).trans
    (sum_map_zero_weights electionOriginalDNativeCodeListing.elements)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Ordinary standard return transport keeps the ENTIRE literal graph. -/
noncomputable def electionOriginalOrdinaryStandardReturnGraphLabels {slots : Nat}
    (length : Nat) (sizes : Fin (slots+1)→Nat) :
    LabelIso (ElectionSPStandardReturnBranchGraph length sizes false)
      (ElectionSPActualSeriesFixedGraph (returnCyclePermutation sizes) false) where
  forward graph := ⟨graph.val,Eq.mp
    (congrArg (fun mode : Bool => transportedRelation (electionSPPhysicalPoleActionLabels mode
      (returnCyclePermutation sizes)) graph.val.val=graph.val.val)
      (election_D_return_ENTIRE_ORDINARY_pole_PARITY_false (length+1))) graph.property⟩
  backward graph := ⟨graph.val,Eq.mpr
    (congrArg (fun mode : Bool => transportedRelation (electionSPPhysicalPoleActionLabels mode
      (returnCyclePermutation sizes)) graph.val.val=graph.val.val)
      (election_D_return_ENTIRE_ORDINARY_pole_PARITY_false (length+1))) graph.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

noncomputable def electionOriginalSingleOrbitOrdinaryGraphLabels {U : Type} {slots : Nat}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (length : Nat) (sizes : Fin (slots+1)→Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (partition : SingleOrbitPartition permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :=
  (electionSPSingleOrbitStandardGraphLabels vertices permutation length sizes atlas partition false).trans
    (electionOriginalOrdinaryStandardReturnGraphLabels length sizes)

/-- EVERY physical cell in the actual single block orbit has the full
native code of its genuine ordinary standard return GRAPH. -/
theorem election_D_phase_ENTIRE_single_orbit_EVERY_cell_full_NATIVE_CODE {U : Type} {slots : Nat}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (length : Nat) (sizes : Fin (slots+1)→Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (partition : SingleOrbitPartition permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0)))
    (family : ElectionSPBranchSpineSection false (singleOrbitEquivariantPartition partition)) (C : Quotient partition.val) :
    electionSPSeriesSpineNative (family.val C).val=electionOriginalBlockFiniteCode
      ((electionOriginalSingleOrbitOrdinaryGraphLabels vertices permutation length sizes atlas partition).forward family).val.val
        (Sum.inl 0) (Sum.inl 1) := by
  have actual := election_sp_phase_ENTIRE_original_cell_native vertices permutation length sizes atlas partition false family C
  rw [election_D_return_ENTIRE_ORDINARY_pole_PARITY_false] at actual
  exact actual

/-- BOTH actual homogeneous D single-orbit section/original fixed S-D
return GRAPH inverses; D is derived at EVERY physical branch position. -/
noncomputable def electionOriginalSingleOrbitDReturnGraphLabels {U : Type} {slots : Nat}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (length : Nat) (sizes : Fin (slots+1)→Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (partition : SingleOrbitPartition permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :
    LabelIso (ElectionOriginalParallelHomogeneousBranchSection false (singleOrbitEquivariantPartition partition) 12)
      (ElectionOriginalFixedSeriesResidualGraph (returnCyclePermutation sizes) .d) := by
  let iso := electionOriginalSingleOrbitOrdinaryGraphLabels vertices permutation length sizes atlas partition
  let before := fun family : ElectionSPBranchSpineSection false (singleOrbitEquivariantPartition partition) =>
    ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative (family.val C).val))=12
  let after := fun graph : ElectionSPActualSeriesFixedGraph (returnCyclePermutation sizes) false =>
    ElectionOriginalElevenGraphResidual graph.val.val .d
  have marks (family : ElectionSPBranchSpineSection false (singleOrbitEquivariantPartition partition)) :
      after (iso.forward family) ↔ before family := by
    have codes C := congrArg (fun state => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state))
      (election_D_phase_ENTIRE_single_orbit_EVERY_cell_full_NATIVE_CODE vertices permutation length sizes atlas partition family C)
    constructor
    · intro original C
      exact (codes C).trans ((election_D_return_ENTIRE_actual_D_TAG_IFF_original_D_GRAPH_residual
        (returnCycleVertexListing sizes) (iso.forward family).val.val).mpr original)
    · intro all
      apply (election_D_return_ENTIRE_actual_D_TAG_IFF_original_D_GRAPH_residual
        (returnCycleVertexListing sizes) (iso.forward family).val.val).mp
      exact (codes (Quotient.mk partition.val (atlas.labels.backward (orbitCycleOrigin length sizes 0)))).symm.trans (all _)
  exact restrictedLabelIso iso before after (fun family => (marks family).symm)

/-- The source stock is the actual invariant partition with ONE exact
block orbit and its whole physical D section, independent of a return model. -/
abbrev ElectionOriginalExactSingleOrbitDData {U : Type} (permutation : LabelIso U U) (length : Nat) (anchor : U) :=
  Sigma (fun partition : ExactSingleBlockOrbitPartition permutation length anchor =>
    ElectionOriginalParallelHomogeneousBranchSection false partition.val 12)

noncomputable def electionOriginalExactSingleOrbitDListing {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (length : Nat) (anchor : U) :
    FiniteListing (ElectionOriginalExactSingleOrbitDData permutation length anchor) :=
  sigmaListing (exactSingleBlockOrbitListing vertices permutation length anchor)
    (fun partition => electionOriginalParallelHomogeneousBranchSectionListing vertices false partition.val 12)

/-- BOTH whole physical single-D-orbit and independent cyclic PHASE /
original S-D returned GRAPH maps. No cardinality factor is assumed. -/
noncomputable def electionOriginalExactSingleOrbitDPhaseProductLabels {U : Type} {slots : Nat}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (length : Nat) (sizes : Fin (slots+1)→Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    LabelIso (ElectionOriginalExactSingleOrbitDData permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0)))
      (CyclicOrbitAssignment length sizes × ElectionOriginalFixedSeriesResidualGraph (returnCyclePermutation sizes) .d) :=
  (fiberwiseLabelIso (fun partition => electionOriginalSingleOrbitDReturnGraphLabels vertices permutation length sizes atlas
    ((exactSingleBlockOrbitLabels permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))).forward partition))).trans
    (electionSPPhaseSigmaProductLabels ((exactSingleBlockOrbitLabels permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))).trans
      ((singleOrbitPartitionLabels permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))).trans
        (cycleAtlasAssignmentLabels permutation length sizes atlas))))

/-- Exact ALL-order physical single-D-orbit census: the actual phase
factor times the genuine original S-D return-graph count. -/
theorem election_D_phase_ENTIRE_actual_single_orbit_count_IS_derived_PHASE_times_original_S_D_return {U : Type} {slots : Nat}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (length : Nat) (sizes : Fin (slots+1)→Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    (electionOriginalExactSingleOrbitDListing vertices permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))).elements.length=
      (length+1)^slots * (electionOriginalFixedSeriesResidualGraphListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes) .d).elements.length := by
  let source := electionOriginalExactSingleOrbitDListing vertices permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))
  let phases := cyclicOrbitAssignmentListing length sizes
  let graphs := electionOriginalFixedSeriesResidualGraphListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes) .d
  let iso := electionOriginalExactSingleOrbitDPhaseProductLabels vertices permutation length sizes atlas
  have counted := cardinality_bijection ⟨source⟩ ⟨productListing phases graphs⟩ iso.forward iso.backward iso.left_inverse iso.right_inverse
  have product := cardinality_product ⟨phases⟩ ⟨graphs⟩ ⟨productListing phases graphs⟩
  have factor := cyclic_orbit_assignment_count length sizes
  have result : finiteCardinality ⟨source⟩=(length+1)^slots*finiteCardinality ⟨graphs⟩ :=
    counted.trans (product.trans (congrArg (fun n => n*finiteCardinality ⟨graphs⟩) factor))
  change source.elements.length=(length+1)^slots*graphs.elements.length
  exact (cardinality_from_listing ⟨source⟩ source).symm.trans
    (result.trans (congrArg (fun n => (length+1)^slots*n) (cardinality_from_listing ⟨graphs⟩ graphs)))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The genuine full-state S-D source getter depends only on the
actual cycle inventory, proved through graph-conjugacy in EVERY fibre. -/
theorem election_D_phase_ENTIRE_genuine_S_D_SOURCE_getter_PROFILE_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionOriginalNumericSDSourceEvaluator first=electionOriginalNumericSDSourceEvaluator second := by
  unfold electionOriginalNumericSDSourceEvaluator
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  let source := numericCycleProfileVertexListing first
  let permutation := numericCycleProfilePermutation first
  let inventory := (numeric_cycle_profile_permutation_inventory first).trans same
  have actual := election_sp_numeric_series_ENTIRE_actual_GRAPH_native_count_CONJUGACY source
    (numericCycleProfileVertexListing second) permutation (numericCycleProfilePermutation second)
    (numericCycleProfileSourceLabels source permutation second inventory)
    (numeric_cycle_profile_source_labels_commutes source permutation second inventory) false code.val
  exact (election_sp_unfuelled_ENTIRE_BOTH_pole_S_evaluator_IS_actual_count first false code.val).trans
    (actual.trans (election_sp_unfuelled_ENTIRE_BOTH_pole_S_evaluator_IS_actual_count second false code.val).symm)

/-- The anchor changes only the recovered chart. BOTH maps retain the
same actual partition and EVERY literal physical D branch. -/
def electionOriginalExactSingleOrbitDAnchorLabels {U : Type}
    (permutation : LabelIso U U) (length : Nat) (first second : U) :
    LabelIso (ElectionOriginalExactSingleOrbitDData permutation length first)
      (ElectionOriginalExactSingleOrbitDData permutation length second) where
  forward data := ⟨(exactSingleBlockOrbitAnchorLabels permutation length first second).forward data.fst,data.snd⟩
  backward data := ⟨(exactSingleBlockOrbitAnchorLabels permutation length first second).backward data.fst,data.snd⟩
  left_inverse data := by rcases data with ⟨⟨partition,properties⟩,family⟩;rfl
  right_inverse data := by rcases data with ⟨⟨partition,properties⟩,family⟩;rfl

theorem election_D_phase_ENTIRE_actual_single_orbit_D_count_ANCHOR_independent {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (length : Nat) (first second : U) :
    (electionOriginalExactSingleOrbitDListing vertices permutation length first).elements.length=
      (electionOriginalExactSingleOrbitDListing vertices permutation length second).elements.length := by
  let iso := electionOriginalExactSingleOrbitDAnchorLabels permutation length first second
  exact bijection_listing_length (electionOriginalExactSingleOrbitDListing vertices permutation length first)
    (electionOriginalExactSingleOrbitDListing vertices permutation length second) iso.forward iso.backward iso.left_inverse iso.right_inverse

noncomputable def electionOriginalExactSingleOrbitDNormalizedPhaseProductLabels {U I : Type}
    (vertices : FiniteListing U) (cycles : FiniteListing I) (witness : I) (permutation : LabelIso U U)
    (sizes : I→Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (length : Nat) (divides : ∀ i,(length+1)∣sizes i) (anchor : U) :
    LabelIso (ElectionOriginalExactSingleOrbitDData permutation length anchor)
      (CyclicOrbitAssignment length (normalizedCycleOffsets cycles witness sizes length) ×
        ElectionOriginalFixedSeriesResidualGraph (returnCyclePermutation (normalizedCycleOffsets cycles witness sizes length)) .d) :=
  let chart := normalizedCycleAtlas cycles witness permutation sizes positive atlas length divides
  (electionOriginalExactSingleOrbitDAnchorLabels permutation length anchor
    (chart.labels.backward (orbitCycleOrigin length (normalizedCycleOffsets cycles witness sizes length) 0))).trans
    (electionOriginalExactSingleOrbitDPhaseProductLabels vertices permutation length
      (normalizedCycleOffsets cycles witness sizes length) chart)

/-- ENTIRE actual single-orbit D count at any anchor: all original
physical phases times the genuine S-D returned graph source getter at
the DERIVED quotient profile, with every cycle retained. -/
theorem election_D_phase_ENTIRE_actual_single_orbit_D_count_IS_quotient_SOURCE_PHASE_formula {U I : Type}
    (vertices : FiniteListing U) (cycles : FiniteListing I) (witness : I) (permutation : LabelIso U U)
    (sizes : I→Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (length : Nat) (divides : ∀ i,(length+1)∣sizes i) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity) (anchor : U) :
    (electionOriginalExactSingleOrbitDListing vertices permutation length anchor).elements.length=
      (length+1)^(numericCycleProfileCycleCount profile-1)*
        electionOriginalNumericSDSourceEvaluator (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) := by
  let offsets := normalizedCycleOffsets cycles witness sizes length
  let chart := normalizedCycleAtlas cycles witness permutation sizes positive atlas length divides
  let origin := chart.labels.backward (orbitCycleOrigin length offsets 0)
  have counted := (election_D_phase_ENTIRE_actual_single_orbit_D_count_ANCHOR_independent vertices permutation length anchor origin).trans
    (election_D_phase_ENTIRE_actual_single_orbit_count_IS_derived_PHASE_times_original_S_D_return vertices permutation length offsets chart)
  have returned := election_D_return_ENTIRE_original_physical_FIXED_S_D_count_IS_genuine_UNFUELLED_SOURCE_getter
    (returnCycleVertexListing offsets) (returnCyclePermutation offsets)
  have quotient := election_D_phase_ENTIRE_genuine_S_D_SOURCE_getter_PROFILE_inventory_invariant
    (numericNormalizedReturnProfile cycles witness sizes length)
    (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length))
    (numeric_normalized_return_quotient_profile cycles witness sizes positive length divides profile same)
  have result := counted.trans (congrArg (fun n => (length+1)^(cycles.elements.length-1)*n) (returned.trans quotient))
  rw [numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same]
  exact result

/-- A single actual D block orbit occupies EVERY actual input cycle;
its exact block period must divide every original cycle length. -/
theorem election_D_phase_ENTIRE_actual_single_orbit_D_ALL_cycles_DIVISIBLE {U I : Type}
    (permutation : LabelIso U U) (sizes : I→Nat) (positive : ∀ i,0<sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat) (anchor : U)
    (data : ElectionOriginalExactSingleOrbitDData permutation length anchor) :
    ∀ i,(length+1)∣sizes i := by
  intro i
  let point := atlas.labels.backward (cyclicAtlasOrigin sizes positive i)
  have returns := (cycle_atlas_exact_period atlas point).2.1
  change (permutation.power (sizes (atlas.labels.forward point).fst)).forward point=point at returns
  dsimp [point] at returns
  rw [atlas.labels.right_inverse] at returns
  exact partition_block_period_divides_occupied_return data.fst.val anchor point (length+1) (sizes i)
    data.fst.property.2 (data.fst.property.1 (Quotient.mk data.fst.val.val point)) returns

theorem election_D_phase_ENTIRE_actual_single_orbit_D_nondvd_count_ZERO {U I : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (sizes : I→Nat) (positive : ∀ i,0<sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat) (anchor : U)
    (absent : ¬∀ i,(length+1)∣sizes i) :
    (electionOriginalExactSingleOrbitDListing vertices permutation length anchor).elements.length=0 := by
  let listing := electionOriginalExactSingleOrbitDListing vertices permutation length anchor
  have empty := finite_listing_empty listing (fun data => absent
    (election_D_phase_ENTIRE_actual_single_orbit_D_ALL_cycles_DIVISIBLE permutation sizes positive atlas length anchor data))
  exact congrArg List.length empty

/-- ALL original single-D-orbit graph stocks, including every
nondivisible period, equal the explicit quotient-source phase kernel. -/
theorem election_D_phase_ENTIRE_actual_single_orbit_D_count_IS_FULL_divisibility_SOURCE_kernel {U I : Type}
    (vertices : FiniteListing U) (cycles : FiniteListing I) (permutation : LabelIso U U)
    (sizes : I→Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (length : Nat) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity) (anchor : U) :
    (electionOriginalExactSingleOrbitDListing vertices permutation length anchor).elements.length=
      if NumericCycleProfileDivisible profile (length+1) then
        (length+1)^(numericCycleProfileCycleCount profile-1)*
          electionOriginalNumericSDSourceEvaluator (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length))
      else 0 := by
  by_cases divisible : NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left divisible]
    exact election_D_phase_ENTIRE_actual_single_orbit_D_count_IS_quotient_SOURCE_PHASE_formula vertices cycles
      (atlas.labels.forward anchor).fst permutation sizes positive atlas length
      ((numeric_cycle_profile_divisible_model cycles sizes profile same (length+1)).mp divisible) profile same anchor
  · rw [ite_eq_right divisible]
    exact election_D_phase_ENTIRE_actual_single_orbit_D_nondvd_count_ZERO vertices permutation sizes positive atlas length anchor
      (fun all => divisible ((numeric_cycle_profile_divisible_model cycles sizes profile same (length+1)).mpr all))

/-- The ACTUAL graph/partition count divided by its ACTUAL complete
centralizer is EXACTLY the 1/k Adams coefficient of the genuine S-D
source quotient. Nondivisible original periods contribute ZERO. -/
theorem election_D_phase_ENTIRE_actual_single_orbit_D_FULL_SOURCE_centralizer_ADAMS_normalization {U I : Type}
    (vertices : FiniteListing U) (cycles : FiniteListing I) (permutation : LabelIso U U)
    (sizes : I→Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (length : Nat) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity) (anchor : U) :
    mkRat ((electionOriginalExactSingleOrbitDListing vertices permutation length anchor).elements.length : Int)
        (numericCycleCentralizerFactor profile)=
      if NumericCycleProfileDivisible profile (length+1) then
        mkRat 1 (length+1)*
          mkRat (electionOriginalNumericSDSourceEvaluator
            (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) : Int)
            (numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)))
      else 0 := by
  rw [election_D_phase_ENTIRE_actual_single_orbit_D_count_IS_FULL_divisibility_SOURCE_kernel vertices cycles permutation sizes positive atlas length profile same anchor]
  by_cases divisible : NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left divisible,ite_eq_left divisible,
      election_block_adams_ENTIRE_ALL_profiles_FULL_centralizer_quotient_dilation profile length divisible]
    have present : 0<numericCycleProfileCycleCount profile := by
      rw [numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same]
      exact finite_listing_positive cycles (atlas.labels.forward anchor).fst
    exact election_focus_ENTIRE_phase_centralizer_cancel (length+1) (numericCycleProfileCycleCount profile)
      (numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)))
      (electionOriginalNumericSDSourceEvaluator (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)))
      (Nat.zero_lt_succ length) present
  · rw [ite_eq_right divisible,ite_eq_right divisible]
    simp

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Independent transitive physical D stock: an actual invariant
partition with ONE block orbit and its entire covariant D section. -/
abbrev ElectionOriginalTransitiveDData {U : Type} (permutation : LabelIso U U) (anchor : U) :=
  Sigma (fun partition : SingleBlockOrbitPartition permutation anchor =>
    ElectionOriginalParallelHomogeneousBranchSection false partition.val 12)

noncomputable def electionOriginalTransitiveDListing {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    FiniteListing (ElectionOriginalTransitiveDData permutation anchor) :=
  sigmaListing (subtypeListing (equivariantSetPartitionListing vertices permutation)
    (fun partition => PartitionSingleBlockOrbit partition anchor))
    (fun partition => electionOriginalParallelHomogeneousBranchSectionListing vertices false partition.val 12)

/-- BOTH whole original transitive-D and UNIQUE actual finite-period
stock maps, preserving the literal partition and every physical branch. -/
noncomputable def electionOriginalTransitiveDPeriodLabels {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    LabelIso (ElectionOriginalTransitiveDData permutation anchor)
      (Sigma (fun length : Fin vertices.elements.length =>
        ElectionOriginalExactSingleOrbitDData permutation length.val anchor)) := by
  let regroup : LabelIso
      (Sigma (fun period : PeriodIndexedBlockPartition vertices permutation anchor =>
        ElectionOriginalParallelHomogeneousBranchSection false period.snd.val 12))
      (Sigma (fun length : Fin vertices.elements.length =>
        ElectionOriginalExactSingleOrbitDData permutation length.val anchor)) := {
    forward := fun data => ⟨data.fst.fst,⟨data.fst.snd,data.snd⟩⟩
    backward := fun data => ⟨⟨data.fst,data.snd.fst⟩,data.snd.snd⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact (dependentSigmaReindexLabels (singleBlockOrbitPeriodLabels vertices permutation anchor).symm
    (fun partition : SingleBlockOrbitPartition permutation anchor =>
      ElectionOriginalParallelHomogeneousBranchSection false partition.val 12)).symm.trans regroup

theorem election_D_phase_ENTIRE_WHOLE_transitive_D_count_IS_ALL_actual_period_graph_counts {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    (electionOriginalTransitiveDListing vertices permutation anchor).elements.length=
      ((finListing vertices.elements.length).elements.map (fun length =>
        (electionOriginalExactSingleOrbitDListing vertices permutation length.val anchor).elements.length)).sum := by
  let source := electionOriginalTransitiveDListing vertices permutation anchor
  let periods := finListing vertices.elements.length
  let fibers := fun length : Fin vertices.elements.length => electionOriginalExactSingleOrbitDListing vertices permutation length.val anchor
  let iso := electionOriginalTransitiveDPeriodLabels vertices permutation anchor
  have counted := cardinality_bijection ⟨source⟩ ⟨sigmaListing periods fibers⟩ iso.forward iso.backward iso.left_inverse iso.right_inverse
  have summed := cardinality_sigma periods (fun length => ⟨fibers length⟩) ⟨sigmaListing periods fibers⟩
  have entries := congrArg List.sum (List.map_congr_left (l := periods.elements)
    (fun length _ => cardinality_from_listing ⟨fibers length⟩ (fibers length)))
  exact (cardinality_from_listing ⟨source⟩ source).symm.trans (counted.trans (summed.trans entries))

/-- ENTIRE original transitive D contribution is the finite ALL-period
1/k Adams SUM at genuine unfuelled original S-D source quotients.
The actual whole physical count, not a scalar model, is normalized. -/
theorem election_D_phase_ENTIRE_WHOLE_original_transitive_D_SOURCE_coefficient_IS_ALL_period_ADAMS_SUM {U I : Type}
    (vertices : FiniteListing U) (cycles : FiniteListing I) (permutation : LabelIso U U)
    (sizes : I→Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (profile : NumericCycleProfile) (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity) (anchor : U) :
    mkRat ((electionOriginalTransitiveDListing vertices permutation anchor).elements.length : Int)
        (numericCycleCentralizerFactor profile)=
      ((finListing vertices.elements.length).elements.map (fun length =>
        if NumericCycleProfileDivisible profile (length.val+1) then
          mkRat 1 (length.val+1)*
            mkRat (electionOriginalNumericSDSourceEvaluator
              (numericCycleProfileQuotient profile (length.val+1) (Nat.zero_lt_succ length.val)) : Int)
              (numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length.val+1) (Nat.zero_lt_succ length.val)))
        else 0)).sum := by
  rw [election_D_phase_ENTIRE_WHOLE_transitive_D_count_IS_ALL_actual_period_graph_counts vertices permutation anchor,
    ←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact election_D_phase_ENTIRE_actual_single_orbit_D_FULL_SOURCE_centralizer_ADAMS_normalization
    vertices cycles permutation sizes positive atlas length.val profile same anchor

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u w

/-- BOTH whole marked covariant section/restricted marked-section
maps. Marks stay on the actual objects, including nontrivial cycles. -/
noncomputable def electionDMarkedSectionSplitLabels {I : Type u}
    (permutation : LabelIso I I) (selected : InvariantPredicate permutation) (fiber : I→Type w)
    (step : ∀ i,fiber i→fiber (permutation.forward i)) (mark : ∀ i,fiber i→Prop) :
    LabelIso {data : EquivariantSection permutation fiber step // ∀ i,mark i (data.val i)}
      ({data : EquivariantSection (invariantSubsetPermutation permutation selected) (fun i => fiber i.val)
        (restrictedSectionStep permutation selected fiber step) // ∀ i,mark i.val (data.val i)} ×
      {data : EquivariantSection (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
        (fun i => fiber i.val) (restrictedSectionStep permutation (complementInvariantPredicate permutation selected) fiber step) //
          ∀ i,mark i.val (data.val i)}) where
  forward data := (⟨restrictEquivariantSection permutation selected fiber step data.val,fun i => data.property i.val⟩,
    ⟨restrictEquivariantSection permutation (complementInvariantPredicate permutation selected) fiber step data.val,fun i => data.property i.val⟩)
  backward pair := ⟨joinEquivariantSections permutation selected fiber step pair.fst.val pair.snd.val,by
    intro i
    change mark i (if member : selected.val i then pair.fst.val.val ⟨i,member⟩ else pair.snd.val.val ⟨i,member⟩)
    split
    · rename_i member
      exact pair.fst.property ⟨i,member⟩
    · rename_i member
      exact pair.snd.property ⟨i,member⟩⟩
  left_inverse data := Subtype.ext (join_restrict_equivariant_sections permutation selected fiber step data.val)
  right_inverse pair := Prod.ext
    (Subtype.ext (restrict_join_equivariant_sections_left permutation selected fiber step pair.fst.val pair.snd.val))
    (Subtype.ext (restrict_join_equivariant_sections_right permutation selected fiber step pair.fst.val pair.snd.val))

def electionDMarkedTypeEqualityLabels {A B : Type w} (same : A=B) : LabelIso A B := by
  cases same
  exact LabelIso.identity A

/-- BOTH entire homogeneous physical section/independent saturated
support and complementary physical section maps; EVERY native mark
is retained through the actual fibre charts. -/
noncomputable def electionDPhysicalHomogeneousSectionSplitLabels {U : Type}
    (vertices : FiniteListing U) {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation)
    (support : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val support.val) (nativeTag : Nat) :
    LabelIso (ElectionOriginalParallelHomogeneousBranchSection false partition nativeTag)
      (ElectionOriginalParallelHomogeneousBranchSection false (equivariantPartitionRestriction partition support) nativeTag ×
        ElectionOriginalParallelHomogeneousBranchSection false
          (equivariantPartitionRestriction partition (complementInvariantPredicate permutation support)) nativeTag) := by
  let selected := equivariantPartitionBlockSelection partition support saturated
  let marked := fun selector : InvariantPredicate (equivariantPartitionBlockPermutation partition) =>
    {data : EquivariantSection (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition) selector)
      (fun C => ElectionSPBranchSpineFiber partition.val C.val)
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition) selector
        (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep false partition)) //
        ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionSPSeriesSpineNative (data.val C).val))=nativeTag}
  have same := congrArg marked (equivariant_partition_block_selection_complement partition support saturated)
  let changeLabels : LabelIso
      (marked (equivariantPartitionBlockSelection partition (complementInvariantPredicate permutation support)
        (complementPartitionSaturated partition.val support.val saturated)))
      (marked (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selected)) := electionDMarkedTypeEqualityLabels same
  let left := (electionOriginalParallelRestrictedHomogeneousSectionLabels vertices partition support saturated false nativeTag).symm
  let right := ((electionOriginalParallelRestrictedHomogeneousSectionLabels vertices partition
    (complementInvariantPredicate permutation support) (complementPartitionSaturated partition.val support.val saturated) false nativeTag).trans changeLabels).symm
  exact (electionDMarkedSectionSplitLabels (equivariantPartitionBlockPermutation partition) selected
    (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep false partition)
    (fun C branch => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative branch.val))=nativeTag)).trans (productTransportLabels left right)

noncomputable def electionDJoinedHomogeneousSectionSplitLabels {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (support : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation support))
    (right : EquivariantSetPartition (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))) :
    LabelIso (ElectionOriginalParallelHomogeneousBranchSection false (joinEquivariantPartitions permutation support left right) 12)
      (ElectionOriginalParallelHomogeneousBranchSection false left 12 × ElectionOriginalParallelHomogeneousBranchSection false right 12) := by
  have iso := electionDPhysicalHomogeneousSectionSplitLabels vertices (joinEquivariantPartitions permutation support left right)
    support (joined_equivariant_partition_saturated permutation support left right) 12
  rw [restrict_join_equivariant_partition_left,restrict_join_equivariant_partition_right] at iso
  exact iso

abbrev ElectionOriginalDAssemblyAnchorSplitData {U : Type} (permutation : LabelIso U U) (anchor : U) :=
  Sigma (fun shape : EquivariantAnchorOrbitSplit permutation anchor =>
    ElectionOriginalParallelHomogeneousBranchSection false shape.snd.fst.val 12 ×
      ElectionOriginalParallelHomogeneousBranchSection false shape.snd.snd 12)

noncomputable def electionOriginalDAssemblyAnchorSplitLabels {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    LabelIso (ElectionOriginalParallelPhysicalDAssembly permutation) (ElectionOriginalDAssemblyAnchorSplitData permutation anchor) :=
  (dependentSigmaReindexLabels (equivariantAnchorOrbitSplitLabels permutation anchor).symm
    (fun partition => ElectionOriginalParallelHomogeneousBranchSection false partition 12)).symm.trans
    (fiberwiseLabelIso (fun shape => electionDJoinedHomogeneousSectionSplitLabels vertices permutation
      shape.fst.val shape.snd.fst.val shape.snd.snd))

/-- Independent stock of an actual anchored invariant support, its
whole transitive D population, and the WHOLE complement D assembly. -/
abbrev ElectionOriginalDAssemblyAnchorAllocation {U : Type} (permutation : LabelIso U U) (anchor : U) :=
  Sigma (fun support : AnchoredInvariantSelection permutation anchor =>
    ElectionOriginalTransitiveDData (invariantSubsetPermutation permutation support.val) ⟨anchor,support.property⟩ ×
      ElectionOriginalParallelPhysicalDAssembly
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support.val)))

def electionOriginalDAssemblyAnchorPackLabels {U : Type} (permutation : LabelIso U U) (anchor : U) :
    LabelIso (ElectionOriginalDAssemblyAnchorSplitData permutation anchor) (ElectionOriginalDAssemblyAnchorAllocation permutation anchor) where
  forward data := ⟨data.fst.fst,⟨⟨data.fst.snd.fst,data.snd.fst⟩,⟨data.fst.snd.snd,data.snd.snd⟩⟩⟩
  backward data := ⟨⟨data.fst,⟨data.snd.fst.fst,data.snd.snd.fst⟩⟩,⟨data.snd.fst.snd,data.snd.snd.snd⟩⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

/-- BOTH whole original D assembly/independent support-transitive-D
and complementary D-assembly maps. The partition and physical
branch populations are independent; no assembly grammar is assumed. -/
noncomputable def electionOriginalDAssemblyWholeAnchorAllocationLabels {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :=
  (electionOriginalDAssemblyAnchorSplitLabels vertices permutation anchor).trans
    (electionOriginalDAssemblyAnchorPackLabels permutation anchor)

theorem election_D_assembly_ENTIRE_original_WHOLE_count_IS_independent_support_transitive_D_times_complement_D {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    (electionOriginalParallelPhysicalDAssemblyListing vertices permutation).elements.length=
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun support : AnchoredInvariantSelection permutation anchor =>
        (electionOriginalTransitiveDListing (subtypeListing vertices support.val.val)
          (invariantSubsetPermutation permutation support.val) ⟨anchor,support.property⟩).elements.length *
        (electionOriginalParallelPhysicalDAssemblyListing (subtypeListing vertices (fun v => ¬support.val.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support.val))).elements.length)).sum := by
  let source := electionOriginalParallelPhysicalDAssemblyListing vertices permutation
  let supports := anchoredInvariantSelectionListing vertices permutation anchor
  let first := fun support : AnchoredInvariantSelection permutation anchor =>
    electionOriginalTransitiveDListing (subtypeListing vertices support.val.val)
      (invariantSubsetPermutation permutation support.val) ⟨anchor,support.property⟩
  let second := fun support : AnchoredInvariantSelection permutation anchor =>
    electionOriginalParallelPhysicalDAssemblyListing (subtypeListing vertices (fun v => ¬support.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support.val))
  let target := sigmaListing supports (fun support => productListing (first support) (second support))
  let iso := electionOriginalDAssemblyWholeAnchorAllocationLabels vertices permutation anchor
  change source.elements.length=(supports.elements.map (fun support =>
    (first support).elements.length*(second support).elements.length)).sum
  have counted := cardinality_bijection ⟨source⟩ ⟨target⟩ iso.forward iso.backward iso.left_inverse iso.right_inverse
  have summed := cardinality_sigma supports (fun support => ⟨productListing (first support) (second support)⟩) ⟨target⟩
  have entries := congrArg List.sum (List.map_congr_left (l := supports.elements) (fun support _ =>
    (cardinality_product ⟨first support⟩ ⟨second support⟩ ⟨productListing (first support) (second support)⟩).trans
      ((congrArg (fun n => n*finiteCardinality ⟨second support⟩) (cardinality_from_listing ⟨first support⟩ (first support))).trans
        (congrArg (fun n => (first support).elements.length*n) (cardinality_from_listing ⟨second support⟩ (second support))))))
  have result : finiteCardinality ⟨source⟩=(supports.elements.map (fun support =>
      (first support).elements.length*(second support).elements.length)).sum := counted.trans (summed.trans entries)
  exact (cardinality_from_listing ⟨source⟩ source).symm.trans result

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
variable {V : Type}

noncomputable def electionOriginalNumericDSingleOrbitSourceCount (profile : NumericCycleProfile) (length : Nat) : Nat :=
  if NumericCycleProfileDivisible profile (length+1) then
    (length+1)^(numericCycleProfileCycleCount profile-1)*
      electionOriginalNumericSDSourceEvaluator (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length))
  else 0

noncomputable def electionOriginalNumericDTransitiveSourceCount (profile : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight profile) (electionOriginalNumericDSingleOrbitSourceCount profile)

/-- The ENTIRE actual physical transitive D population is the genuine
unfuelled S-D quotient source census, for ALL exact return periods. -/
theorem election_D_assembly_ENTIRE_actual_transitive_D_count_IS_numeric_SOURCE {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (anchor : U) :
    (electionOriginalTransitiveDListing vertices permutation anchor).elements.length=
      electionOriginalNumericDTransitiveSourceCount profile := by
  have size : vertices.elements.length=numericCycleProfileWeight profile :=
    (actual_permutation_numeric_profile_weight vertices permutation).symm.trans
      (numeric_cycle_profile_weight_invariant (actualPermutationNumericProfile vertices permutation) profile same)
  refine (election_D_phase_ENTIRE_WHOLE_transitive_D_count_IS_ALL_actual_period_graph_counts vertices permutation anchor).trans ?_
  change _=((finListing (numericCycleProfileWeight profile)).elements.map
    (fun length => electionOriginalNumericDSingleOrbitSourceCount profile length.val)).sum
  rw [←size]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact election_D_phase_ENTIRE_actual_single_orbit_D_count_IS_FULL_divisibility_SOURCE_kernel vertices
    (permutationOrbitListing vertices permutation) permutation (finiteOrbitPeriod vertices permutation)
    (finite_orbit_period_positive vertices permutation) (finitePermutationCycleAtlas vertices permutation) length.val profile
    ((permutation_orbit_inventory_atlas vertices (permutationOrbitListing vertices permutation) permutation
      (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
      (finitePermutationCycleAtlas vertices permutation)).symm.trans same) anchor

theorem election_D_assembly_ENTIRE_numeric_transitive_D_SOURCE_count_PROFILE_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionOriginalNumericDTransitiveSourceCount first=electionOriginalNumericDTransitiveSourceCount second := by
  have cycles := numeric_cycle_profile_cycle_count_invariant first second same
  have weight := numeric_cycle_profile_weight_invariant first second same
  have divisible (period : Nat) : NumericCycleProfileDivisible first period ↔ NumericCycleProfileDivisible second period :=
    (numeric_cycle_profile_divisible_model (numericCycleProfileIndexListing first) (numericCycleProfileIndexLength first)
      first (numeric_cycle_profile_index_inventory first) period).trans
      (numeric_cycle_profile_divisible_model (numericCycleProfileIndexListing first) (numericCycleProfileIndexLength first)
        second ((numeric_cycle_profile_index_inventory first).trans same) period).symm
  unfold electionOriginalNumericDTransitiveSourceCount NatPrefixSum
  rw [weight]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  unfold electionOriginalNumericDSingleOrbitSourceCount
  rw [cycles,propext (divisible (length.val+1))]
  by_cases fits : NumericCycleProfileDivisible second (length.val+1)
  · rw [ite_eq_left fits,ite_eq_left fits]
    exact congrArg (fun count => (length.val+1)^(numericCycleProfileCycleCount second-1)*count)
      (election_D_phase_ENTIRE_genuine_S_D_SOURCE_getter_PROFILE_inventory_invariant _ _
        (funext (fun size => congrFun same ((length.val+1)*size))))
  · rw [ite_eq_right fits,ite_eq_right fits]

noncomputable def electionOriginalPhysicalDAssemblyCount {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) : Nat :=
  (electionOriginalParallelPhysicalDAssemblyListing vertices permutation).elements.length

noncomputable def electionOriginalNumericDOrbitAssemblyMass (selected remainder : NumericCycleProfile) : Int :=
  (electionOriginalNumericDTransitiveSourceCount selected : Int)*(electionOriginalNumericDAssemblyCount remainder : Int)

theorem election_D_assembly_ENTIRE_numeric_orbit_complement_mass_PROFILE_inventory_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (left : firstSelected.multiplicity=secondSelected.multiplicity)
    (right : firstRemainder.multiplicity=secondRemainder.multiplicity) :
    electionOriginalNumericDOrbitAssemblyMass firstSelected firstRemainder=
      electionOriginalNumericDOrbitAssemblyMass secondSelected secondRemainder := by
  unfold electionOriginalNumericDOrbitAssemblyMass
  rw [election_D_assembly_ENTIRE_numeric_transitive_D_SOURCE_count_PROFILE_inventory_invariant firstSelected secondSelected left,
    election_parallel_numeric_D_ENTIRE_actual_FULL_D_count_PROFILE_inventory_invariant firstRemainder secondRemainder right]

noncomputable def electionOriginalPhysicalDOrbitAssemblyMass {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (selected : InvariantPredicate permutation) : Int :=
  electionOriginalNumericDOrbitAssemblyMass (actualMarkedNumericProfile vertices permutation selected)
    (actualUnmarkedNumericProfile vertices permutation selected)

/-- WHOLE original D assemblies satisfy the actual anchor-support
convolution with independent transitive D and complement populations,
using their genuine source counts on EVERY physical support. -/
theorem election_D_assembly_ENTIRE_original_profile_anchor_convolution {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    (electionOriginalPhysicalDAssemblyCount vertices permutation : Int)=
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected => electionOriginalPhysicalDOrbitAssemblyMass vertices permutation selected.val)).sum := by
  have original := congrArg (fun count : Nat => (count : Int))
    (election_D_assembly_ENTIRE_original_WHOLE_count_IS_independent_support_transitive_D_times_complement_D vertices permutation anchor)
  rw [←sum_map_nat_cast] at original
  refine original.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [Int.natCast_mul,
    election_D_assembly_ENTIRE_actual_transitive_D_count_IS_numeric_SOURCE (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) (actualMarkedNumericProfile vertices permutation selected.val) rfl ⟨anchor,selected.property⟩,
    election_parallel_numeric_D_ENTIRE_original_physical_FULL_D_ASSEMBLY_count_IS_actual_numeric_PROFILE
      (subtypeListing vertices (fun v => ¬selected.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))]
  rfl

theorem election_D_assembly_ENTIRE_original_degree_support_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (vertices.elements.length : Int)*(electionOriginalPhysicalDAssemblyCount vertices permutation : Int)=
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        ((subtypeListing vertices selected.val).elements.length : Int)*
          electionOriginalPhysicalDOrbitAssemblyMass vertices permutation selected)).sum := by
  classical
  let listing := invariantPredicateListing vertices permutation
  let weight := electionOriginalPhysicalDOrbitAssemblyMass vertices permutation
  have atAnchor (anchor : V) : (electionOriginalPhysicalDAssemblyCount vertices permutation : Int)=
      (listing.elements.map (fun selected => if selected.val anchor then weight selected else 0)).sum :=
    (election_D_assembly_ENTIRE_original_profile_anchor_convolution vertices permutation anchor).trans
      (weighted_subtype_sum_integer listing (fun selected => selected.val anchor) weight)
  calc
    _ = (vertices.elements.map (fun _ => (electionOriginalPhysicalDAssemblyCount vertices permutation : Int))).sum :=
      (election_focus_SET_ENTIRE_sum_constant_integer vertices.elements _).symm
    _ = (vertices.elements.map (fun anchor =>
        (listing.elements.map (fun selected => if selected.val anchor then weight selected else 0)).sum)).sum :=
      congrArg List.sum (List.map_congr_left (fun anchor _ => atAnchor anchor))
    _ = (listing.elements.map (fun selected =>
        (vertices.elements.map (fun anchor => if selected.val anchor then weight selected else 0)).sum)).sum :=
      sum_map_exchange_integer vertices.elements listing.elements _
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro selected _
      exact (weighted_subtype_sum_integer vertices selected.val (fun _ => weight selected)).symm.trans
        (election_focus_SET_ENTIRE_sum_constant_integer (subtypeListing vertices selected.val).elements (weight selected))

noncomputable def electionOriginalNumericDAssemblyDegreeMass (selected remainder : NumericCycleProfile) : Int :=
  (numericCycleProfileWeight selected : Int)*electionOriginalNumericDOrbitAssemblyMass selected remainder

theorem election_D_assembly_ENTIRE_numeric_degree_mass_PROFILE_inventory_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (left : firstSelected.multiplicity=secondSelected.multiplicity)
    (right : firstRemainder.multiplicity=secondRemainder.multiplicity) :
    electionOriginalNumericDAssemblyDegreeMass firstSelected firstRemainder=electionOriginalNumericDAssemblyDegreeMass secondSelected secondRemainder := by
  unfold electionOriginalNumericDAssemblyDegreeMass
  rw [numeric_cycle_profile_weight_invariant firstSelected secondSelected left,
    election_D_assembly_ENTIRE_numeric_orbit_complement_mass_PROFILE_inventory_invariant firstSelected secondSelected firstRemainder secondRemainder left right]

/-- ENTIRE original SET count, now grouped over ALL independent numeric
cycle inventories. Repeated cycles contribute their EXACT binomial
multiplicity. The degree derivative is derived from original anchors. -/
theorem election_D_assembly_ENTIRE_original_degree_vector_recursion (profile : NumericCycleProfile) :
    (numericCycleProfileWeight profile : Int)*(electionOriginalNumericDAssemblyCount profile : Int)=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        numericCycleSelectionBinomial profile vector *
          electionOriginalNumericDAssemblyDegreeMass (numericCycleSelectedProfile profile vector)
            (numericCycleRemainderProfile profile vector))).sum := by
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  have physical := election_D_assembly_ENTIRE_original_degree_support_convolution vertices permutation
  have weights : vertices.elements.length=numericCycleProfileWeight profile := numeric_cycle_profile_vertex_weight profile
  change (vertices.elements.length : Int)*(electionOriginalNumericDAssemblyCount profile : Int)=_ at physical
  rw [weights] at physical
  refine physical.trans ?_
  have values : ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      ((subtypeListing vertices selected.val).elements.length : Int)*
        electionOriginalPhysicalDOrbitAssemblyMass vertices permutation selected)).sum =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        electionOriginalNumericDAssemblyDegreeMass (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    exact congrArg (fun size : Nat => (size : Int)*electionOriginalPhysicalDOrbitAssemblyMass vertices permutation selected)
      (actual_permutation_numeric_profile_weight (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected)).symm
  exact values.trans (numeric_invariant_profile_vector_sum profile electionOriginalNumericDAssemblyDegreeMass
    election_D_assembly_ENTIRE_numeric_degree_mass_PROFILE_inventory_invariant)


noncomputable def electionOriginalDAssemblyCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionOriginalNumericDAssemblyCount profile : Int) (numericCycleCentralizerFactor profile)

noncomputable def electionOriginalDAdamsContentCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionOriginalNumericDTransitiveSourceCount profile : Int) (numericCycleCentralizerFactor profile)

/-- ALL original normalized D assembly coefficients satisfy the genuine
multivariate total-degree Euler equation. Each COMPLETE subinventory
occurs once; original repeated-cycle binomials and actual centralizers
cancel exactly. No exponential or cycle-index grammar is a premise. -/
theorem election_D_assembly_ENTIRE_original_normalized_EULER_recursion (profile : NumericCycleProfile) :
    (numericCycleProfileWeight profile : Rat)*electionOriginalDAssemblyCycleCoefficient profile=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Rat)*
          electionOriginalDAdamsContentCoefficient (numericCycleSelectedProfile profile vector)*
          electionOriginalDAssemblyCycleCoefficient (numericCycleRemainderProfile profile vector))).sum := by
  have castDegree : (numericCycleProfileWeight profile : Rat)=mkRat (numericCycleProfileWeight profile : Int) 1 := by
    simpa only [Rat.intCast_natCast] using (mk_rat_integer (numericCycleProfileWeight profile : Int)).symm
  unfold electionOriginalDAssemblyCycleCoefficient
  rw [castDegree,Rat.mkRat_mul_mkRat,Nat.one_mul,election_D_assembly_ENTIRE_original_degree_vector_recursion,
    sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  unfold electionOriginalNumericDAssemblyDegreeMass electionOriginalNumericDOrbitAssemblyMass electionOriginalDAdamsContentCoefficient
  exact (congrArg (fun numerator => mkRat numerator (numericCycleCentralizerFactor profile))
    (Int.mul_assoc (numericCycleSelectionBinomial profile vector)
      (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Int)
      ((electionOriginalNumericDTransitiveSourceCount (numericCycleSelectedProfile profile vector) : Int)*
        (electionOriginalNumericDAssemblyCount (numericCycleRemainderProfile profile vector) : Int))).symm).trans
      (by
        rw [←Int.mul_assoc]
        exact election_focus_SET_ENTIRE_binomial_centralizer_rational_cell profile vector _ _ _)


end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_D_assembly_ENTIRE_zero_weight_original_count_ONE (profile : NumericCycleProfile)
    (zero : numericCycleProfileWeight profile=0) : electionOriginalNumericDAssemblyCount profile=1 :=
  election_D_return_ENTIRE_original_EMPTY_physical_D_ASSEMBLY_count_ONE (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) (numeric_cycle_profile_zero_weight_empty profile zero)

theorem election_D_assembly_ENTIRE_zero_weight_original_coefficient_ONE (profile : NumericCycleProfile)
    (zero : numericCycleProfileWeight profile=0) : electionOriginalDAssemblyCycleCoefficient profile=1 := by
  have centralizer : numericCycleCentralizerFactor profile=1 :=
    (numeric_centralizer_factor_profile_invariant profile emptyNumericCycleProfile
      ((numeric_cycle_profile_weight_zero_inventory profile).mp zero)).trans rfl
  unfold electionOriginalDAssemblyCycleCoefficient
  rw [election_D_assembly_ENTIRE_zero_weight_original_count_ONE profile zero,centralizer]
  rfl

theorem election_D_assembly_ENTIRE_zero_weight_transitive_SOURCE_count_ZERO (profile : NumericCycleProfile)
    (zero : numericCycleProfileWeight profile=0) : electionOriginalNumericDTransitiveSourceCount profile=0 := by
  unfold electionOriginalNumericDTransitiveSourceCount NatPrefixSum
  rw [zero]
  rfl

/-- EVERY original exponent coefficient is the genuine full-state S-D
source Adams SUM, including the exact empty zero and ALL periods. -/
theorem election_D_assembly_ENTIRE_original_Adams_coefficient_IS_genuine_UNFUELLED_SOURCE_SUM (profile : NumericCycleProfile) :
    electionOriginalDAdamsContentCoefficient profile=
      ((finListing (numericCycleProfileWeight profile)).elements.map (fun length =>
        if NumericCycleProfileDivisible profile (length.val+1) then
          mkRat 1 (length.val+1)*mkRat (electionOriginalNumericSDSourceEvaluator
            (numericCycleProfileQuotient profile (length.val+1) (Nat.zero_lt_succ length.val)) : Int)
            (numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length.val+1) (Nat.zero_lt_succ length.val)))
        else 0)).sum := by
  by_cases zero : numericCycleProfileWeight profile=0
  · unfold electionOriginalDAdamsContentCoefficient
    rw [election_D_assembly_ENTIRE_zero_weight_transitive_SOURCE_count_ZERO profile zero,zero]
    exact Rat.zero_mkRat _
  · obtain ⟨anchor⟩ := numeric_cycle_profile_vertices_nonempty profile (Nat.pos_of_ne_zero zero)
    let vertices := numericCycleProfileVertexListing profile
    let permutation := numericCycleProfilePermutation profile
    have counted := election_D_assembly_ENTIRE_actual_transitive_D_count_IS_numeric_SOURCE vertices permutation profile
      (numeric_cycle_profile_permutation_inventory profile) anchor
    have source := election_D_phase_ENTIRE_WHOLE_original_transitive_D_SOURCE_coefficient_IS_ALL_period_ADAMS_SUM
      vertices (numericCycleProfileIndexListing profile) permutation (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) profile
      (numeric_cycle_profile_index_inventory profile) anchor
    have size : vertices.elements.length=numericCycleProfileWeight profile := numeric_cycle_profile_vertex_weight profile
    rw [size] at source
    exact (congrArg (fun n : Nat => mkRat (n : Int) (numericCycleCentralizerFactor profile)) counted.symm).trans source

/-- The independent COMPLETE finite dictionary covers EVERY genuine
source exponent coefficient. It is not the supplied eleven-scalar
producer; that exact implementation correspondence remains separate. -/
theorem election_D_assembly_ENTIRE_COMPLETE_genuine_Adams_dictionary_getter (bound : Nat)
    (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRMTNativeIndexComponent bound electionOriginalNumericDTransitiveSourceCount)
      (unrestrictedCycleProfileWord profile)=electionOriginalDAdamsContentCoefficient profile := by
  rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound electionOriginalNumericDTransitiveSourceCount
    election_D_assembly_ENTIRE_numeric_transitive_D_SOURCE_count_PROFILE_inventory_invariant profile,ite_eq_left within]
  rfl

theorem election_D_assembly_ENTIRE_COMPLETE_genuine_Adams_dictionary_POSITIVE (bound : Nat) :
    ElectionRationalCycleMinimumDegree 1 (electionRMTNativeIndexComponent bound electionOriginalNumericDTransitiveSourceCount) := by
  intro entry member
  have keep := List.mem_filter.mp member
  obtain ⟨word,present,same⟩ := List.mem_map.mp keep.1
  subst entry
  have valid := (election_rational_cycle_ENTIRE_complete_keys_support bound word).mp present
  have nonzero : electionRMTNativeIndexWordValue electionOriginalNumericDTransitiveSourceCount word≠0 :=
    (of_decide_eq_true keep.2).1
  have mass : word.sum≠0 := by
    intro zero
    apply nonzero
    unfold electionRMTNativeIndexWordValue
    rw [dite_eq_left valid.2.1,
      election_D_assembly_ENTIRE_zero_weight_transitive_SOURCE_count_ZERO
        (standaloneUnlabeledWordProfile word valid.2.1)
        ((standalone_unlabeled_word_profile_mass word valid.2.1).trans zero)]
    exact Rat.zero_mkRat _
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero mass)

theorem election_D_assembly_ENTIRE_original_EULER_solution_unique_below (bound : Nat)
    (candidate : NumericCycleProfile → Rat)
    (empty : ∀ profile,numericCycleProfileWeight profile=0 → candidate profile=1)
    (equation : ∀ profile,numericCycleProfileWeight profile ≤ bound →
      (numericCycleProfileWeight profile : Rat)*candidate profile=
        ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
          (numericCycleProfileWeight (numericCycleSelectedProfile profile selected) : Rat)*
            electionOriginalDAdamsContentCoefficient (numericCycleSelectedProfile profile selected)*
            candidate (numericCycleRemainderProfile profile selected))).sum) :
    ∀ profile,numericCycleProfileWeight profile ≤ bound →
      candidate profile=electionOriginalDAssemblyCycleCoefficient profile := by
  have all : ∀ n,∀ profile,numericCycleProfileWeight profile=n → numericCycleProfileWeight profile ≤ bound →
      candidate profile=electionOriginalDAssemblyCycleCoefficient profile := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro profile size bounded
      by_cases zero : numericCycleProfileWeight profile=0
      · exact (empty profile zero).trans (election_D_assembly_ENTIRE_zero_weight_original_coefficient_ONE profile zero).symm
      · have terms : ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
            (numericCycleProfileWeight (numericCycleSelectedProfile profile selected) : Rat)*
              electionOriginalDAdamsContentCoefficient (numericCycleSelectedProfile profile selected)*
              candidate (numericCycleRemainderProfile profile selected))).sum=
          ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
            (numericCycleProfileWeight (numericCycleSelectedProfile profile selected) : Rat)*
              electionOriginalDAdamsContentCoefficient (numericCycleSelectedProfile profile selected)*
              electionOriginalDAssemblyCycleCoefficient (numericCycleRemainderProfile profile selected))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro selected _
          by_cases selectedZero : numericCycleProfileWeight (numericCycleSelectedProfile profile selected)=0
          · rw [selectedZero]
            change (0 : Rat)*_*_=(0 : Rat)*_*_
            simp only [Rat.zero_mul]
          · have split := numeric_selection_profile_weight_split profile selected
            have smaller : numericCycleProfileWeight (numericCycleRemainderProfile profile selected)<n := by omega
            rw [ih (numericCycleProfileWeight (numericCycleRemainderProfile profile selected)) smaller
              (numericCycleRemainderProfile profile selected) rfl (by omega)]
        have same := (equation profile bounded).trans (terms.trans
          (election_D_assembly_ENTIRE_original_normalized_EULER_recursion profile).symm)
        have scaled := congrArg (fun value : Rat => mkRat 1 (numericCycleProfileWeight profile)*value) same
        have positive : 0<numericCycleProfileWeight profile := Nat.pos_of_ne_zero zero
        rw [←Rat.mul_assoc,rational_reciprocal_nat_cancel _ positive,Rat.one_mul,
          ←Rat.mul_assoc,rational_reciprocal_nat_cancel _ positive,Rat.one_mul] at scaled
        exact scaled
  exact fun profile bounded => all (numericCycleProfileWeight profile) profile rfl bounded

/-- The WHOLE original physical D assembly has the coefficient of the
actual literal sparse exp0 of its COMPLETE genuine unfuelled S-D Adams
content, for EVERY global N and EVERY profile of weight at most N.
All physical inverses, whole-graph phase counts, actual centralizers,
Euler/base equations and positive support are discharged; no assembly
or exponential grammar is supplied as a premise. The supplied eleven-
scalar MD producer/cache join is a separate still-required clause. -/
theorem election_D_assembly_ENTIRE_original_WHOLE_count_IS_literal_exp0_COMPLETE_genuine_SOURCE_Adams_content
    (bound : Nat) (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet
        (electionRationalCycleExp0 bound (electionRMTNativeIndexComponent bound electionOriginalNumericDTransitiveSourceCount))
        (unrestrictedCycleProfileWord profile)=electionOriginalDAssemblyCycleCoefficient profile := by
  apply election_D_assembly_ENTIRE_original_EULER_solution_unique_below bound
    (fun state => electionRationalCycleGet
      (electionRationalCycleExp0 bound (electionRMTNativeIndexComponent bound electionOriginalNumericDTransitiveSourceCount))
      (unrestrictedCycleProfileWord state))
  · intro state zero
    have empty := election_cycle_word_ENTIRE_positive_zero_mass_empty (unrestrictedCycleProfileWord state)
      (unrestricted_profile_word_positive state) ((unrestricted_profile_word_weight state).trans zero)
    rw [empty,election_rational_cycle_ENTIRE_literal_exp0_SET_constant_get bound _
      (election_D_assembly_ENTIRE_COMPLETE_genuine_Adams_dictionary_POSITIVE bound)]
  · intro state bounded
    refine (election_rational_cycle_ENTIRE_exp0_FULL_cycle_inventory_EULER bound
      (electionRMTNativeIndexComponent bound electionOriginalNumericDTransitiveSourceCount)
      (election_rmt_sparse_ENTIRE_native_component_ordered bound electionOriginalNumericDTransitiveSourceCount)
      (election_rmt_sparse_ENTIRE_native_component_unique bound electionOriginalNumericDTransitiveSourceCount)
      (election_D_assembly_ENTIRE_COMPLETE_genuine_Adams_dictionary_POSITIVE bound) state bounded).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    rw [election_D_assembly_ENTIRE_COMPLETE_genuine_Adams_dictionary_getter bound _
      (Nat.le_trans (numeric_selected_profile_weight_le state selected) bounded)]
  · exact within

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionOriginalSDSourceWordCoefficient (word : List Nat) : Rat :=
  electionRMTNativeIndexWordValue electionOriginalNumericSDSourceEvaluator word

theorem election_D_MSET_ENTIRE_genuine_S_D_WORD_coefficient_IS_profile_SOURCE (profile : NumericCycleProfile) :
    electionOriginalSDSourceWordCoefficient (unrestrictedCycleProfileWord profile)=
      mkRat (electionOriginalNumericSDSourceEvaluator profile : Int) (numericCycleCentralizerFactor profile) := by
  unfold electionOriginalSDSourceWordCoefficient electionRMTNativeIndexWordValue
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  have same : (standaloneUnlabeledWordProfile (unrestrictedCycleProfileWord profile) (unrestricted_profile_word_positive profile)).multiplicity=profile.multiplicity := by
    funext length
    exact unrestricted_profile_word_multiplicity profile length
  rw [election_D_phase_ENTIRE_genuine_S_D_SOURCE_getter_PROFILE_inventory_invariant _ _ same,
    numeric_centralizer_factor_profile_invariant _ _ same]

theorem election_D_MSET_ENTIRE_genuine_S_D_EMPTY_WORD_coefficient_ZERO : electionOriginalSDSourceWordCoefficient []=0 := by
  have positive : ∀ length,length ∈ ([] : List Nat)→0<length := by intro length absent;cases absent
  unfold electionOriginalSDSourceWordCoefficient electionRMTNativeIndexWordValue
  rw [dite_eq_left positive,election_D_return_ENTIRE_genuine_UNFUELLED_S_D_SOURCE_EMPTY_profile_ZERO
    (standaloneUnlabeledWordProfile [] positive) (standalone_unlabeled_word_profile_mass [] positive)]
  exact Rat.zero_mkRat _

noncomputable def electionDAdamsSourceTerm (bound period : Nat) (word : List Nat) : Rat :=
  if word.sum≤bound ∧ (∀ length,length ∈ word→period∣length) then
    mkRat 1 period*electionOriginalSDSourceWordCoefficient (standaloneUnlabeledQuotientWord period word) else 0

noncomputable def electionDAdamsOrbitCoefficient (profile : NumericCycleProfile) (length : Nat) : Rat :=
  if NumericCycleProfileDivisible profile (length+1) then
    mkRat 1 (length+1)*mkRat (electionOriginalNumericSDSourceEvaluator
      (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) : Int)
      (numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length))) else 0

noncomputable def electionDLiteralAdamsContentAt (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  RatPrefixSum bound (fun length => electionDAdamsSourceTerm bound (length+1) (unrestrictedCycleProfileWord profile))

/-- The genuine primitive operand dictionary has exact coefficients at
EVERY positive sorted source tuple; it is independent of the assembly. -/
theorem election_D_MSET_ENTIRE_genuine_S_D_operand_FULL_word_getter (bound : Nat) (word : List Nat)
    (positive : ∀ length,length ∈ word→0<length) (ordered : word.Pairwise (·≤·)) (within : word.sum≤bound) :
    electionRationalCycleGet (electionRMTNativeIndexComponent bound electionOriginalNumericSDSourceEvaluator) word=
      electionOriginalSDSourceWordCoefficient word := by
  have member := (election_rational_cycle_ENTIRE_complete_keys_support bound word).mpr ⟨within,positive,ordered⟩
  unfold electionRMTNativeIndexComponent
  rw [election_rational_cycle_ENTIRE_clean_get _ _
    (election_rmt_sparse_ENTIRE_native_component_RAW_unique bound electionOriginalNumericSDSourceEvaluator),
    ite_eq_left within,election_rational_cycle_ENTIRE_complete_values_get _ _ _ member]
  rfl

theorem election_D_MSET_ENTIRE_genuine_S_D_operand_POSITIVE (bound : Nat) :
    ElectionRationalCycleMinimumDegree 1 (electionRMTNativeIndexComponent bound electionOriginalNumericSDSourceEvaluator) := by
  intro entry member
  have keep := List.mem_filter.mp member
  obtain ⟨word,present,same⟩ := List.mem_map.mp keep.1
  subst entry
  have valid := (election_rational_cycle_ENTIRE_complete_keys_support bound word).mp present
  have nonzero : electionRMTNativeIndexWordValue electionOriginalNumericSDSourceEvaluator word≠0 :=
    (of_decide_eq_true keep.2).1
  have mass : word.sum≠0 := by
    intro zero
    have empty := election_cycle_word_ENTIRE_positive_zero_mass_empty word valid.2.1 zero
    subst word
    exact nonzero election_D_MSET_ENTIRE_genuine_S_D_EMPTY_WORD_coefficient_ZERO
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero mass)

theorem election_D_MSET_ENTIRE_literal_source_Adams_term (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile ≤ bound) (length : Nat) :
    electionDAdamsSourceTerm bound (length+1) (unrestrictedCycleProfileWord profile)=
      electionDAdamsOrbitCoefficient profile length := by
  classical
  have weight : (unrestrictedCycleProfileWord profile).sum ≤ bound := by
    rw [unrestricted_profile_word_weight]
    exact bounded
  have compatibility : (∀ size,size ∈ unrestrictedCycleProfileWord profile → length+1 ∣ size) ↔
      NumericCycleProfileDivisible profile (length+1) := by
    constructor
    · intro divides size occupied
      apply divides size.val
      exact List.count_pos_iff.mp (by rw [unrestricted_profile_word_multiplicity]; exact occupied)
    · exact standalone_unlabeled_profile_word_divisible profile (length+1)
  unfold electionDAdamsSourceTerm electionDAdamsOrbitCoefficient
  by_cases divides : NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left ⟨weight,compatibility.mpr divides⟩,ite_eq_left divides,
      standalone_unlabeled_quotient_word_native profile (length+1) (Nat.zero_lt_succ length) divides,
      election_D_MSET_ENTIRE_genuine_S_D_WORD_coefficient_IS_profile_SOURCE]
  · rw [ite_eq_right (fun fits => divides (compatibility.mp fits.2)),ite_eq_right divides]


theorem election_D_MSET_ENTIRE_source_Adams_period_above_degree_ZERO (bound period : Nat) (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (above : word.sum<period) :
    electionDAdamsSourceTerm bound period word=0 := by
  classical
  cases word with
  | nil =>
    unfold electionDAdamsSourceTerm standaloneUnlabeledQuotientWord
    rw [ite_eq_left ⟨Nat.zero_le bound,by intro length member; cases member⟩]
    have empty : sortedMassList (([] : List Nat).map (fun length => length/period))=[] := by
      apply List.length_eq_zero_iff.mp
      exact sorted_mass_list_length _
    rw [empty]
    change mkRat 1 period*electionOriginalSDSourceWordCoefficient []=0
    rw [election_D_MSET_ENTIRE_genuine_S_D_EMPTY_WORD_coefficient_ZERO,Rat.mul_zero]
  | cons head tail =>
    have impossible : ¬ ((head::tail).sum ≤ bound ∧ ∀ length,length ∈ head::tail → period ∣ length) := by
      intro fits
      have lower : period ≤ head := Nat.le_of_dvd (positive head List.mem_cons_self) (fits.2 head List.mem_cons_self)
      exact Nat.not_le_of_lt above (Nat.le_trans lower (nat_member_le_list_sum List.mem_cons_self))
    unfold electionDAdamsSourceTerm
    rw [ite_eq_right impossible]

theorem election_D_MSET_ENTIRE_source_Adams_bound_congr (first second period : Nat) (word : List Nat)
    (left : word.sum ≤ first) (right : word.sum ≤ second) :
    electionDAdamsSourceTerm first period word=electionDAdamsSourceTerm second period word := by
  classical
  unfold electionDAdamsSourceTerm
  by_cases fits : ∀ length,length ∈ word → period ∣ length
  · rw [ite_eq_left ⟨left,fits⟩,ite_eq_left ⟨right,fits⟩]
  · rw [ite_eq_right (fun valid => fits valid.2),ite_eq_right (fun valid => fits valid.2)]


theorem election_D_MSET_ENTIRE_literal_Adams_content_ALL_bounds (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile ≤ bound) :
    electionDLiteralAdamsContentAt bound profile=electionOriginalDAdamsContentCoefficient profile := by
  let word := unrestrictedCycleProfileWord profile
  have weight : word.sum=numericCycleProfileWeight profile := unrestricted_profile_word_weight profile
  have left : word.sum ≤ bound := by rw [weight]; exact bounded
  have truncated := rat_prefix_sum_truncate (fun length => electionDAdamsSourceTerm bound (length+1) word)
    (numericCycleProfileWeight profile) bound bounded (by
      intro length lower _
      exact election_D_MSET_ENTIRE_source_Adams_period_above_degree_ZERO bound (length+1) word
        (unrestricted_profile_word_positive profile) (by rw [weight]; omega))
  refine truncated.trans ?_
  have coefficients := rat_prefix_sum_congr (numericCycleProfileWeight profile)
    (fun length => electionDAdamsSourceTerm bound (length+1) word)
    (fun length => electionDAdamsOrbitCoefficient profile length)
    (fun length _ => election_D_MSET_ENTIRE_literal_source_Adams_term bound profile bounded length)
  exact coefficients.trans (election_D_assembly_ENTIRE_original_Adams_coefficient_IS_genuine_UNFUELLED_SOURCE_SUM profile).symm

theorem election_D_MSET_ENTIRE_scaled_Adams_genuine_S_D_getter (bound : Nat)
    (table : ElectionRationalCycleTable) (unique : electionRationalCycleUnique table)
    (model : ∀ word,(∀ length,length ∈ word → 0<length) → word.Pairwise (· ≤ ·) → word.sum ≤ bound →
      electionRationalCycleGet table word=electionOriginalSDSourceWordCoefficient word)
    (period : Nat) (periodPositive : 0<period) (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·)) :
    electionRationalCycleGet
      (electionRationalCycleScale bound (electionRationalCycleAdams bound table period) (mkRat 1 period)) word=
        electionDAdamsSourceTerm bound period word := by
  classical
  rw [election_rational_cycle_ENTIRE_scale_get bound _ _
    (election_rational_cycle_ENTIRE_Adams_unique bound table unique period periodPositive),
    election_rational_cycle_ENTIRE_Adams_FULL_get bound table unique period periodPositive word ordered]
  unfold electionDAdamsSourceTerm
  by_cases bounded : word.sum ≤ bound
  · rw [ite_eq_left bounded]
    by_cases divides : ∀ length,length ∈ word → period ∣ length
    · rw [ite_eq_left ⟨bounded,divides⟩,ite_eq_left ⟨bounded,divides⟩]
      have input := election_cycle_word_ENTIRE_divided_positive_bounded bound period periodPositive word
        positive ordered bounded divides
      rw [model _ input.1 (sorted_mass_list_ordered _) input.2]
    · have excluded : ¬(word.sum ≤ bound ∧ (∀ length,length ∈ word → period ∣ length)) := fun valid => divides valid.2
      rw [ite_eq_right excluded,ite_eq_right excluded,Rat.mul_zero]
  · have excluded : ¬(word.sum ≤ bound ∧ (∀ length,length ∈ word → period ∣ length)) := fun valid => bounded valid.1
    rw [ite_eq_right bounded,ite_eq_right excluded]


theorem election_D_MSET_ENTIRE_literal_exponent_genuine_S_D_getter (bound : Nat)
    (content : ElectionRationalCycleTable) (unique : electionRationalCycleUnique content)
    (model : ∀ word,(∀ length,length ∈ word → 0<length) → word.Pairwise (· ≤ ·) → word.sum ≤ bound →
      electionRationalCycleGet content word=electionOriginalSDSourceWordCoefficient word)
    (steps : Nat) (word : List Nat) (positive : ∀ length,length ∈ word → 0<length)
    (ordered : word.Pairwise (· ≤ ·)) :
    electionRationalCycleGet (electionRationalCycleMsetExponentState bound content steps) word=
      if word.sum ≤ bound then RatPrefixSum steps (fun index => electionDAdamsSourceTerm bound (index+1) word) else 0 := by
  induction steps with
  | zero => simp [electionRationalCycleMsetExponentState,electionRationalCycleGet,RatPrefixSum]
  | succ steps ih =>
    have allUnique : ∀ table,table ∈
        [electionRationalCycleMsetExponentState bound content steps,
          electionRationalCycleScale bound (electionRationalCycleAdams bound content (steps+1)) (mkRat 1 (steps+1))] →
        electionRationalCycleUnique table := by
      intro table member
      rcases List.mem_cons.mp member with same | later
      · subst table
        exact election_rational_cycle_ENTIRE_mset_exponent_unique _ _ _
      · have same := List.mem_singleton.mp later
        subst table
        exact election_rational_cycle_ENTIRE_scale_unique _ _ _
          (election_rational_cycle_ENTIRE_Adams_unique bound content unique (steps+1) (Nat.zero_lt_succ steps))
    rw [electionRationalCycleMsetExponentState,election_rational_cycle_ENTIRE_add_get bound _ allUnique]
    by_cases bounded : word.sum ≤ bound
    · rw [ite_eq_left bounded,ite_eq_left bounded]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
      rw [ih,ite_eq_left bounded,
        election_D_MSET_ENTIRE_scaled_Adams_genuine_S_D_getter bound content unique model (steps+1)
          (Nat.zero_lt_succ steps) word positive ordered,rat_prefix_sum_succ]
    · rw [ite_eq_right bounded,ite_eq_right bounded]


/-- WHOLE original D assemblies are evaluated by the actual literal
adams/1-k/exp0 MSET operator with the genuine original unfuelled S-D
operand, for EVERY cutoff/profile. The primitive graph domain, ALL
physical phase allocations and centralizers are retained. The later
supplied eleven-scalar recursive caller/cache join remains open. -/
theorem election_D_MSET_ENTIRE_original_WHOLE_assembly_literal_MSET_genuine_UNFUELLED_S_D
    (bound : Nat) (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet
        (electionRationalCycleMset bound (electionRMTNativeIndexComponent bound electionOriginalNumericSDSourceEvaluator))
        (unrestrictedCycleProfileWord profile)=electionOriginalDAssemblyCycleCoefficient profile := by
  apply election_D_assembly_ENTIRE_original_EULER_solution_unique_below bound
    (fun state => electionRationalCycleGet
      (electionRationalCycleMset bound (electionRMTNativeIndexComponent bound electionOriginalNumericSDSourceEvaluator))
      (unrestrictedCycleProfileWord state))
  · intro state zero
    have empty := election_cycle_word_ENTIRE_positive_zero_mass_empty (unrestrictedCycleProfileWord state)
      (unrestricted_profile_word_positive state) ((unrestricted_profile_word_weight state).trans zero)
    change electionRationalCycleGet (electionRationalCycleExp0 bound _) _=1
    rw [empty,election_rational_cycle_ENTIRE_literal_exp0_SET_constant_get bound _
      (election_rational_cycle_ENTIRE_mset_exponent_positive bound _ (election_D_MSET_ENTIRE_genuine_S_D_operand_POSITIVE bound) bound)]
  · intro state bounded
    refine (election_rational_cycle_ENTIRE_exp0_FULL_cycle_inventory_EULER bound
      (electionRationalCycleMsetExponentState bound (electionRMTNativeIndexComponent bound electionOriginalNumericSDSourceEvaluator) bound)
      (election_rational_cycle_ENTIRE_mset_exponent_ordered bound _
        (election_rmt_sparse_ENTIRE_native_component_ordered bound electionOriginalNumericSDSourceEvaluator) bound)
      (election_rational_cycle_ENTIRE_mset_exponent_unique bound _ bound)
      (election_rational_cycle_ENTIRE_mset_exponent_positive bound _ (election_D_MSET_ENTIRE_genuine_S_D_operand_POSITIVE bound) bound)
      state bounded).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have selectedBound := Nat.le_trans (numeric_selected_profile_weight_le state selected) bounded
    have content := election_D_MSET_ENTIRE_literal_exponent_genuine_S_D_getter bound
      (electionRMTNativeIndexComponent bound electionOriginalNumericSDSourceEvaluator)
      (election_rmt_sparse_ENTIRE_native_component_unique bound electionOriginalNumericSDSourceEvaluator)
      (election_D_MSET_ENTIRE_genuine_S_D_operand_FULL_word_getter bound) bound
      (unrestrictedCycleProfileWord (numericCycleSelectedProfile state selected))
      (unrestricted_profile_word_positive _) (ggf_profile_word_ordered _)
    rw [ite_eq_left (show (unrestrictedCycleProfileWord (numericCycleSelectedProfile state selected)).sum≤bound by
      rw [unrestricted_profile_word_weight];exact selectedBound)] at content
    have model := content.trans (election_D_MSET_ENTIRE_literal_Adams_content_ALL_bounds bound _ selectedBound)
    rw [model]
    rfl
  · exact within

/-- The SAME literal MSET getter counts EVERY original physical D
assembly after normalization by its ACTUAL complete centralizer. -/
theorem election_D_MSET_ENTIRE_ALL_original_PHYSICAL_assemblies_SAME_literal_genuine_SOURCE_getter {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat) (within : vertices.elements.length≤bound) :
    mkRat ((electionOriginalParallelPhysicalDAssemblyListing vertices permutation).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))=
      electionRationalCycleGet
        (electionRationalCycleMset bound (electionRMTNativeIndexComponent bound electionOriginalNumericSDSourceEvaluator))
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_parallel_numeric_D_ENTIRE_original_physical_FULL_D_ASSEMBLY_count_IS_actual_numeric_PROFILE vertices permutation]
  exact (election_D_MSET_ENTIRE_original_WHOLE_assembly_literal_MSET_genuine_UNFUELLED_S_D bound _
    (by rw [actual_permutation_numeric_profile_weight];exact within)).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual S graph domain derives the literal TRUE series query.
EVERY original residual therefore has its precise native classifier
fibre, with all original promotion/survival queries retained. -/
theorem election_S_residual_source_ENTIRE_ALL_actual_S_GRAPH_original_RESIDUAL_IFF_native_CLASSIFIER {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (graph : ElectionSPActualSeriesFixedGraph labels false)
    (residual : ElectionOriginalElevenResidual) :
    electionOriginalElevenNativeClassify (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)) true=some residual ↔
      ElectionOriginalElevenGraphResidual graph.val.val residual := by
  have series : electionOriginalElevenGraphSeriesBit graph.val.val=true :=
    decide_eq_true (election_sp_branch_ENTIRE_actual_branch_has_separator vertices graph.val.val graph.val.property)
  have actual := election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate vertices graph.val.val residual
  rw [series] at actual
  exact actual

abbrev ElectionOriginalSResidualNativeCode (residual : ElectionOriginalElevenResidual) :=
  {state : ElectionOriginalBlockFiniteState // electionOriginalElevenNativeClassify state true=some residual}

noncomputable def electionOriginalSResidualNativeCodeListing (residual : ElectionOriginalElevenResidual) :
    FiniteListing (ElectionOriginalSResidualNativeCode residual) :=
  subtypeListing electionOriginalBlockFiniteStateListing _

/-- BOTH ENTIRE original fixed S-residual GRAPH/FULL native code and
actual graph-fibre inverses, for EVERY one of the eleven original
residuals. Actual graph fixedness and all original domain clauses stay
in the fibres; native fixedness never replaces object fixedness. -/
noncomputable def electionOriginalFixedSResidualGraphNativeFiberLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (residual : ElectionOriginalElevenResidual) :
    LabelIso (ElectionOriginalFixedSeriesResidualGraph labels residual)
      (Sigma (fun code : ElectionOriginalSResidualNativeCode residual =>
        {graph : ElectionSPActualSeriesFixedGraph labels false //
          electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)=code.val})) where
  forward graph := ⟨⟨electionOriginalBlockFiniteCode graph.val.val.val (Sum.inl 0) (Sum.inl 1),
    (election_S_residual_source_ENTIRE_ALL_actual_S_GRAPH_original_RESIDUAL_IFF_native_CLASSIFIER vertices labels graph.val residual).mpr graph.property⟩,
    ⟨graph.val,rfl⟩⟩
  backward data := ⟨data.snd.val,
    (election_S_residual_source_ENTIRE_ALL_actual_S_GRAPH_original_RESIDUAL_IFF_native_CLASSIFIER vertices labels data.snd.val residual).mp
      ((congrArg (fun state => electionOriginalElevenNativeClassify state true) data.snd.property).trans data.fst.property)⟩
  left_inverse _ := rfl
  right_inverse data := by
    rcases data with ⟨⟨code,tag⟩,⟨graph,same⟩⟩
    cases same
    rfl

theorem election_S_residual_source_ENTIRE_ALL_original_FIXED_S_GRAPH_counts_EQUAL_ALL_full_NATIVE_S_fibres {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (residual : ElectionOriginalElevenResidual) :
    (electionOriginalFixedSeriesResidualGraphListing vertices labels residual).elements.length=
      ((electionOriginalSResidualNativeCodeListing residual).elements.map (fun code =>
        electionSPActualSeriesNativeCount vertices labels false code.val)).sum := by
  let codes := electionOriginalSResidualNativeCodeListing residual
  let fibers := fun code : ElectionOriginalSResidualNativeCode residual => subtypeListing (electionSPActualSeriesFixedGraphListing vertices labels false)
    (fun graph => electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)=code.val)
  let iso := electionOriginalFixedSResidualGraphNativeFiberLabels vertices labels residual
  have counted := cardinality_bijection ⟨electionOriginalFixedSeriesResidualGraphListing vertices labels residual⟩
    ⟨sigmaListing codes fibers⟩ iso.forward iso.backward iso.left_inverse iso.right_inverse
  have summed := cardinality_sigma codes (fun code => ⟨fibers code⟩) ⟨sigmaListing codes fibers⟩
  exact (cardinality_from_listing ⟨electionOriginalFixedSeriesResidualGraphListing vertices labels residual⟩
    (electionOriginalFixedSeriesResidualGraphListing vertices labels residual)).symm.trans (counted.trans summed)

/-- Genuine original S-residual source getter: sum over ALL full
native-state fibres of the protected UNFUELLED S evaluator. It is not
defined by the eleven-scalar recursive producer or its cache. -/
noncomputable def electionOriginalNumericSResidualSourceEvaluator
    (residual : ElectionOriginalElevenResidual) (profile : NumericCycleProfile) : Nat :=
  ((electionOriginalSResidualNativeCodeListing residual).elements.map
    (fun code => electionSPNumericSeriesEvaluator profile false code.val)).sum

theorem election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (residual : ElectionOriginalElevenResidual) :
    (electionOriginalFixedSeriesResidualGraphListing vertices labels residual).elements.length=
      electionOriginalNumericSResidualSourceEvaluator residual (actualPermutationNumericProfile vertices labels) := by
  refine (election_S_residual_source_ENTIRE_ALL_original_FIXED_S_GRAPH_counts_EQUAL_ALL_full_NATIVE_S_fibres vertices labels residual).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  exact election_sp_unfuelled_ENTIRE_original_physical_S_count vertices labels false code.val

theorem election_S_residual_source_ENTIRE_ALL_PROFILE_original_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE
    (residual : ElectionOriginalElevenResidual) (profile : NumericCycleProfile) :
    (electionOriginalFixedSeriesResidualGraphListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) residual).elements.length=
      electionOriginalNumericSResidualSourceEvaluator residual profile := by
  refine (election_S_residual_source_ENTIRE_ALL_original_FIXED_S_GRAPH_counts_EQUAL_ALL_full_NATIVE_S_fibres
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) residual).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  exact (election_sp_unfuelled_ENTIRE_BOTH_pole_S_evaluator_IS_actual_count profile false code.val).symm

theorem election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant
    (residual : ElectionOriginalElevenResidual) (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionOriginalNumericSResidualSourceEvaluator residual first=electionOriginalNumericSResidualSourceEvaluator residual second := by
  unfold electionOriginalNumericSResidualSourceEvaluator
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  let source := numericCycleProfileVertexListing first
  let permutation := numericCycleProfilePermutation first
  let inventory := (numeric_cycle_profile_permutation_inventory first).trans same
  have actual := election_sp_numeric_series_ENTIRE_actual_GRAPH_native_count_CONJUGACY source
    (numericCycleProfileVertexListing second) permutation (numericCycleProfilePermutation second)
    (numericCycleProfileSourceLabels source permutation second inventory)
    (numeric_cycle_profile_source_labels_commutes source permutation second inventory) false code.val
  exact (election_sp_unfuelled_ENTIRE_BOTH_pole_S_evaluator_IS_actual_count first false code.val).trans
    (actual.trans (election_sp_unfuelled_ENTIRE_BOTH_pole_S_evaluator_IS_actual_count second false code.val).symm)

/-- Exact A0 source operand: THREE original residuals, with their
genuine unfuelled evaluator/whole original S-A GRAPH count join. -/
theorem election_S_residual_source_ENTIRE_original_WHOLE_S_A_count_IS_literal_THREE_genuine_SOURCE_getters
    (profile : NumericCycleProfile) :
    electionOriginalNumericSAGraphCount profile=
      electionOriginalNumericSResidualSourceEvaluator .ras0 profile+
      electionOriginalNumericSResidualSourceEvaluator .ras1 profile+
      electionOriginalNumericSResidualSourceEvaluator .ra1 profile := by
  rw [election_parallel_numeric_A0_ENTIRE_actual_PROFILE_S_A_count_IS_THREE_original_S_residual_counts,
    election_S_residual_source_ENTIRE_ALL_PROFILE_original_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE,
    election_S_residual_source_ENTIRE_ALL_PROFILE_original_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE,
    election_S_residual_source_ENTIRE_ALL_PROFILE_original_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE]

/-- The D operand of the literal MSET and the original eleven-class
S-D source port count the SAME actual graph population at EVERY profile. -/
theorem election_S_residual_source_ENTIRE_original_S_D_port_IS_same_genuine_MSET_operand (profile : NumericCycleProfile) :
    electionOriginalNumericSResidualSourceEvaluator .d profile=electionOriginalNumericSDSourceEvaluator profile :=
  (election_S_residual_source_ENTIRE_ALL_PROFILE_original_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE .d profile).symm.trans
    (election_D_return_ENTIRE_every_PROFILE_S_D_SOURCE_getter_IS_actual_original_GRAPH_count profile).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionOriginalSACycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionOriginalNumericSAGraphCount profile : Int) (numericCycleCentralizerFactor profile)

/-- Literal THREE-component A0 addition with the exact original
residual ports, each obtained from its genuine full-state S source. -/
noncomputable def electionOriginalA0ScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [
    electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .ras0),
    electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .ras1),
    electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .ra1)]

theorem election_P_A_scalar_ENTIRE_literal_A0_source_ALL_original_S_A_coefficient (bound : Nat)
    (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionOriginalA0ScalarSourceIndex bound) (unrestrictedCycleProfileWord profile)=
      electionOriginalSACycleCoefficient profile := by
  have unique : ∀ table,table∈[
      electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .ras0),
      electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .ras1),
      electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .ra1)]→electionRationalCycleUnique table := by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> exact election_rmt_sparse_ENTIRE_native_component_unique bound _
  unfold electionOriginalA0ScalarSourceIndex
  rw [election_rational_cycle_ENTIRE_add_get _ _ unique,unrestricted_profile_word_weight,ite_eq_left within]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter _ _
      (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .ras0),
    election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter _ _
      (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .ras1),
    election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter _ _
      (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .ra1)]
  simp only [ite_eq_left within]
  unfold electionOriginalSACycleCoefficient
  rw [election_S_residual_source_ENTIRE_original_WHOLE_S_A_count_IS_literal_THREE_genuine_SOURCE_getters]
  rw [Int.natCast_add,Int.natCast_add,
    mk_rat_common_den_add _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)),
    mk_rat_common_den_add _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  exact (Rat.add_assoc _ _ _).symm

theorem election_P_A_scalar_ENTIRE_literal_A0_source_ORDERED (bound : Nat) :
    ElectionRationalCycleOrdered (electionOriginalA0ScalarSourceIndex bound) := by
  apply election_rational_cycle_ENTIRE_add_ordered
  intro table member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> exact election_rmt_sparse_ENTIRE_native_component_ordered bound _

theorem election_P_A_scalar_ENTIRE_literal_A0_source_UNIQUE (bound : Nat) :
    electionRationalCycleUnique (electionOriginalA0ScalarSourceIndex bound) :=
  election_rational_cycle_ENTIRE_add_unique bound _

/-- The D operand is the precise original eleven-class S-D port;
its equality with the protected whole-return operand was proved on
actual graphs, rather than imposed as an alphabet assumption. -/
noncomputable def electionOriginalMDScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMset bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d))

theorem election_P_A_scalar_ENTIRE_literal_MD_source_ALL_original_D_ASSEMBLY_coefficient (bound : Nat)
    (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionOriginalMDScalarSourceIndex bound) (unrestrictedCycleProfileWord profile)=
      electionOriginalDAssemblyCycleCoefficient profile := by
  have same : electionOriginalNumericSResidualSourceEvaluator .d=electionOriginalNumericSDSourceEvaluator :=
    funext election_S_residual_source_ENTIRE_original_S_D_port_IS_same_genuine_MSET_operand
  unfold electionOriginalMDScalarSourceIndex
  rw [same]
  exact election_D_MSET_ENTIRE_original_WHOLE_assembly_literal_MSET_genuine_UNFUELLED_S_D bound profile within

theorem election_P_A_scalar_ENTIRE_literal_MD_source_ORDERED (bound : Nat) :
    ElectionRationalCycleOrdered (electionOriginalMDScalarSourceIndex bound) :=
  election_rational_cycle_ENTIRE_exp0_ordered bound _ bound

theorem election_P_A_scalar_ENTIRE_literal_MD_source_UNIQUE (bound : Nat) :
    electionRationalCycleUnique (electionOriginalMDScalarSourceIndex bound) :=
  election_rational_cycle_ENTIRE_literal_exp0_unique bound _

/-- ALL original physical support multiplicities cancel exactly
against their ACTUAL complete centralizers, yielding the full genuine
S-A times D-assembly Cauchy coefficient. No product grammar is assumed. -/
theorem election_P_A_scalar_ENTIRE_actual_SUPPORT_GRAPH_count_normalized_IS_FULL_Cauchy (profile : NumericCycleProfile) :
    mkRat (electionOriginalNumericSASetDSupportConvolution profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionOriginalSACycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionOriginalDAssemblyCycleCoefficient (numericCycleRemainderProfile profile selected))).sum := by
  unfold electionOriginalNumericSASetDSupportConvolution
  rw [←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have cell := election_full_profile_ENTIRE_binomial_centralizer_integer_cell profile selected
    (electionOriginalNumericSAGraphCount (numericCycleSelectedProfile profile selected) : Int)
    (electionOriginalNumericDAssemblyCount (numericCycleRemainderProfile profile selected) : Int)
  rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
  simpa only [electionRMTSupportCycleBinomial,electionOriginalNumericSAAssemblyPairWeight,
    Int.natCast_mul,Int.mul_assoc,electionOriginalSACycleCoefficient,electionOriginalDAssemblyCycleCoefficient] using cell

/-- The ACTUAL literal A0*MD product is the entire original physical
support graph census, for EVERY cutoff and profile, using the THREE
original S-A source operands and the original S-D MSET operand. -/
theorem election_P_A_scalar_ENTIRE_literal_A0_times_MD_IS_ENTIRE_original_SUPPORT_GRAPH_count (bound : Nat)
    (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleMul bound (electionOriginalA0ScalarSourceIndex bound)
      (electionOriginalMDScalarSourceIndex bound)) (unrestrictedCycleProfileWord profile)=
        mkRat (electionOriginalNumericSASetDSupportConvolution profile : Int) (numericCycleCentralizerFactor profile) := by
  rw [election_rational_cycle_ENTIRE_mul_FULL_cycle_inventory_get bound _ _
    (election_P_A_scalar_ENTIRE_literal_A0_source_ORDERED bound) (election_P_A_scalar_ENTIRE_literal_MD_source_ORDERED bound)
    (election_P_A_scalar_ENTIRE_literal_A0_source_UNIQUE bound) (election_P_A_scalar_ENTIRE_literal_MD_source_UNIQUE bound) profile within]
  have terms := congrArg List.sum (List.map_congr_left (l := (numericCycleVectorArithmeticListing profile).elements)
    (fun selected _ => (congrArg (fun a => a*electionRationalCycleGet (electionOriginalMDScalarSourceIndex bound)
      (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)))
      (election_P_A_scalar_ENTIRE_literal_A0_source_ALL_original_S_A_coefficient bound _
        (Nat.le_trans (numeric_selected_profile_weight_le profile selected) within))).trans
      (congrArg (fun d => electionOriginalSACycleCoefficient (numericCycleSelectedProfile profile selected)*d)
        (election_P_A_scalar_ENTIRE_literal_MD_source_ALL_original_D_ASSEMBLY_coefficient bound _
          (Nat.le_trans (numeric_remainder_profile_weight_le profile selected) within)))))
  have listing := weighted_sum_relabel_rational (numericCycleVectorArithmeticListing profile) (numericCycleSelectionVectorListing profile)
    (LabelIso.identity (NumericCycleSelectionVector profile))
    (fun selected => electionOriginalSACycleCoefficient (numericCycleSelectedProfile profile selected)*
      electionOriginalDAssemblyCycleCoefficient (numericCycleRemainderProfile profile selected))
    (fun selected => electionOriginalSACycleCoefficient (numericCycleSelectedProfile profile selected)*
      electionOriginalDAssemblyCycleCoefficient (numericCycleRemainderProfile profile selected)) (fun _ => rfl)
  exact terms.trans (listing.trans (election_P_A_scalar_ENTIRE_actual_SUPPORT_GRAPH_count_normalized_IS_FULL_Cauchy profile).symm)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal two-minus-unit product arithmetic, proved for the ACTUAL
sparse operators on bounded operands. The unit correction is retained
at the whole multiplication, including its genuine empty monomial. -/
theorem election_P_A_scalar_ENTIRE_literal_two_minus_ONE_product_observation (bound : Nat)
    (first second : ElectionRationalCycleTable) (firstBounded : ElectionRationalCycleBounded bound first)
    (firstOrdered : ElectionRationalCycleOrdered first) (secondBounded : ElectionRationalCycleBounded bound second)
    (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound first
      (electionRationalCycleAdd bound [electionRationalCycleScale bound second 2,
        electionRationalCycleScale bound electionRationalCycleOne (-1)])) observe=
      2*electionRationalCycleObservation (electionRationalCycleMul bound first second) observe-
        electionRationalCycleObservation first observe := by
  have bounded : ∀ table,table∈[electionRationalCycleScale bound second 2,
      electionRationalCycleScale bound electionRationalCycleOne (-1)]→ElectionRationalCycleBounded bound table := by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact election_rational_cycle_ENTIRE_clean_bounded bound _
  have inner p : electionRationalCycleObservation
      (electionRationalCycleAdd bound [electionRationalCycleScale bound second 2,
        electionRationalCycleScale bound electionRationalCycleOne (-1)])
      (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)=
      2*electionRationalCycleObservation second (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)+
      (-1)*electionRationalCycleObservation electionRationalCycleOne
        (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0) := by
    rw [election_rational_cycle_ENTIRE_add_bounded_observation bound _ bounded]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    rw [election_rational_cycle_ENTIRE_scale_bounded_observation bound second secondBounded,
      election_rational_cycle_ENTIRE_scale_bounded_observation bound electionRationalCycleOne
        (election_rational_cycle_ENTIRE_one_bounded bound)]
  rw [election_rational_cycle_ENTIRE_mul_observation]
  rw [show (fun p => electionRationalCycleObservation
      (electionRationalCycleAdd bound [electionRationalCycleScale bound second 2,
        electionRationalCycleScale bound electionRationalCycleOne (-1)])
        (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0))=
      (fun p => 2*electionRationalCycleObservation second
        (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)+
        (-1)*electionRationalCycleObservation electionRationalCycleOne
          (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)) from funext inner]
  rw [election_rational_cycle_ENTIRE_observation_add,
    election_rational_cycle_ENTIRE_observation_scalar,election_rational_cycle_ENTIRE_observation_scalar,
    ←election_rational_cycle_ENTIRE_mul_observation,←election_rational_cycle_ENTIRE_mul_observation,
    election_rational_cycle_ENTIRE_mul_one_bounded_ordered_observation bound first firstBounded firstOrdered]
  simp only [Rat.neg_mul,Rat.one_mul,Rat.sub_eq_add_neg]

/-- Exact normalized WHOLE original P-A graph count, retaining the
independently proved actual empty-D / whole-S-A correction. Signed
rational subtraction follows the original natural population equation. -/
theorem election_P_A_scalar_ENTIRE_original_WHOLE_GRAPH_coefficient_IS_TWO_SUPPORT_MINUS_WHOLE_S_A (profile : NumericCycleProfile) :
    mkRat ((electionOriginalParallelATagFixedGraphListing (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile) false).elements.length : Int) (numericCycleCentralizerFactor profile)=
      2*mkRat (electionOriginalNumericSASetDSupportConvolution profile : Int) (numericCycleCentralizerFactor profile)-
        electionOriginalSACycleCoefficient profile := by
  have original := congrArg (fun count : Nat => mkRat (count : Int) (numericCycleCentralizerFactor profile))
    (election_parallel_numeric_A0_D_ENTIRE_original_FIXED_P_A_GRAPH_count_PLUS_WHOLE_S_A_IS_TWO_exact_PROFILE_coefficient profile)
  rw [Int.natCast_add,mk_rat_common_den_add _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)),Int.natCast_mul] at original
  have twice : mkRat ((2 : Int)*(electionOriginalNumericSASetDSupportConvolution profile : Int)) (numericCycleCentralizerFactor profile)=
      2*mkRat (electionOriginalNumericSASetDSupportConvolution profile : Int) (numericCycleCentralizerFactor profile) := by
    change _=mkRat 2 1*_
    rw [Rat.mkRat_mul_mkRat,Nat.one_mul]
  change mkRat ((electionOriginalParallelATagFixedGraphListing (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) false).elements.length : Int) (numericCycleCentralizerFactor profile)+
    electionOriginalSACycleCoefficient profile=
      mkRat ((2 : Int)*(electionOriginalNumericSASetDSupportConvolution profile : Int)) (numericCycleCentralizerFactor profile) at original
  rw [twice] at original
  have difference := congrArg (fun value : Rat => value-electionOriginalSACycleCoefficient profile) original
  rw [Rat.add_sub_cancel] at difference
  exact difference

/-- Literal scalar part of P[RAP] in _av_network_levels:
(S[RAS0]+S[RAS1]+S[RA1])*(2*MD-ONE), with genuine original S
source operands and the actual Adams/MSET D-assembly operator. -/
noncomputable def electionOriginalPAScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound (electionOriginalA0ScalarSourceIndex bound)
    (electionRationalCycleAdd bound [electionRationalCycleScale bound (electionOriginalMDScalarSourceIndex bound) 2,
      electionRationalCycleScale bound electionRationalCycleOne (-1)])

/-- The complete literal scalar P[RAP] source operator returns the
ENTIRE original ordinary-fixed P-A GRAPH coefficient, for EVERY
cutoff/profile, through the actual three original S-A ports and the
original S-D MSET. No constructor/grammar or scalar closure premise
is supplied. The later recursive caller/dual/cache join stays separate. -/
theorem election_P_A_scalar_ENTIRE_literal_SOURCE_operator_IS_original_WHOLE_fixed_P_A_GRAPH_coefficient
    (bound : Nat) (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionOriginalPAScalarSourceIndex bound) (unrestrictedCycleProfileWord profile)=
      mkRat ((electionOriginalParallelATagFixedGraphListing (numericCycleProfileVertexListing profile)
        (numericCycleProfilePermutation profile) false).elements.length : Int) (numericCycleCentralizerFactor profile) := by
  have law := election_P_A_scalar_ENTIRE_literal_two_minus_ONE_product_observation bound
    (electionOriginalA0ScalarSourceIndex bound) (electionOriginalMDScalarSourceIndex bound)
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_P_A_scalar_ENTIRE_literal_A0_source_ORDERED bound)
    (election_rational_cycle_ENTIRE_exp0_state_bounded bound _ bound)
    (fun key => if key=unrestrictedCycleProfileWord profile then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_P_A_scalar_ENTIRE_literal_A0_source_UNIQUE bound),
    election_P_A_scalar_ENTIRE_literal_A0_times_MD_IS_ENTIRE_original_SUPPORT_GRAPH_count bound profile within,
    election_P_A_scalar_ENTIRE_literal_A0_source_ALL_original_S_A_coefficient bound profile within] at law
  exact law.trans (election_P_A_scalar_ENTIRE_original_WHOLE_GRAPH_coefficient_IS_TWO_SUPPORT_MINUS_WHOLE_S_A profile).symm

/-- The physical stock is recovered at its OWN actual profile;
EVERY original labeled population/permutation is covered. -/
theorem election_P_A_scalar_ENTIRE_ALL_original_PHYSICAL_fixed_P_A_counts_IS_actual_PROFILE_count {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    (electionOriginalParallelATagFixedGraphListing vertices permutation false).elements.length=
      (electionOriginalParallelATagFixedGraphListing
        (numericCycleProfileVertexListing (actualPermutationNumericProfile vertices permutation))
        (numericCycleProfilePermutation (actualPermutationNumericProfile vertices permutation)) false).elements.length := by
  have physical := election_parallel_support_ENTIRE_original_ORDINARY_FIXED_P_A_GRAPH_count_IS_TWO_actual_S_A_SET_D_SUPPORT_CONVOLUTION_MINUS_WHOLE_S_A vertices permutation
  rw [election_parallel_numeric_A0_D_ENTIRE_original_physical_SUPPORT_CONVOLUTION_IS_exact_CYCLE_BINOMIAL_coefficient vertices permutation,
    election_parallel_numeric_A0_ENTIRE_original_physical_FIXED_S_A_count_IS_actual_numeric_PROFILE vertices permutation] at physical
  have canonical := election_parallel_numeric_A0_D_ENTIRE_original_FIXED_P_A_GRAPH_count_IS_TWO_exact_PROFILE_coefficient_MINUS_WHOLE_S_A
    (actualPermutationNumericProfile vertices permutation)
  omega

/-- EVERY WHOLE original physical ordinary P-A graph population has
exactly the literal scalar source getter at its ACTUAL inventory and
complete centralizer, for any sufficient global cutoff. -/
theorem election_P_A_scalar_ENTIRE_ALL_original_PHYSICAL_WHOLE_GRAPH_counts_IS_literal_genuine_SOURCE_getter {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat) (within : vertices.elements.length≤bound) :
    mkRat ((electionOriginalParallelATagFixedGraphListing vertices permutation false).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))=
      electionRationalCycleGet (electionOriginalPAScalarSourceIndex bound)
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_P_A_scalar_ENTIRE_ALL_original_PHYSICAL_fixed_P_A_counts_IS_actual_PROFILE_count vertices permutation]
  exact (election_P_A_scalar_ENTIRE_literal_SOURCE_operator_IS_original_WHOLE_fixed_P_A_GRAPH_coefficient bound _
    (by rw [actual_permutation_numeric_profile_weight];exact within)).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A fixed actual private vertex forces its quotient block to be
fixed. No fixed-branch or quotient-period premise is supplied. -/
theorem election_D_pointing_ENTIRE_actual_FIXED_vertex_selected_BLOCK_is_FIXED {U : Type}
    (permutation : LabelIso U U) (anchor : U) (fixed : permutation.forward anchor=anchor)
    (partition : EquivariantSetPartition permutation) :
    (equivariantPartitionBlockPermutation partition).forward (Quotient.mk partition.val anchor)=Quotient.mk partition.val anchor :=
  congrArg (Quotient.mk partition.val) fixed

/-- The actual marked component's exact block-orbit period is ONE;
all k>1 component cycles are excluded by the original fixed vertex. -/
theorem election_D_pointing_ENTIRE_actual_marked_SINGLE_orbit_period_IS_ONE {U : Type}
    (permutation : LabelIso U U) (anchor : U) (fixed : permutation.forward anchor=anchor)
    (length : Nat) (data : ElectionOriginalExactSingleOrbitDData permutation length anchor) : length=0 := by
  have returns : (permutation.power 1).forward anchor=anchor := by
    rw [label_power_succ_apply,label_power_zero_apply]
    exact fixed
  have divides := partition_block_period_divides_anchor_return data.fst.val anchor (length+1) 1 data.fst.property.2 returns
  have one := Nat.dvd_one.mp divides
  omega

theorem election_D_pointing_ENTIRE_actual_marked_NONONE_component_period_count_ZERO {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) (fixed : permutation.forward anchor=anchor)
    (length : Nat) (nonzero : length≠0) :
    (electionOriginalExactSingleOrbitDListing vertices permutation length anchor).elements.length=0 := by
  have empty := finite_listing_empty (electionOriginalExactSingleOrbitDListing vertices permutation length anchor)
    (fun data => nonzero (election_D_pointing_ENTIRE_actual_marked_SINGLE_orbit_period_IS_ONE permutation anchor fixed length data))
  exact congrArg List.length empty

/-- The WHOLE actual marked transitive D population is EXACTLY the
genuine original S-D graph population on the SAME physical stock.
This derives the k=1 contribution, including its true native getter. -/
theorem election_D_pointing_ENTIRE_actual_FIXED_anchor_transitive_D_count_IS_WHOLE_original_S_D_count {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) (fixed : permutation.forward anchor=anchor) :
    (electionOriginalTransitiveDListing vertices permutation anchor).elements.length=
      (electionOriginalFixedSeriesResidualGraphListing vertices permutation .d).elements.length := by
  let profile := actualPermutationNumericProfile vertices permutation
  let periods := finListing vertices.elements.length
  let zero : Fin vertices.elements.length := ⟨0,finite_listing_positive vertices anchor⟩
  have divisible : NumericCycleProfileDivisible profile 1 := fun length _ => Nat.one_dvd length.val
  have countZero := election_D_phase_ENTIRE_actual_single_orbit_D_count_IS_FULL_divisibility_SOURCE_kernel vertices
    (permutationOrbitListing vertices permutation) permutation (finiteOrbitPeriod vertices permutation)
    (finite_orbit_period_positive vertices permutation) (finitePermutationCycleAtlas vertices permutation) 0 profile
    (permutation_orbit_inventory_atlas vertices (permutationOrbitListing vertices permutation) permutation
      (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
      (finitePermutationCycleAtlas vertices permutation)).symm anchor
  simp only [Nat.zero_add,ite_eq_left divisible,Nat.one_pow,Nat.one_mul] at countZero
  have quotient := election_D_phase_ENTIRE_genuine_S_D_SOURCE_getter_PROFILE_inventory_invariant
    (numericCycleProfileQuotient profile 1 (by decide)) profile (by
      funext length
      exact congrArg profile.multiplicity (Nat.one_mul length))
  have terms (length : Fin vertices.elements.length) :
      (electionOriginalExactSingleOrbitDListing vertices permutation length.val anchor).elements.length=
        if length=zero then electionOriginalNumericSDSourceEvaluator profile else 0 := by
    by_cases same : length=zero
    · subst length
      exact (countZero.trans quotient).trans (ite_eq_left rfl).symm
    · rw [ite_eq_right same]
      exact election_D_pointing_ENTIRE_actual_marked_NONONE_component_period_count_ZERO vertices permutation anchor fixed length.val
        (fun no => same (Fin.ext no))
  have whole := election_D_phase_ENTIRE_WHOLE_transitive_D_count_IS_ALL_actual_period_graph_counts vertices permutation anchor
  have counted := whole.trans ((congrArg List.sum (List.map_congr_left (fun length _ => terms length))).trans
    (sum_map_single_weight periods.nodup zero (periods.complete zero) (electionOriginalNumericSDSourceEvaluator profile)))
  exact counted.trans (election_D_return_ENTIRE_original_physical_FIXED_S_D_count_IS_genuine_UNFUELLED_SOURCE_getter vertices permutation).symm

/-- ENTIRE original D assembly on a fixed marked carrier is the
complete independent physical-support sum of genuine marked S-D
graphs times WHOLE complement D assemblies. The original whole
support/transitive/complement inverses and the k=1 exclusion derive
this population equation without an assembly grammar hypothesis. -/
theorem election_D_pointing_ENTIRE_original_WHOLE_fixed_marked_D_count_IS_S_D_times_complement_D_support_SUM {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) (fixed : permutation.forward anchor=anchor) :
    (electionOriginalParallelPhysicalDAssemblyListing vertices permutation).elements.length=
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
          (electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices selected.val.val)
            (invariantSubsetPermutation permutation selected.val) .d).elements.length*
          (electionOriginalParallelPhysicalDAssemblyListing (subtypeListing vertices (fun v => ¬selected.val.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))).elements.length)).sum := by
  refine (election_D_assembly_ENTIRE_original_WHOLE_count_IS_independent_support_transitive_D_times_complement_D vertices permutation anchor).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact congrArg (fun n => n*(electionOriginalParallelPhysicalDAssemblyListing
    (subtypeListing vertices (fun v => ¬selected.val.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))).elements.length)
    (election_D_pointing_ENTIRE_actual_FIXED_anchor_transitive_D_count_IS_WHOLE_original_S_D_count
      (subtypeListing vertices selected.val.val) (invariantSubsetPermutation permutation selected.val)
      ⟨anchor,selected.property⟩ (Subtype.ext fixed))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The original carrier has ONE distinguished fixed private vertex,
kept physically as none. Every ordinary label and action is retained. -/
theorem election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels permutation)).multiplicity=
      (actualPermutationNumericProfile (optionListing (numericCycleProfileVertexListing profile))
        (protectedOptionLabels (numericCycleProfilePermutation profile))).multiplicity := by
  let physical := protectedOptionLabels (numericCycleProfileSourceLabels vertices permutation profile same)
  have commutes (point : Option U) : physical.forward ((protectedOptionLabels permutation).forward point)=
      (protectedOptionLabels (numericCycleProfilePermutation profile)).forward (physical.forward point) := by
    cases point with
    | none => rfl
    | some v => exact congrArg some (numeric_cycle_profile_source_labels_commutes vertices permutation profile same v)
  exact permutation_orbit_inventory_relabel (optionListing vertices) (optionListing (numericCycleProfileVertexListing profile))
    physical (protectedOptionLabels permutation) (protectedOptionLabels (numericCycleProfilePermutation profile)) commutes

/-- Genuine original S-D graphs with ONE actual distinguished fixed
private vertex, not a scalar derivative defined by an expected formula. -/
noncomputable def electionOriginalNumericPointedSDSourceCount (profile : NumericCycleProfile) : Nat :=
  electionOriginalNumericSResidualSourceEvaluator .d
    (actualPermutationNumericProfile (optionListing (numericCycleProfileVertexListing profile))
      (protectedOptionLabels (numericCycleProfilePermutation profile)))

noncomputable def electionOriginalNumericPointedDAssemblyCount (profile : NumericCycleProfile) : Nat :=
  electionOriginalNumericDAssemblyCount
    (actualPermutationNumericProfile (optionListing (numericCycleProfileVertexListing profile))
      (protectedOptionLabels (numericCycleProfilePermutation profile)))

theorem election_D_pointing_ENTIRE_actual_PHYSICAL_pointed_S_D_GRAPH_count_IS_genuine_SOURCE {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    (electionOriginalFixedSeriesResidualGraphListing (optionListing vertices) (protectedOptionLabels permutation) .d).elements.length=
      electionOriginalNumericPointedSDSourceCount profile :=
  (election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE
    (optionListing vertices) (protectedOptionLabels permutation) .d).trans
    (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .d _ _
      (election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory vertices permutation profile same))

theorem election_D_pointing_ENTIRE_actual_PHYSICAL_pointed_D_ASSEMBLY_count_IS_numeric {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    (electionOriginalParallelPhysicalDAssemblyListing (optionListing vertices) (protectedOptionLabels permutation)).elements.length=
      electionOriginalNumericPointedDAssemblyCount profile :=
  (election_parallel_numeric_D_ENTIRE_original_physical_FULL_D_ASSEMBLY_count_IS_actual_numeric_PROFILE
    (optionListing vertices) (protectedOptionLabels permutation)).trans
    (election_parallel_numeric_D_ENTIRE_actual_FULL_D_count_PROFILE_inventory_invariant _ _
      (election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory vertices permutation profile same))

theorem election_D_pointing_ENTIRE_pointed_S_D_SOURCE_PROFILE_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionOriginalNumericPointedSDSourceCount first=electionOriginalNumericPointedSDSourceCount second :=
  election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .d _ _
    (election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory (numericCycleProfileVertexListing first)
      (numericCycleProfilePermutation first) second ((numeric_cycle_profile_permutation_inventory first).trans same))

theorem election_D_pointing_ENTIRE_pointed_D_ASSEMBLY_PROFILE_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionOriginalNumericPointedDAssemblyCount first=electionOriginalNumericPointedDAssemblyCount second :=
  election_parallel_numeric_D_ENTIRE_actual_FULL_D_count_PROFILE_inventory_invariant _ _
    (election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory (numericCycleProfileVertexListing first)
      (numericCycleProfilePermutation first) second ((numeric_cycle_profile_permutation_inventory first).trans same))

/-- BOTH original invariant marked supports containing none and
independent invariant ordinary supports. The distinguished physical
vertex is inserted/removed once; no support multiplicity is assumed. -/
def electionDPointedInvariantSupportLabels {U : Type} (permutation : LabelIso U U) :
    LabelIso (AnchoredInvariantSelection (protectedOptionLabels permutation) none) (InvariantPredicate permutation) where
  forward selected := ⟨fun v => selected.val.val (some v),fun v => selected.val.property (some v)⟩
  backward selected := ⟨⟨protectedRetained selected.val,by
    intro point
    cases point with
    | none => exact Iff.rfl
    | some v => exact selected.property v⟩,trivial⟩
  left_inverse selected := by
    apply Subtype.ext
    apply Subtype.ext
    funext point
    apply propext
    cases point with
    | none => exact ⟨fun _ => selected.property,fun _ => trivial⟩
    | some _ => exact Iff.rfl
  right_inverse _ := rfl

theorem election_D_pointing_ENTIRE_original_FIXED_S_D_GRAPH_count_CONJUGACY {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (physical : LabelIso U W)
    (first : LabelIso U U) (second : LabelIso W W)
    (commutes : ∀ v,physical.forward (first.forward v)=second.forward (physical.forward v)) :
    (electionOriginalFixedSeriesResidualGraphListing source first .d).elements.length=
      (electionOriginalFixedSeriesResidualGraphListing target second .d).elements.length :=
  (election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE source first .d).trans
    ((election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .d _ _
      (permutation_orbit_inventory_relabel source target physical first second commutes)).trans
      (election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE target second .d).symm)

noncomputable def electionOriginalPointedSDAssemblyPairWeight (selected remainder : NumericCycleProfile) : Nat :=
  electionOriginalNumericPointedSDSourceCount selected*electionOriginalNumericDAssemblyCount remainder

theorem election_D_pointing_ENTIRE_pointed_SD_D_pair_WEIGHT_inventory_invariant
    (selected next remainder rest : NumericCycleProfile) (first : selected.multiplicity=next.multiplicity)
    (last : remainder.multiplicity=rest.multiplicity) :
    electionOriginalPointedSDAssemblyPairWeight selected remainder=electionOriginalPointedSDAssemblyPairWeight next rest := by
  unfold electionOriginalPointedSDAssemblyPairWeight
  rw [election_D_pointing_ENTIRE_pointed_S_D_SOURCE_PROFILE_inventory_invariant selected next first,
    election_parallel_numeric_D_ENTIRE_actual_FULL_D_count_PROFILE_inventory_invariant remainder rest last]

/-- ENTIRE physical D assembly with its distinguished fixed private
vertex: genuine pointed S-D graph times independent unpointed
complement D assembly over EVERY ordinary invariant support. -/
theorem election_D_pointing_ENTIRE_original_WHOLE_POINTED_D_ASSEMBLY_count_IS_ALL_ordinary_support_SOURCE_product {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    (electionOriginalParallelPhysicalDAssemblyListing (optionListing vertices) (protectedOptionLabels permutation)).elements.length=
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        electionOriginalPointedSDAssemblyPairWeight (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected))).sum := by
  let marked := anchoredInvariantSelectionListing (optionListing vertices) (protectedOptionLabels permutation) none
  let ordinary := invariantPredicateListing vertices permutation
  let weight := fun selected : AnchoredInvariantSelection (protectedOptionLabels permutation) none =>
    (electionOriginalFixedSeriesResidualGraphListing (subtypeListing (optionListing vertices) selected.val.val)
      (invariantSubsetPermutation (protectedOptionLabels permutation) selected.val) .d).elements.length*
    (electionOriginalParallelPhysicalDAssemblyListing (subtypeListing (optionListing vertices) (fun v => ¬selected.val.val v))
      (invariantSubsetPermutation (protectedOptionLabels permutation)
        (complementInvariantPredicate (protectedOptionLabels permutation) selected.val))).elements.length
  let target := fun selected : InvariantPredicate permutation =>
    electionOriginalPointedSDAssemblyPairWeight (actualMarkedNumericProfile vertices permutation selected)
      (actualUnmarkedNumericProfile vertices permutation selected)
  have coefficients (selected : InvariantPredicate permutation) :
      target selected=weight ((electionDPointedInvariantSupportLabels permutation).backward selected) := by
    let support := (electionDPointedInvariantSupportLabels permutation).backward selected
    have first := election_D_pointing_ENTIRE_original_FIXED_S_D_GRAPH_count_CONJUGACY
      (subtypeListing (optionListing vertices) support.val.val) (optionListing (subtypeListing vertices selected.val))
      (protectedRetainedLabels selected.val) (invariantSubsetPermutation (protectedOptionLabels permutation) support.val)
      (protectedOptionLabels (invariantSubsetPermutation permutation selected)) (by
        rintro ⟨point,present⟩
        cases point <;> rfl)
    have last := election_parallel_numeric_D_ENTIRE_actual_FULL_D_ASSEMBLY_count_CONJUGACY
      (subtypeListing (optionListing vertices) (fun v => ¬support.val.val v))
      (subtypeListing vertices (fun v => ¬selected.val v)) (optionAnchorComplementLabels selected.val)
      (invariantSubsetPermutation (protectedOptionLabels permutation)
        (complementInvariantPredicate (protectedOptionLabels permutation) support.val))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) (by
        rintro ⟨point,absent⟩
        cases point with
        | none => exact False.elim (absent trivial)
        | some v => rfl)
    have firstModel := election_D_pointing_ENTIRE_actual_PHYSICAL_pointed_S_D_GRAPH_count_IS_genuine_SOURCE
      (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected)
      (actualMarkedNumericProfile vertices permutation selected) rfl
    have lastModel := election_parallel_numeric_D_ENTIRE_original_physical_FULL_D_ASSEMBLY_count_IS_actual_numeric_PROFILE
      (subtypeListing vertices (fun v => ¬selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    exact ((congrArg (fun n => n*(electionOriginalParallelPhysicalDAssemblyListing
        (subtypeListing (optionListing vertices) (fun v => ¬support.val.val v))
        (invariantSubsetPermutation (protectedOptionLabels permutation)
          (complementInvariantPredicate (protectedOptionLabels permutation) support.val))).elements.length)
      (first.trans firstModel)).trans
        (congrArg (fun n => electionOriginalNumericPointedSDSourceCount (actualMarkedNumericProfile vertices permutation selected)*n)
          (last.trans lastModel))).symm
  have reindex := weighted_sum_relabel ordinary marked (electionDPointedInvariantSupportLabels permutation).symm target weight coefficients
  exact (election_D_pointing_ENTIRE_original_WHOLE_fixed_marked_D_count_IS_S_D_times_complement_D_support_SUM
    (optionListing vertices) (protectedOptionLabels permutation) none rfl).trans reindex.symm

/-- ALL original pointed D assemblies are grouped by the complete
ordinary cycle vectors with the EXACT physical cycle-binomial factors.
The marked private vertex is retained separately and counted once. -/
theorem election_D_pointing_ENTIRE_original_WHOLE_POINTED_D_count_IS_exact_cycle_BINOMIAL_SOURCE_convolution
    (profile : NumericCycleProfile) :
    electionOriginalNumericPointedDAssemblyCount profile=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionRMTSupportCycleBinomial profile selected*
          electionOriginalPointedSDAssemblyPairWeight (numericCycleSelectedProfile profile selected)
            (numericCycleRemainderProfile profile selected))).sum := by
  have actual := election_D_pointing_ENTIRE_original_WHOLE_POINTED_D_ASSEMBLY_count_IS_ALL_ordinary_support_SOURCE_product
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
  have model := election_D_pointing_ENTIRE_actual_PHYSICAL_pointed_D_ASSEMBLY_count_IS_numeric
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) profile
    (numeric_cycle_profile_permutation_inventory profile)
  exact model.symm.trans (actual.trans
    (election_rmt_native_profile_ENTIRE_canonical_selection_NAT_binomial_SUM profile
      electionOriginalPointedSDAssemblyPairWeight election_D_pointing_ENTIRE_pointed_SD_D_pair_WEIGHT_inventory_invariant))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionOriginalPointedSDCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionOriginalNumericPointedSDSourceCount profile : Int) (numericCycleCentralizerFactor profile)

noncomputable def electionOriginalPointedDAssemblyCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionOriginalNumericPointedDAssemblyCount profile : Int) (numericCycleCentralizerFactor profile)

/-- Genuine source port for original S-D graphs with an actual fixed
distinguished private vertex. The mark is kept outside the ordinary
cycle inventory; this is not defined by a desired derivative formula. -/
noncomputable def electionOriginalPointedSDSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRMTNativeIndexComponent bound electionOriginalNumericPointedSDSourceCount

theorem election_D_pointing_ENTIRE_genuine_POINTED_S_D_source_ALL_profile_getter (bound : Nat)
    (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionOriginalPointedSDSourceIndex bound) (unrestrictedCycleProfileWord profile)=
      electionOriginalPointedSDCycleCoefficient profile := by
  unfold electionOriginalPointedSDSourceIndex
  rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound electionOriginalNumericPointedSDSourceCount
    election_D_pointing_ENTIRE_pointed_S_D_SOURCE_PROFILE_inventory_invariant profile,ite_eq_left within]
  rfl

/-- Complete ordinary cycle-binomial multiplicity cancels against
the ACTUAL ordinary centralizers while the physical distinguished
private vertex is retained once on the original pointed S-D factor. -/
theorem election_D_pointing_ENTIRE_WHOLE_original_POINTED_D_coefficient_IS_FULL_Cauchy (profile : NumericCycleProfile) :
    electionOriginalPointedDAssemblyCycleCoefficient profile=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionOriginalPointedSDCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionOriginalDAssemblyCycleCoefficient (numericCycleRemainderProfile profile selected))).sum := by
  unfold electionOriginalPointedDAssemblyCycleCoefficient
  rw [election_D_pointing_ENTIRE_original_WHOLE_POINTED_D_count_IS_exact_cycle_BINOMIAL_SOURCE_convolution,
    ←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have cell := election_full_profile_ENTIRE_binomial_centralizer_integer_cell profile selected
    (electionOriginalNumericPointedSDSourceCount (numericCycleSelectedProfile profile selected) : Int)
    (electionOriginalNumericDAssemblyCount (numericCycleRemainderProfile profile selected) : Int)
  rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
  simpa only [electionRMTSupportCycleBinomial,electionOriginalPointedSDAssemblyPairWeight,
    Int.natCast_mul,Int.mul_assoc,electionOriginalPointedSDCycleCoefficient,electionOriginalDAssemblyCycleCoefficient] using cell

theorem election_D_pointing_ENTIRE_literal_POINTED_SD_times_MD_IS_WHOLE_original_POINTED_D_count (bound : Nat)
    (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleMul bound (electionOriginalPointedSDSourceIndex bound)
      (electionOriginalMDScalarSourceIndex bound)) (unrestrictedCycleProfileWord profile)=
        electionOriginalPointedDAssemblyCycleCoefficient profile := by
  have firstOrdered : ElectionRationalCycleOrdered (electionOriginalPointedSDSourceIndex bound) :=
    election_rmt_sparse_ENTIRE_native_component_ordered bound electionOriginalNumericPointedSDSourceCount
  have firstUnique : electionRationalCycleUnique (electionOriginalPointedSDSourceIndex bound) :=
    election_rmt_sparse_ENTIRE_native_component_unique bound electionOriginalNumericPointedSDSourceCount
  rw [election_rational_cycle_ENTIRE_mul_FULL_cycle_inventory_get bound _ _ firstOrdered
    (election_P_A_scalar_ENTIRE_literal_MD_source_ORDERED bound) firstUnique
    (election_P_A_scalar_ENTIRE_literal_MD_source_UNIQUE bound) profile within]
  have terms := congrArg List.sum (List.map_congr_left (l := (numericCycleVectorArithmeticListing profile).elements)
    (fun selected _ => (congrArg (fun a => a*electionRationalCycleGet (electionOriginalMDScalarSourceIndex bound)
      (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)))
      (election_D_pointing_ENTIRE_genuine_POINTED_S_D_source_ALL_profile_getter bound _
        (Nat.le_trans (numeric_selected_profile_weight_le profile selected) within))).trans
      (congrArg (fun d => electionOriginalPointedSDCycleCoefficient (numericCycleSelectedProfile profile selected)*d)
        (election_P_A_scalar_ENTIRE_literal_MD_source_ALL_original_D_ASSEMBLY_coefficient bound _
          (Nat.le_trans (numeric_remainder_profile_weight_le profile selected) within)))))
  have listing := weighted_sum_relabel_rational (numericCycleVectorArithmeticListing profile) (numericCycleSelectionVectorListing profile)
    (LabelIso.identity (NumericCycleSelectionVector profile))
    (fun selected => electionOriginalPointedSDCycleCoefficient (numericCycleSelectedProfile profile selected)*
      electionOriginalDAssemblyCycleCoefficient (numericCycleRemainderProfile profile selected))
    (fun selected => electionOriginalPointedSDCycleCoefficient (numericCycleSelectedProfile profile selected)*
      electionOriginalDAssemblyCycleCoefficient (numericCycleRemainderProfile profile selected)) (fun _ => rfl)
  exact terms.trans (listing.trans (election_D_pointing_ENTIRE_WHOLE_original_POINTED_D_coefficient_IS_FULL_Cauchy profile).symm)

/-- The literal MD*pointed-S-D product counts the ENTIRE actual D
assembly with ONE distinguished fixed private vertex. The k=1 mark,
all independent physical supports and full centralizers were derived
from original stocks. The later rooted-substitution/recursive dS_D
caller identification is a separate still-required clause. -/
theorem election_D_pointing_ENTIRE_literal_MD_times_genuine_POINTED_S_D_IS_WHOLE_original_POINTED_D_count
    (bound : Nat) (profile : NumericCycleProfile) (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleMul bound (electionOriginalMDScalarSourceIndex bound)
      (electionOriginalPointedSDSourceIndex bound)) (unrestrictedCycleProfileWord profile)=
        electionOriginalPointedDAssemblyCycleCoefficient profile := by
  have commutes := election_rational_cycle_ENTIRE_mul_comm_observation bound (electionOriginalMDScalarSourceIndex bound)
    (electionOriginalPointedSDSourceIndex bound) (fun key => if key=unrestrictedCycleProfileWord profile then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _)] at commutes
  exact commutes.trans (election_D_pointing_ENTIRE_literal_POINTED_SD_times_MD_IS_WHOLE_original_POINTED_D_count bound profile within)

/-- EVERY original physical D assembly with a distinguished fixed
private vertex has exactly the SAME literal MD*pointed-S-D source
getter at its ACTUAL ordinary profile and complete centralizer. -/
theorem election_D_pointing_ENTIRE_ALL_original_PHYSICAL_WHOLE_POINTED_D_counts_IS_literal_genuine_SOURCE_product {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat) (within : vertices.elements.length≤bound) :
    mkRat ((electionOriginalParallelPhysicalDAssemblyListing (optionListing vertices) (protectedOptionLabels permutation)).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))=
      electionRationalCycleGet (electionRationalCycleMul bound (electionOriginalMDScalarSourceIndex bound)
        (electionOriginalPointedSDSourceIndex bound)) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_D_pointing_ENTIRE_actual_PHYSICAL_pointed_D_ASSEMBLY_count_IS_numeric vertices permutation
    (actualPermutationNumericProfile vertices permutation) rfl]
  exact (election_D_pointing_ENTIRE_literal_MD_times_genuine_POINTED_S_D_IS_WHOLE_original_POINTED_D_count bound _
    (by rw [actual_permutation_numeric_profile_weight];exact within)).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual original bare bodies used by the rooted network operands.
Pointing retains a physical private none; that hole receives no child. -/
inductive ElectionNetworkOriginalRootedBodyKind where
  | series (residual : ElectionOriginalElevenResidual)
  | dAssembly
  | pointedSD
  | pointedD

def electionNetworkBodyLiftLabels {A : Type} : LabelIso (ULift.{1,0} A) A where
  forward := ULift.down
  backward := ULift.up
  left_inverse _ := rfl
  right_inverse _ := rfl

def ElectionNetworkOriginalRootedBody (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type}
    (permutation : LabelIso U U) : Type 1 :=
  match kind with
  | .series residual => ULift.{1,0} (ElectionOriginalFixedSeriesResidualGraph permutation residual)
  | .dAssembly => ElectionOriginalParallelPhysicalDAssembly permutation
  | .pointedSD => ULift.{1,0} (ElectionOriginalFixedSeriesResidualGraph (protectedOptionLabels permutation) .d)
  | .pointedD => ElectionOriginalParallelPhysicalDAssembly (protectedOptionLabels permutation)

noncomputable def electionNetworkOriginalRootedBodyListing (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) : FiniteListing (ElectionNetworkOriginalRootedBody kind permutation) :=
  match kind with
  | .series residual => listingViaLabels electionNetworkBodyLiftLabels (electionOriginalFixedSeriesResidualGraphListing vertices permutation residual)
  | .dAssembly => electionOriginalParallelPhysicalDAssemblyListing vertices permutation
  | .pointedSD => listingViaLabels electionNetworkBodyLiftLabels (electionOriginalFixedSeriesResidualGraphListing (optionListing vertices) (protectedOptionLabels permutation) .d)
  | .pointedD => electionOriginalParallelPhysicalDAssemblyListing (optionListing vertices) (protectedOptionLabels permutation)

noncomputable def electionNetworkOriginalRootedBodySourceCount (kind : ElectionNetworkOriginalRootedBodyKind)
    (profile : NumericCycleProfile) : Nat :=
  match kind with
  | .series residual => electionOriginalNumericSResidualSourceEvaluator residual profile
  | .dAssembly => electionOriginalNumericDAssemblyCount profile
  | .pointedSD => electionOriginalNumericPointedSDSourceCount profile
  | .pointedD => electionOriginalNumericPointedDAssemblyCount profile

/-- ALL body/source joins are discharged on the actual original
graph populations, with no supplied scalar model or grammar premise. -/
theorem election_network_rooted_ENTIRE_original_BODY_count_IS_genuine_NATIVE_SOURCE
    (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    (electionNetworkOriginalRootedBodyListing kind vertices permutation).elements.length=
      electionNetworkOriginalRootedBodySourceCount kind (actualPermutationNumericProfile vertices permutation) := by
  cases kind with
  | series residual =>
    let source := electionNetworkOriginalRootedBodyListing (.series residual) vertices permutation
    let target := electionOriginalFixedSeriesResidualGraphListing vertices permutation residual
    exact (bijection_listing_length source target electionNetworkBodyLiftLabels.forward electionNetworkBodyLiftLabels.backward
      electionNetworkBodyLiftLabels.left_inverse electionNetworkBodyLiftLabels.right_inverse).trans
      (election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE vertices permutation residual)
  | dAssembly => exact election_parallel_numeric_D_ENTIRE_original_physical_FULL_D_ASSEMBLY_count_IS_actual_numeric_PROFILE vertices permutation
  | pointedSD =>
    let source := electionNetworkOriginalRootedBodyListing .pointedSD vertices permutation
    let target := electionOriginalFixedSeriesResidualGraphListing (optionListing vertices) (protectedOptionLabels permutation) .d
    exact (bijection_listing_length source target electionNetworkBodyLiftLabels.forward electionNetworkBodyLiftLabels.backward
      electionNetworkBodyLiftLabels.left_inverse electionNetworkBodyLiftLabels.right_inverse).trans
      (election_D_pointing_ENTIRE_actual_PHYSICAL_pointed_S_D_GRAPH_count_IS_genuine_SOURCE vertices permutation _ rfl)
  | pointedD => exact election_D_pointing_ENTIRE_actual_PHYSICAL_pointed_D_ASSEMBLY_count_IS_numeric vertices permutation _ rfl

theorem election_network_rooted_ENTIRE_original_BODY_SOURCE_count_PROFILE_inventory_invariant
    (kind : ElectionNetworkOriginalRootedBodyKind) (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionNetworkOriginalRootedBodySourceCount kind first=electionNetworkOriginalRootedBodySourceCount kind second := by
  cases kind with
  | series residual => exact election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant residual first second same
  | dAssembly => exact election_parallel_numeric_D_ENTIRE_actual_FULL_D_count_PROFILE_inventory_invariant first second same
  | pointedSD => exact election_D_pointing_ENTIRE_pointed_S_D_SOURCE_PROFILE_inventory_invariant first second same
  | pointedD => exact election_D_pointing_ENTIRE_pointed_D_ASSEMBLY_PROFILE_inventory_invariant first second same

/-- Independent original network body and WHOLE rooted all-valid
child graphs on the actual pinned physical ownership fibres. For
pointed bodies, the distinguished private none stays unfilled. -/
abbrev ElectionNetworkOriginalRootedPopulation (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  Sigma (fun frame : ElectionBlockTreeFixedPhysicalFrame permutation =>
    ElectionNetworkOriginalRootedBody kind (electionBlockTreeFixedBasePermutation permutation frame) ×
      ElectionBlockTreeFixedWholeChildSection vertices permutation frame)

noncomputable def electionNetworkOriginalRootedPopulationListing (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    FiniteListing (ElectionNetworkOriginalRootedPopulation kind vertices permutation) :=
  sigmaListing (electionBlockTreeFixedPhysicalFrameListing vertices permutation) (fun frame =>
    productListing (electionNetworkOriginalRootedBodyListing kind (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame)) (electionBlockTreeFixedWholeChildSectionListing vertices permutation frame))

abbrev ElectionNetworkOriginalRootedReturnAllocation (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  Sigma (fun allocation : ElectionBlockTreeIndependentBasePrivateOwners permutation =>
    let frame := electionBlockTreeSelectedOwnerPhysicalFrame permutation allocation.fst allocation.snd
    ElectionNetworkOriginalRootedBody kind (electionBlockTreeFixedBasePermutation permutation frame) ×
      (∀ orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame),
        ElectionBlockTreeActualFixedReturnedChild vertices permutation frame orbit))

/-- BOTH ENTIRE original rooted network population/independent
base-owner/body/WHOLE returned-child GRAPH allocation inverses.
Actual pins, original body domains, every child graph, full covariance
and accumulated return permutations survive BOTH maps. -/
noncomputable def electionNetworkOriginalRootedPopulationReturnAllocationLabels
    (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionNetworkOriginalRootedPopulation kind vertices permutation)
      (ElectionNetworkOriginalRootedReturnAllocation kind vertices permutation) :=
  (dependentSigmaReindexLabels (electionBlockTreeFixedFrameBasePrivateOwnerLabels permutation).symm
    (fun frame => ElectionNetworkOriginalRootedBody kind (electionBlockTreeFixedBasePermutation permutation frame) ×
      ElectionBlockTreeFixedWholeChildSection vertices permutation frame)).symm.trans
    (fiberwiseLabelIso (fun allocation =>
      let frame := electionBlockTreeSelectedOwnerPhysicalFrame permutation allocation.fst allocation.snd
      productTransportLabels (LabelIso.identity (ElectionNetworkOriginalRootedBody kind (electionBlockTreeFixedBasePermutation permutation frame)))
        (electionBlockTreeWholeGraphFamilyActualReturnLabels (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame) (ElectionBlockTreePhysicalFibre frame.physical)
          (fun root => subtypeListing vertices (fun v => frame.physical.owner v=root))
          (electionBlockTreeFixedChildStepLabels permutation frame))))

theorem election_network_rooted_ENTIRE_EACH_original_BODY_child_FRAME_count_IS_actual_RETURN_GRAPH_product
    (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    finiteCardinality ⟨productListing (electionNetworkOriginalRootedBodyListing kind (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame)) (electionBlockTreeFixedWholeChildSectionListing vertices permutation frame)⟩=
      electionNetworkOriginalRootedBodySourceCount kind (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame))*
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements.map
          (fun orbit => finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod := by
  let body := electionNetworkOriginalRootedBodyListing kind (subtypeListing vertices frame.physical.base)
    (electionBlockTreeFixedBasePermutation permutation frame)
  let children := electionBlockTreeFixedWholeChildSectionListing vertices permutation frame
  have bodyModel := (cardinality_from_listing ⟨body⟩ body).trans
    (election_network_rooted_ENTIRE_original_BODY_count_IS_genuine_NATIVE_SOURCE kind (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))
  exact (cardinality_product ⟨body⟩ ⟨children⟩ ⟨productListing body children⟩).trans
    ((congrArg (fun n => n*finiteCardinality ⟨children⟩) bodyModel).trans
      (congrArg (fun n => electionNetworkOriginalRootedBodySourceCount kind
        (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame))*n)
        (election_block_tree_fixed_count_ENTIRE_child_SECTION_IS_actual_return_GRAPH_PRODUCT vertices permutation frame)))

theorem election_network_rooted_ENTIRE_WHOLE_original_BODY_child_count_IS_ALL_physical_FRAME_return_GRAPH_SUM
    (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    (electionNetworkOriginalRootedPopulationListing kind vertices permutation).elements.length=
      ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame =>
        electionNetworkOriginalRootedBodySourceCount kind (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame))*
          ((permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements.map
            (fun orbit => finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  let source := electionNetworkOriginalRootedPopulationListing kind vertices permutation
  let frames := electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let fibers := fun frame : ElectionBlockTreeFixedPhysicalFrame permutation =>
    productListing (electionNetworkOriginalRootedBodyListing kind (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame)) (electionBlockTreeFixedWholeChildSectionListing vertices permutation frame)
  have summed := cardinality_sigma frames (fun frame => ⟨fibers frame⟩) ⟨source⟩
  exact (cardinality_from_listing ⟨source⟩ source).symm.trans (summed.trans
    (congrArg List.sum (List.map_congr_left (fun frame _ =>
      election_network_rooted_ENTIRE_EACH_original_BODY_child_FRAME_count_IS_actual_RETURN_GRAPH_product kind vertices permutation frame))))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionNetworkRootedSelectedBodyCount (kind : ElectionNetworkOriginalRootedBodyKind) {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (base : InvariantPredicate permutation) : Nat :=
  electionNetworkOriginalRootedBodySourceCount kind (actualMarkedNumericProfile vertices permutation base)

noncomputable def electionNetworkRootedWholeHistogramSourceCount (kind : ElectionNetworkOriginalRootedBodyKind) {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) : Nat :=
  ((invariantPredicateListing vertices permutation).elements.map (fun base =>
    electionNetworkRootedSelectedBodyCount kind vertices permutation base*
      electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum

theorem election_network_rooted_ENTIRE_WHOLE_original_population_IS_actual_ROOTED_SOURCE_histogram_SUM {V : Type}
    (kind : ElectionNetworkOriginalRootedBodyKind) (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionNetworkOriginalRootedPopulationListing kind vertices permutation).elements.length=
      electionNetworkRootedWholeHistogramSourceCount kind vertices permutation := by
  let frames := electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let bases := invariantPredicateListing vertices permutation
  let owners := electionBlockTreeSelectedPrivateOwnerListing vertices permutation
  let labels := electionBlockTreeFixedFrameBasePrivateOwnerLabels permutation
  let sourceWeight := fun frame : ElectionBlockTreeFixedPhysicalFrame permutation =>
    electionNetworkOriginalRootedBodySourceCount kind (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements.map
        (fun orbit => finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod
  let targetWeight := fun data : ElectionBlockTreeIndependentBasePrivateOwners permutation =>
    electionNetworkRootedSelectedBodyCount kind vertices permutation data.fst*
      electionBlockTreeSelectedHistogramSourceWeight vertices permutation data.fst
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬data.fst.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation data.fst) (invariantSubsetPermutation permutation data.fst) data.snd)
  have row : ∀ data : ElectionBlockTreeIndependentBasePrivateOwners permutation,
      sourceWeight (labels.backward data)=targetWeight data := by
    intro data
    exact congrArg (fun count => electionNetworkRootedSelectedBodyCount kind vertices permutation data.fst*count)
      (election_block_tree_histogram_ENTIRE_independent_owner_GRAPH_product_IS_matrix_SOURCE_weight vertices permutation data.fst data.snd)
  have moved := weighted_sum_relabel frames (electionBlockTreeIndependentBasePrivateOwnerListing vertices permutation) labels sourceWeight targetWeight
    (fun frame => (congrArg sourceWeight (labels.left_inverse frame)).symm.trans (row (labels.forward frame)))
  have grouped : ((sigmaListing bases owners).elements.map targetWeight).sum=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        electionNetworkRootedSelectedBodyCount kind vertices permutation base*electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum := by
    refine (weighted_sigma_sum bases owners targetWeight).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact (sum_map_mul_left_nat (owners base).elements (electionNetworkRootedSelectedBodyCount kind vertices permutation base)
      (fun owner => electionBlockTreeSelectedHistogramSourceWeight vertices permutation base
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) owner))).trans
      (congrArg (fun total => electionNetworkRootedSelectedBodyCount kind vertices permutation base*total)
        (election_block_tree_histogram_ENTIRE_ALL_private_owner_SOURCE_SUM_IS_explicit_guarded_MATRIX_operator vertices permutation base))
  exact (election_network_rooted_ENTIRE_WHOLE_original_BODY_child_count_IS_ALL_physical_FRAME_return_GRAPH_SUM kind vertices permutation).trans
    (moved.trans grouped)


noncomputable def electionNetworkRootedNumericSelectionSourceWeight
    (kind : ElectionNetworkOriginalRootedBodyKind) (bound : Nat) (base privateProfile : NumericCycleProfile) : Nat :=
  electionNetworkOriginalRootedBodySourceCount kind base*electionBlockTreeNumericHistogramSourceOperator bound privateProfile base

theorem election_network_rooted_ENTIRE_numeric_selection_SOURCE_weight_inventory_invariant
    (kind : ElectionNetworkOriginalRootedBodyKind) (bound : Nat)
    (a b c d : NumericCycleProfile) (bases : a.multiplicity=b.multiplicity) (privateInventory : c.multiplicity=d.multiplicity) :
    electionNetworkRootedNumericSelectionSourceWeight kind bound a c=electionNetworkRootedNumericSelectionSourceWeight kind bound b d := by
  unfold electionNetworkRootedNumericSelectionSourceWeight
  rw [election_network_rooted_ENTIRE_original_BODY_SOURCE_count_PROFILE_inventory_invariant kind a b bases,
    election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant bound c d a b privateInventory bases]

noncomputable def electionNetworkRootedNumericSourceCount (kind : ElectionNetworkOriginalRootedBodyKind)
    (profile : NumericCycleProfile) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    electionRMTSupportCycleBinomial profile selected*
      electionNetworkRootedNumericSelectionSourceWeight kind (numericCycleProfileWeight profile-1)
        (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))).sum

theorem election_network_rooted_ENTIRE_actual_HISTOGRAM_source_sum_IS_ANY_original_PROFILE {V : Type}
    (kind : ElectionNetworkOriginalRootedBodyKind) (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    electionNetworkRootedWholeHistogramSourceCount kind vertices permutation=electionNetworkRootedNumericSourceCount kind profile := by
  let weight := electionNetworkRootedNumericSelectionSourceWeight kind (vertices.elements.length-1)
  have normalized : electionNetworkRootedWholeHistogramSourceCount kind vertices permutation=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        weight (actualMarkedNumericProfile vertices permutation base) (actualUnmarkedNumericProfile vertices permutation base))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact congrArg (fun source => electionNetworkRootedSelectedBodyCount kind vertices permutation base*source)
      (election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_TWO_numeric_profiles vertices permutation base)
  have grouped := election_block_cycle_profiles_ENTIRE_actual_selection_ANY_numeric_profile_NAT_binomial_SUM vertices permutation profile same weight
    (election_network_rooted_ENTIRE_numeric_selection_SOURCE_weight_inventory_invariant kind (vertices.elements.length-1))
  have size : numericCycleProfileWeight profile=vertices.elements.length :=
    (numeric_cycle_profile_weight_invariant profile (actualPermutationNumericProfile vertices permutation) same.symm).trans
      (actual_permutation_numeric_profile_weight vertices permutation)
  refine normalized.trans (grouped.trans ?_)
  unfold electionNetworkRootedNumericSourceCount
  rw [size]


/-- ENTIRE independent original network body/actual rooted-child
population equals the full native guarded-source census for EVERY
original physical stock and ANY presentation of its actual inventory.
All real pins/owner allocations/return periods/whole child graphs and
literal rooted source cutoffs are retained, without a grammar oracle. -/
theorem election_network_rooted_ENTIRE_WHOLE_original_PHYSICAL_population_count_IS_genuine_ROOTED_SOURCE
    (kind : ElectionNetworkOriginalRootedBodyKind) {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    (electionNetworkOriginalRootedPopulationListing kind vertices permutation).elements.length=
      electionNetworkRootedNumericSourceCount kind profile :=
  (election_network_rooted_ENTIRE_WHOLE_original_population_IS_actual_ROOTED_SOURCE_histogram_SUM kind vertices permutation).trans
    (election_network_rooted_ENTIRE_actual_HISTOGRAM_source_sum_IS_ANY_original_PROFILE kind vertices permutation profile same)

noncomputable def electionNetworkOriginalRootedBodyCycleCoefficient (kind : ElectionNetworkOriginalRootedBodyKind)
    (profile : NumericCycleProfile) : Rat :=
  mkRat (electionNetworkOriginalRootedBodySourceCount kind profile : Int) (numericCycleCentralizerFactor profile)

/-- Exact normalized rooted population convolution. The complete base
cycle-binomial coefficient is cancelled with BOTH actual centralizers;
the remaining factor is the ENTIRE independent rooted owner kernel. -/
theorem election_network_rooted_ENTIRE_WHOLE_original_population_coefficient_IS_full_BASE_PRIVATE_kernel_convolution
    (kind : ElectionNetworkOriginalRootedBodyKind) (profile : NumericCycleProfile) :
    mkRat (electionNetworkRootedNumericSourceCount kind profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionNetworkOriginalRootedBodyCycleCoefficient kind (numericCycleSelectedProfile profile selected)*
          electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
            (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected))).sum := by
  unfold electionNetworkRootedNumericSourceCount
  rw [←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have cell := election_full_profile_ENTIRE_binomial_centralizer_integer_cell profile selected
    (electionNetworkOriginalRootedBodySourceCount kind (numericCycleSelectedProfile profile selected) : Int)
    (electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
      (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) : Int)
  rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
  simpa only [electionRMTSupportCycleBinomial,electionNetworkRootedNumericSelectionSourceWeight,
    Int.natCast_mul,Int.mul_assoc,electionNetworkOriginalRootedBodyCycleCoefficient,electionBlockTreeNormalizedPrivateSourceKernel] using cell

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionNetworkOriginalRootedBodyWordCoefficient (kind : ElectionNetworkOriginalRootedBodyKind)
    (word : List Nat) : Rat :=
  electionRMTNativeIndexWordValue (electionNetworkOriginalRootedBodySourceCount kind) word

theorem election_network_rooted_ENTIRE_original_BODY_WORD_coefficient_IS_profile
    (kind : ElectionNetworkOriginalRootedBodyKind) (profile : NumericCycleProfile) :
    electionNetworkOriginalRootedBodyWordCoefficient kind (unrestrictedCycleProfileWord profile)=
      electionNetworkOriginalRootedBodyCycleCoefficient kind profile := by
  unfold electionNetworkOriginalRootedBodyWordCoefficient electionRMTNativeIndexWordValue
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  have same : (standaloneUnlabeledWordProfile (unrestrictedCycleProfileWord profile) (unrestricted_profile_word_positive profile)).multiplicity=profile.multiplicity := by
    funext length
    exact unrestricted_profile_word_multiplicity profile length
  rw [election_network_rooted_ENTIRE_original_BODY_SOURCE_count_PROFILE_inventory_invariant kind _ _ same,
    numeric_centralizer_factor_profile_invariant _ _ same]
  rfl

noncomputable def electionNetworkOriginalRootedBodySpecificationDictionary (kind : ElectionNetworkOriginalRootedBodyKind)
    (bound : Nat) : ElectionRationalCycleTable :=
  electionRMTNativeIndexComponent bound (electionNetworkOriginalRootedBodySourceCount kind)

/-- The ACTUAL outer Compose item loop covers EVERY independent
original body key and the complete original rooted articulation input. -/
theorem election_network_rooted_ENTIRE_actual_SOURCE_COMPOSE_ALL_original_BODY_keys
    (kind : ElectionNetworkOriginalRootedBodyKind) (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionNetworkOriginalRootedBodySpecificationDictionary kind bound) (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord profile)=
      ((electionRationalCycleCompleteKeys bound).map (fun word => electionNetworkOriginalRootedBodyWordCoefficient kind word*
        electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
          (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_rational_cycle_ENTIRE_source_compose_FULL_get,
    ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤bound by rw [unrestricted_profile_word_weight];exact bounded)]
  unfold electionNetworkOriginalRootedBodySpecificationDictionary electionRMTNativeIndexComponent
  rw [election_rational_cycle_ENTIRE_clean_observation]
  unfold electionRationalCycleObservation
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word member
  have within := ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp member).1
  change electionNetworkOriginalRootedBodyWordCoefficient kind word*(if word.sum≤bound then _ else 0)=_
  rw [ite_eq_left within]

theorem election_network_rooted_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM
    (kind : ElectionNetworkOriginalRootedBodyKind) (profile : NumericCycleProfile) :
    mkRat (electionNetworkRootedNumericSourceCount kind profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionNetworkOriginalRootedBodyCycleCoefficient kind (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct (numericCycleProfileWeight profile)
            (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_network_rooted_ENTIRE_WHOLE_original_population_coefficient_IS_full_BASE_PRIVATE_kernel_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact congrArg (fun value => electionNetworkOriginalRootedBodyCycleCoefficient kind (numericCycleSelectedProfile profile selected)*value)
    (election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
      (numericCycleProfileWeight profile) profile (Nat.le_refl _) selected).symm

/-- ENTIRE actual pinned physical network-body/WHOLE rooted-child
population equals literal Compose with the ACTUAL original rooted
articulation source. ALL eleven S residuals, D assemblies and their
actual unfilled marked-private-vertex bodies are covered. Every base,
owner, pin, returned child graph, centralizer, default zero and sparse
collision remains; no rooted grammar or scalar model is assumed. -/
theorem election_network_rooted_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE
    (kind : ElectionNetworkOriginalRootedBodyKind) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
      (electionNetworkOriginalRootedBodySpecificationDictionary kind (numericCycleProfileWeight profile))
      (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)=
      mkRat (electionNetworkRootedNumericSourceCount kind profile : Int) (numericCycleCentralizerFactor profile) := by
  let bound := numericCycleProfileWeight profile
  let weight := fun word => electionNetworkOriginalRootedBodyWordCoefficient kind word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_network_rooted_ENTIRE_actual_SOURCE_COMPOSE_ALL_original_BODY_keys kind bound profile (Nat.le_refl _)]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile (Nat.le_refl _)) weight
    (by
      intro word member outside
      change electionNetworkOriginalRootedBodyWordCoefficient kind word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_network_rooted_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionNetworkOriginalRootedBodyWordCoefficient kind (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_= _
  rw [election_network_rooted_ENTIRE_original_BODY_WORD_coefficient_IS_profile]
  rfl

theorem election_network_rooted_ENTIRE_EVERY_original_PHYSICAL_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE
    (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    mkRat ((electionNetworkOriginalRootedPopulationListing kind vertices permutation).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))=
      electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
        (electionNetworkOriginalRootedBodySpecificationDictionary kind vertices.elements.length)
        (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_network_rooted_ENTIRE_WHOLE_original_PHYSICAL_population_count_IS_genuine_ROOTED_SOURCE kind vertices permutation
    (actualPermutationNumericProfile vertices permutation) rfl]
  have count := election_network_rooted_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE kind
    (actualPermutationNumericProfile vertices permutation)
  rw [actual_permutation_numeric_profile_weight] at count
  exact count.symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE (bound : Nat) :
    ElectionRationalCycleMinimumDegree 1 (electionBlockTreeActualRootedArticulationSource bound) := by
  have atom : ElectionRationalCycleMinimumDegree 1 electionRationalCycleX := by
    intro entry member
    change entry∈[([1],(1 : Rat))] at member
    have same := List.mem_singleton.mp member
    subst entry
    decide
  exact election_rational_cycle_ENTIRE_mul_minimum_degree bound 1 0 electionRationalCycleX
    (electionRationalCycleAllValidRootedResult (bound-1)) atom (fun entry _ => Nat.zero_le entry.fst.sum)

theorem election_network_rooted_ENTIRE_original_MD_source_POSITIVE_keys (bound : Nat) :
    ElectionRationalCyclePositiveKeys (electionOriginalMDScalarSourceIndex bound) :=
  election_rational_cycle_ENTIRE_exp0_positive_keys bound _
    (election_rational_cycle_ENTIRE_mset_exponent_positive_keys bound _
      (election_rmt_sparse_ENTIRE_native_component_positive_keys bound (electionOriginalNumericSResidualSourceEvaluator .d)) bound) bound

/-- The independently counted complete D body dictionary and ACTUAL
literal MSET source agree at ALL keys/observations, not a finite data
sample. All dictionary hypotheses are derived from the genuine loops. -/
theorem election_network_rooted_ENTIRE_original_D_BODY_dictionary_IS_literal_MD_source_observation
    (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionNetworkOriginalRootedBodySpecificationDictionary .dAssembly bound) observe=
      electionRationalCycleObservation (electionOriginalMDScalarSourceIndex bound) observe := by
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _
    (election_rmt_sparse_ENTIRE_native_component_unique bound _)
    (election_P_A_scalar_ENTIRE_literal_MD_source_UNIQUE bound)
    (election_rmt_sparse_ENTIRE_native_component_ordered bound _)
    (election_P_A_scalar_ENTIRE_literal_MD_source_ORDERED bound)
    (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _)
    (election_network_rooted_ENTIRE_original_MD_source_POSITIVE_keys bound)
    (election_rational_cycle_ENTIRE_clean_bounded bound _)
    (election_rational_cycle_ENTIRE_exp0_state_bounded bound _ bound) _ observe
  intro profile within
  rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound _
    (election_network_rooted_ENTIRE_original_BODY_SOURCE_count_PROFILE_inventory_invariant .dAssembly) profile,ite_eq_left within]
  exact (election_P_A_scalar_ENTIRE_literal_MD_source_ALL_original_D_ASSEMBLY_coefficient bound profile within).symm

theorem election_network_rooted_ENTIRE_original_POINTED_D_BODY_dictionary_IS_literal_MD_POINTED_SD_observation
    (bound : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionNetworkOriginalRootedBodySpecificationDictionary .pointedD bound) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound (electionOriginalMDScalarSourceIndex bound)
        (electionOriginalPointedSDSourceIndex bound)) observe := by
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _
    (election_rmt_sparse_ENTIRE_native_component_unique bound _)
    (election_rational_cycle_ENTIRE_mul_unique bound _ _)
    (election_rmt_sparse_ENTIRE_native_component_ordered bound _)
    (election_rational_cycle_ENTIRE_mul_ordered bound _ _)
    (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _)
    (election_rational_cycle_ENTIRE_mul_positive_keys bound _ _
      (election_network_rooted_ENTIRE_original_MD_source_POSITIVE_keys bound)
      (election_rmt_sparse_ENTIRE_native_component_positive_keys bound electionOriginalNumericPointedSDSourceCount))
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _) _ observe
  intro profile within
  rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound _
    (election_network_rooted_ENTIRE_original_BODY_SOURCE_count_PROFILE_inventory_invariant .pointedD) profile,ite_eq_left within]
  exact (election_D_pointing_ENTIRE_literal_MD_times_genuine_POINTED_S_D_IS_WHOLE_original_POINTED_D_count bound profile within).symm

/-- Original body source after actual rooted articulation substitution.
Pointed bodies retain their physical hole and decorate only ordinary
private slots with actual WHOLE rooted child graphs. -/
noncomputable def electionOriginalRootedNetworkBodySourceIndex (kind : ElectionNetworkOriginalRootedBodyKind)
    (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleCompose bound (electionNetworkOriginalRootedBodySpecificationDictionary kind bound)
    (electionBlockTreeActualRootedArticulationSource bound)

noncomputable def electionOriginalRootedMDSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMset bound (electionOriginalRootedNetworkBodySourceIndex (.series .d) bound)

/-- The WHOLE original rooted D population is literal MSET of the
genuine original rooted S-D operand at EVERY source key. Rooted
input positivity is derived from the actual p1*R producer. -/
theorem election_network_rooted_ENTIRE_WHOLE_original_D_source_IS_literal_MSET_rooted_S_D_getter
    (bound : Nat) (key : List Nat) :
    electionRationalCycleGet (electionOriginalRootedNetworkBodySourceIndex .dAssembly bound) key=
      electionRationalCycleGet (electionOriginalRootedMDSourceIndex bound) key := by
  have whole := election_network_rooted_ENTIRE_original_D_BODY_dictionary_IS_literal_MD_source_observation bound
    (fun word => electionRationalCycleObservation (electionRationalCyclePrefixProduct bound
      (electionBlockTreeActualRootedArticulationSource bound) word) (fun candidate => if candidate=key then 1 else 0))
  rw [←election_rational_cycle_ENTIRE_compose_observation,←election_rational_cycle_ENTIRE_compose_observation,
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _)] at whole
  exact whole.trans (election_rational_cycle_ENTIRE_literal_MSET_COMPOSE_get bound _ _
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) key)

/-- Complete independent rooted body/child populations satisfy the
actual literal marked MD product after rooted substitution. The
marked bare vertex is kept unfilled and its containing component has
the proved period ONE; EVERY other body vertex has its actual rooted
child population. No derivative formula is assumed. -/
theorem election_network_rooted_ENTIRE_WHOLE_original_POINTED_D_source_IS_literal_rooted_MD_times_HOLED_S_D_getter
    (bound : Nat) (key : List Nat) :
    electionRationalCycleGet (electionOriginalRootedNetworkBodySourceIndex .pointedD bound) key=
      electionRationalCycleGet (electionRationalCycleMul bound (electionOriginalRootedMDSourceIndex bound)
        (electionOriginalRootedNetworkBodySourceIndex .pointedSD bound)) key := by
  let inner := electionBlockTreeActualRootedArticulationSource bound
  let observe := fun candidate => if candidate=key then (1 : Rat) else 0
  have dictionaries := election_network_rooted_ENTIRE_original_POINTED_D_BODY_dictionary_IS_literal_MD_POINTED_SD_observation bound
    (fun word => electionRationalCycleObservation (electionRationalCyclePrefixProduct bound inner word) observe)
  rw [←election_rational_cycle_ENTIRE_compose_observation,←election_rational_cycle_ENTIRE_compose_observation] at dictionaries
  have product := election_rational_cycle_ENTIRE_compose_Cauchy_product_observation bound
    (electionOriginalMDScalarSourceIndex bound) (electionOriginalPointedSDSourceIndex bound) inner
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) observe
  have originalMD : ∀ obs,electionRationalCycleObservation
      (electionRationalCycleCompose bound (electionOriginalMDScalarSourceIndex bound) inner) obs=
      electionRationalCycleObservation (electionOriginalRootedMDSourceIndex bound) obs := by
    intro obs
    exact election_rational_cycle_ENTIRE_literal_MSET_COMPOSE_observation bound _ inner
      (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) obs
  have rewritten := election_rational_cycle_ENTIRE_mul_left_observation_congr bound _ _
    (electionRationalCycleCompose bound (electionOriginalPointedSDSourceIndex bound) inner) originalMD observe
  have all := dictionaries.trans (product.trans rewritten)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_compose_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _)] at all
  exact all

/-- ENTIRE original rooted D assembly population is the ACTUAL
literal MSET/rooted S-D getter, at EVERY original cycle profile. -/
theorem election_network_rooted_ENTIRE_original_D_BODY_CHILD_population_IS_literal_rooted_MD
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionOriginalRootedMDSourceIndex (numericCycleProfileWeight profile))
        (unrestrictedCycleProfileWord profile)=
      mkRat (electionNetworkRootedNumericSourceCount .dAssembly profile : Int) (numericCycleCentralizerFactor profile) :=
  (election_network_rooted_ENTIRE_WHOLE_original_D_source_IS_literal_MSET_rooted_S_D_getter
    (numericCycleProfileWeight profile) (unrestrictedCycleProfileWord profile)).symm.trans
    (election_network_rooted_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE .dAssembly profile)

/-- ENTIRE original unfilled-hole rooted D population is the literal
rooted MD times genuine rooted holed-S-D getter. The supplied eleven-
state dS_D iteration/caller still requires its independent loop join. -/
theorem election_network_rooted_ENTIRE_original_POINTED_D_BODY_CHILD_population_IS_literal_rooted_MD_times_HOLED_S_D
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleMul (numericCycleProfileWeight profile)
      (electionOriginalRootedMDSourceIndex (numericCycleProfileWeight profile))
      (electionOriginalRootedNetworkBodySourceIndex .pointedSD (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)=
      mkRat (electionNetworkRootedNumericSourceCount .pointedD profile : Int) (numericCycleCentralizerFactor profile) :=
  (election_network_rooted_ENTIRE_WHOLE_original_POINTED_D_source_IS_literal_rooted_MD_times_HOLED_S_D_getter
    (numericCycleProfileWeight profile) (unrestrictedCycleProfileWord profile)).symm.trans
    (election_network_rooted_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE .pointedD profile)

/-- EVERY whole original physical D body/rooted-child population
uses its actual literal MSET/rooted S-D source at physical order. -/
theorem election_network_rooted_ENTIRE_EVERY_original_PHYSICAL_D_BODY_CHILD_population_IS_literal_rooted_MD {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    mkRat ((electionNetworkOriginalRootedPopulationListing .dAssembly vertices permutation).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))=
      electionRationalCycleGet (electionOriginalRootedMDSourceIndex vertices.elements.length)
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) :=
  (election_network_rooted_ENTIRE_EVERY_original_PHYSICAL_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE .dAssembly vertices permutation).trans
    (election_network_rooted_ENTIRE_WHOLE_original_D_source_IS_literal_MSET_rooted_S_D_getter vertices.elements.length
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)))

/-- EVERY original physical rooted D population with its actual
unfilled marked private vertex has the literal rooted MD times
rooted holed-S-D getter at the complete actual physical inventory. -/
theorem election_network_rooted_ENTIRE_EVERY_original_PHYSICAL_POINTED_D_BODY_CHILD_population_IS_literal_rooted_MD_HOLED_SD {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    mkRat ((electionNetworkOriginalRootedPopulationListing .pointedD vertices permutation).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))=
      electionRationalCycleGet (electionRationalCycleMul vertices.elements.length
        (electionOriginalRootedMDSourceIndex vertices.elements.length)
        (electionOriginalRootedNetworkBodySourceIndex .pointedSD vertices.elements.length))
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) :=
  (election_network_rooted_ENTIRE_EVERY_original_PHYSICAL_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE .pointedD vertices permutation).trans
    (election_network_rooted_ENTIRE_WHOLE_original_POINTED_D_source_IS_literal_rooted_MD_times_HOLED_S_D_getter vertices.elements.length
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every actual owner column comes from a genuine returned private
fibre, and its actual base orbit supplies the missing parent vertex. -/
theorem election_network_cutoff_ENTIRE_EVERY_actual_OWNER_return_query_fits_JOINT_parent_MINUS_ONE
    {U I : Type} (vertices : FiniteListing U) (bases : FiniteListing I)
    (source : LabelIso U U) (target : LabelIso I I)
    (owner : ElectionSPActualEquivariantFunction source target) (orbit : PermutationOrbit target) :
    numericCycleProfileWeight (electionBlockTreeHistogramSourceColumn vertices bases source target
      (electionSPActualOwnerHistogramMatrix vertices source target owner) orbit)≤
        vertices.elements.length+bases.elements.length-1 := by
  let i := permutationOrbitRepresentative target orbit
  let fibre := electionSPActualFunctionFiberListing vertices source target owner i
  let action := electionSPActualFunctionFiberReturn source target owner i (finiteOrbitPeriod bases target orbit)
    (finite_orbit_period_exact bases target orbit).2.1
  have inventory := election_block_tree_profiles_ENTIRE_actual_private_return_IS_unrestricted_column
    vertices bases source target owner orbit i (permutation_orbit_representative_member target orbit)
      (finite_orbit_period_exact bases target orbit)
  have mass := numeric_cycle_profile_weight_invariant (actualPermutationNumericProfile fibre action)
    (electionBlockTreeHistogramSourceColumn vertices bases source target
      (electionSPActualOwnerHistogramMatrix vertices source target owner) orbit) inventory
  rw [actual_permutation_numeric_profile_weight] at mass
  have split := subset_and_complement_size vertices (fun v => owner.val v=i)
  have basePositive : 0<bases.elements.length := List.length_pos_of_mem (bases.complete i)
  change fibre.elements.length+_=vertices.elements.length at split
  omega

/-- Increasing either cutoff beyond the true joint parent order is
lossless for the ENTIRE guarded matrix sum. Unrealizable matrices are
retained and eliminated only by the proved complete owner grouping. -/
theorem election_network_cutoff_ENTIRE_WHOLE_guarded_MATRIX_source_operator_STABLE
    {U I : Type} (vertices : FiniteListing U) (bases : FiniteListing I)
    (source : LabelIso U U) (target : LabelIso I I) (first second : Nat)
    (firstFits : vertices.elements.length+bases.elements.length-1≤first)
    (secondFits : vertices.elements.length+bases.elements.length-1≤second) :
    electionBlockTreeHistogramSourceOperator vertices bases source target first=
      electionBlockTreeHistogramSourceOperator vertices bases source target second := by
  rw [←election_block_tree_profiles_ENTIRE_ALL_owner_sum_IS_guarded_source_operator,
    ←election_block_tree_profiles_ENTIRE_ALL_owner_sum_IS_guarded_source_operator]
  apply congrArg List.sum
  apply List.map_congr_left
  intro owner _
  unfold electionBlockTreeHistogramSourceWeight
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  have fits := election_network_cutoff_ENTIRE_EVERY_actual_OWNER_return_query_fits_JOINT_parent_MINUS_ONE
    vertices bases source target owner orbit
  rw [election_block_tree_child_source_ENTIRE_literal_rooted_SOURCE_getter_ALL_profiles,
    election_block_tree_child_source_ENTIRE_literal_rooted_SOURCE_getter_ALL_profiles,
    ite_eq_left (Nat.le_trans fits firstFits),ite_eq_left (Nat.le_trans fits secondFits)]

/-- Every selected-base normalized private kernel is stable at ALL
larger original parent cutoffs, without a nonempty-base premise. -/
theorem election_network_cutoff_ENTIRE_EVERY_selected_BASE_WHOLE_private_KERNEL_STABLE
    (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (bound : Nat) (bounded : numericCycleProfileWeight profile≤bound) :
    electionBlockTreeNormalizedPrivateSourceKernel (bound-1)
      (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)=
    electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
      (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) := by
  unfold electionBlockTreeNormalizedPrivateSourceKernel
  apply congrArg (fun count : Nat => mkRat (count : Int)
    (numericCycleCentralizerFactor (numericCycleRemainderProfile profile selected)))
  unfold electionBlockTreeNumericHistogramSourceOperator
  apply election_network_cutoff_ENTIRE_WHOLE_guarded_MATRIX_source_operator_STABLE
  all_goals
    rw [numeric_cycle_profile_vertex_weight,numeric_cycle_profile_vertex_weight,
      Nat.add_comm (numericCycleProfileWeight (numericCycleRemainderProfile profile selected)),
      numeric_selection_profile_weight_split]
  · omega
  · exact Nat.le_refl _

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete actual body/child allocation count retains every selected
base at any global cutoff containing the original physical population. -/
theorem election_network_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N
    (kind : ElectionNetworkOriginalRootedBodyKind) (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    mkRat (electionNetworkRootedNumericSourceCount kind profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionNetworkOriginalRootedBodyCycleCoefficient kind (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct bound
            (electionBlockTreeActualRootedArticulationSource bound)
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_network_rooted_ENTIRE_WHOLE_original_population_coefficient_IS_full_BASE_PRIVATE_kernel_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg (fun value => electionNetworkOriginalRootedBodyCycleCoefficient kind (numericCycleSelectedProfile profile selected)*value)
  exact ((election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
    bound profile bounded selected).trans
      (election_network_cutoff_ENTIRE_EVERY_selected_BASE_WHOLE_private_KERNEL_STABLE profile selected bound bounded)).symm

theorem election_network_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N
    (kind : ElectionNetworkOriginalRootedBodyKind) (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionNetworkOriginalRootedBodySpecificationDictionary kind bound)
      (electionBlockTreeActualRootedArticulationSource bound)) (unrestrictedCycleProfileWord profile)=
      mkRat (electionNetworkRootedNumericSourceCount kind profile : Int) (numericCycleCentralizerFactor profile) := by
  let weight := fun word => electionNetworkOriginalRootedBodyWordCoefficient kind word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_network_rooted_ENTIRE_actual_SOURCE_COMPOSE_ALL_original_BODY_keys kind bound profile bounded]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile bounded) weight
    (by
      intro word member outside
      change electionNetworkOriginalRootedBodyWordCoefficient kind word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_network_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N kind bound profile bounded]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionNetworkOriginalRootedBodyWordCoefficient kind (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_= _
  rw [election_network_rooted_ENTIRE_original_BODY_WORD_coefficient_IS_profile]
  rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- All fourteen genuine body kinds, ALL original profiles and ALL
cutoffs, including exact sparse overflow zero. -/
theorem election_network_cutoff_ENTIRE_ALL_original_BODY_CHILD_SOURCE_profiles_ALL_global_N
    (kind : ElectionNetworkOriginalRootedBodyKind) (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionOriginalRootedNetworkBodySourceIndex kind bound)
      (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat (electionNetworkRootedNumericSourceCount kind profile : Int) (numericCycleCentralizerFactor profile) else 0 := by
  change electionRationalCycleGet (electionRationalCycleCompose bound
    (electionNetworkOriginalRootedBodySpecificationDictionary kind bound)
    (electionBlockTreeActualRootedArticulationSource bound)) _=_
  by_cases bounded : numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left bounded]
    exact election_network_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N kind bound profile bounded
  · rw [ite_eq_right bounded,election_rational_cycle_ENTIRE_source_compose_FULL_get,
      unrestricted_profile_word_weight,ite_eq_right bounded]

/-- The literal sparse source getter counts the ENTIRE independent
original body/whole-child GRAPH population at EVERY cutoff and on EVERY
physical label stock; no larger-cutoff stability premise is assumed. -/
theorem election_network_cutoff_ENTIRE_EVERY_original_PHYSICAL_BODY_CHILD_population_ALL_global_N
    (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (bound : Nat) :
    electionRationalCycleGet (electionOriginalRootedNetworkBodySourceIndex kind bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      if vertices.elements.length≤bound then
        mkRat ((electionNetworkOriginalRootedPopulationListing kind vertices permutation).elements.length : Int)
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) else 0 := by
  rw [election_network_cutoff_ENTIRE_ALL_original_BODY_CHILD_SOURCE_profiles_ALL_global_N,
    actual_permutation_numeric_profile_weight,
    election_network_rooted_ENTIRE_WHOLE_original_PHYSICAL_population_count_IS_genuine_ROOTED_SOURCE kind vertices permutation
      (actualPermutationNumericProfile vertices permutation) rfl]

/-- The actual rooted MSET D source counts the same full D-body/child
population for every profile and every global cutoff. -/
theorem election_network_cutoff_ENTIRE_original_D_BODY_CHILD_literal_MD_ALL_profiles_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionOriginalRootedMDSourceIndex bound) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat (electionNetworkRootedNumericSourceCount .dAssembly profile : Int) (numericCycleCentralizerFactor profile) else 0 :=
  (election_network_rooted_ENTIRE_WHOLE_original_D_source_IS_literal_MSET_rooted_S_D_getter bound _).symm.trans
    (election_network_cutoff_ENTIRE_ALL_original_BODY_CHILD_SOURCE_profiles_ALL_global_N .dAssembly bound profile)

/-- The genuine unfilled private hole remains on its D body; all
ordinary body vertices have their actual whole rooted children. The
literal rooted marked-MD product counts exactly this population at ALL N. -/
theorem election_network_cutoff_ENTIRE_original_POINTED_D_BODY_CHILD_literal_MD_HOLED_SD_ALL_profiles_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleMul bound (electionOriginalRootedMDSourceIndex bound)
      (electionOriginalRootedNetworkBodySourceIndex .pointedSD bound)) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat (electionNetworkRootedNumericSourceCount .pointedD profile : Int) (numericCycleCentralizerFactor profile) else 0 :=
  (election_network_rooted_ENTIRE_WHOLE_original_POINTED_D_source_IS_literal_rooted_MD_times_HOLED_S_D_getter bound _).symm.trans
    (election_network_cutoff_ENTIRE_ALL_original_BODY_CHILD_SOURCE_profiles_ALL_global_N .pointedD bound profile)

/-- Exact all-order physical D population interpretation of the literal
rooted MD source, with complete centralizer and overflow cases. -/
theorem election_network_cutoff_ENTIRE_EVERY_PHYSICAL_D_BODY_CHILD_literal_MD_ALL_global_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat) :
    electionRationalCycleGet (electionOriginalRootedMDSourceIndex bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      if vertices.elements.length≤bound then
        mkRat ((electionNetworkOriginalRootedPopulationListing .dAssembly vertices permutation).elements.length : Int)
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) else 0 :=
  (election_network_rooted_ENTIRE_WHOLE_original_D_source_IS_literal_MSET_rooted_S_D_getter bound _).symm.trans
    (election_network_cutoff_ENTIRE_EVERY_original_PHYSICAL_BODY_CHILD_population_ALL_global_N .dAssembly vertices permutation bound)

/-- Exact all-order physical private-hole D population interpretation of
the literal rooted MD times rooted holed S-D source. -/
theorem election_network_cutoff_ENTIRE_EVERY_PHYSICAL_POINTED_D_BODY_CHILD_literal_MD_HOLED_SD_ALL_global_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat) :
    electionRationalCycleGet (electionRationalCycleMul bound (electionOriginalRootedMDSourceIndex bound)
      (electionOriginalRootedNetworkBodySourceIndex .pointedSD bound))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      if vertices.elements.length≤bound then
        mkRat ((electionNetworkOriginalRootedPopulationListing .pointedD vertices permutation).elements.length : Int)
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) else 0 :=
  (election_network_rooted_ENTIRE_WHOLE_original_POINTED_D_source_IS_literal_rooted_MD_times_HOLED_S_D_getter bound _).symm.trans
    (election_network_cutoff_ENTIRE_EVERY_original_PHYSICAL_BODY_CHILD_population_ALL_global_N .pointedD vertices permutation bound)

/-- Native integer extraction from the actual body/child source, with
ALL actual centralizer factors cancelled in the kernel, at every N. -/
theorem election_network_cutoff_ENTIRE_ALL_original_BODY_CHILD_SOURCE_native_INTEGER_extraction_ALL_global_N
    (kind : ElectionNetworkOriginalRootedBodyKind) (bound : Nat) (profile : NumericCycleProfile) :
    (electionRationalCycleGet (electionOriginalRootedNetworkBodySourceIndex kind bound)
      (unrestrictedCycleProfileWord profile)*(numericCycleCentralizerFactor profile : Rat)).floor.toNat=
      if numericCycleProfileWeight profile≤bound then electionNetworkRootedNumericSourceCount kind profile else 0 := by
  rw [election_network_cutoff_ENTIRE_ALL_original_BODY_CHILD_SOURCE_profiles_ALL_global_N]
  by_cases bounded : numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left bounded,ite_eq_left bounded,
      election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)),
      Rat.floor_intCast,Int.toNat_natCast]
  · rw [ite_eq_right bounded,ite_eq_right bounded,Rat.zero_mul]
    rfl

/-- Source integer extraction is the actual ENTIRE physical body/child
GRAPH population size at every containing cutoff; overflow is zero. -/
theorem election_network_cutoff_ENTIRE_EVERY_PHYSICAL_BODY_CHILD_SOURCE_native_INTEGER_population_ALL_global_N
    (kind : ElectionNetworkOriginalRootedBodyKind) {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (bound : Nat) :
    (electionRationalCycleGet (electionOriginalRootedNetworkBodySourceIndex kind bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) : Rat)).floor.toNat=
      if vertices.elements.length≤bound then
        (electionNetworkOriginalRootedPopulationListing kind vertices permutation).elements.length else 0 := by
  rw [election_network_cutoff_ENTIRE_ALL_original_BODY_CHILD_SOURCE_native_INTEGER_extraction_ALL_global_N,
    actual_permutation_numeric_profile_weight,
    election_network_rooted_ENTIRE_WHOLE_original_PHYSICAL_population_count_IS_genuine_ROOTED_SOURCE kind vertices permutation
      (actualPermutationNumericProfile vertices permutation) rfl]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Poles and private holes are actual guards labels. Their owner
fibres are singletons; only the original ordinary body labels carry children. -/
def electionNetworkProtectedPhysicalFrame {P U : Type} (frame : ElectionBlockTreePhysicalFrame U) :
    ElectionBlockTreePhysicalFrame (Sum P U) where
  base v := match v with | .inl _ => True | .inr u => frame.base u
  owner v := match v with
    | .inl p => ⟨.inl p,True.intro⟩
    | .inr u => ⟨.inr (frame.owner u).val,(frame.owner u).property⟩
  pins b := by
    rcases b with ⟨b,member⟩
    cases b with
    | inl p => rfl
    | inr u => exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val (frame.pins ⟨u,member⟩)))

def electionNetworkProtectedBaseLabels {P U : Type} (frame : ElectionBlockTreePhysicalFrame U) :
    LabelIso {v : Sum P U // (electionNetworkProtectedPhysicalFrame frame).base v}
      (Sum P {u : U // frame.base u}) where
  forward b := match b with | ⟨.inl p,_⟩ => .inl p | ⟨.inr u,member⟩ => .inr ⟨u,member⟩
  backward b := match b with | .inl p => ⟨.inl p,True.intro⟩ | .inr u => ⟨.inr u.val,u.property⟩
  left_inverse b := by rcases b with ⟨b,member⟩;cases b <;> rfl
  right_inverse b := by cases b <;> rfl

theorem election_network_assembly_ENTIRE_EVERY_protected_POLE_HOLE_fibre_SINGLETON
    {P U : Type} (frame : ElectionBlockTreePhysicalFrame U) (p : P)
    (v : ElectionBlockTreePhysicalFibre (electionNetworkProtectedPhysicalFrame frame) ⟨Sum.inl p,True.intro⟩) :
    v.val=Sum.inl p := by
  rcases v with ⟨v,owner⟩
  cases v with
  | inl q => exact congrArg Subtype.val owner
  | inr u => have impossible := congrArg Subtype.val owner;cases impossible

def electionNetworkProtectedOrdinaryFibreLabels {P U : Type} (frame : ElectionBlockTreePhysicalFrame U)
    (root : {u : U // frame.base u}) :
    LabelIso (ElectionBlockTreePhysicalFibre (electionNetworkProtectedPhysicalFrame frame)
      (⟨Sum.inr root.val,root.property⟩ : {v : Sum P U // (electionNetworkProtectedPhysicalFrame frame).base v}))
      (ElectionBlockTreePhysicalFibre frame root) := by
  refine {forward := ?_,backward := ?_,left_inverse := ?_,right_inverse := ?_}
  · intro v
    rcases v with ⟨v,owner⟩
    cases v with
    | inl p => have impossible := congrArg Subtype.val owner;cases impossible
    | inr u =>
      exact ⟨u,Subtype.ext (Sum.inr.inj (congrArg Subtype.val owner))⟩
  · intro v
    exact ⟨Sum.inr v.val,Subtype.ext (congrArg Sum.inr (congrArg Subtype.val v.property))⟩
  · intro v
    rcases v with ⟨v,owner⟩
    cases v with
    | inl p => have impossible := congrArg Subtype.val owner;cases impossible
    | inr u => rfl
  · intro v
    rfl

noncomputable def electionNetworkProtectedWholeChild {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (frame : ElectionBlockTreePhysicalFrame U)
    (children : ∀ root,RootSubsetGraph (ElectionBlockTreePhysicalFibre frame root) (fun _ => True))
    (root : {v : Sum P U // (electionNetworkProtectedPhysicalFrame frame).base v}) :
    RootSubsetGraph (ElectionBlockTreePhysicalFibre (electionNetworkProtectedPhysicalFrame frame) root) (fun _ => True) := by
  rcases root with ⟨root,member⟩
  cases root with
  | inl p =>
    refine ⟨(fun _ _ => False),?_,(fun _ => not_false),?_⟩
    · intro a b
      have same : a=b := Subtype.ext
        ((election_network_assembly_ENTIRE_EVERY_protected_POLE_HOLE_fibre_SINGLETON frame p a).trans
          (election_network_assembly_ENTIRE_EVERY_protected_POLE_HOLE_fibre_SINGLETON frame p b).symm)
      cases same
      exact Reach.refl
    · intro r _
      exact singleton_collapse (fun v => Subtype.ext
        ((election_network_assembly_ENTIRE_EVERY_protected_POLE_HOLE_fibre_SINGLETON frame p v).trans
          (election_network_assembly_ENTIRE_EVERY_protected_POLE_HOLE_fibre_SINGLETON frame p r).symm))
  | inr u =>
    exact electionEverywhereGraphTransport (electionNetworkProtectedOrdinaryFibreLabels frame ⟨u,member⟩).symm
      (subtypeListing (sumListing guards vertices) (fun v => (electionNetworkProtectedPhysicalFrame frame).owner v=⟨Sum.inr u,member⟩))
      (children ⟨u,member⟩)

/-- Actual guards extension of a genuine original body block with
its independent WHOLE all-valid rooted children, on their same stocks. -/
noncomputable def electionNetworkProtectedBlockGraft {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (frame : ElectionBlockTreePhysicalFrame U)
    (body : Sum P {u : U // frame.base u}→Sum P {u : U // frame.base u}→Prop)
    (proper : ElectionOriginalProperBlockCondition body)
    (first second : Sum P {u : U // frame.base u})
    (children : ∀ root,RootSubsetGraph (ElectionBlockTreePhysicalFibre frame root) (fun _ => True)) :
    ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame) where
  base := transportedRelation (electionNetworkProtectedBaseLabels frame).symm body
  baseOriginal := (election_physical_child_ENTIRE_original_block_relabel
    (sumListing guards (subtypeListing vertices frame.base))
    (subtypeListing (sumListing guards vertices) (electionNetworkProtectedPhysicalFrame frame).base)
    (electionNetworkProtectedBaseLabels frame).symm body first second).mpr proper
  child root := (electionNetworkProtectedWholeChild guards vertices frame children root).val
  childLoopless root := (electionNetworkProtectedWholeChild guards vertices frame children root).property.2.1
  childStrong root := (electionNetworkProtectedWholeChild guards vertices frame children root).property.1
  childValid root r := (electionNetworkProtectedWholeChild guards vertices frame children root).property.2.2 r True.intro

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionNetworkOriginalResidualClosingFlags : ElectionOriginalElevenResidual→Bool×Bool
  | .rap | .ras0 | .ras1 | .ra1 | .c => (true,false)
  | .rbp | .rbs0 | .rbs1 | .rb1 | .d => (false,true)
  | .e => (true,true)

theorem election_network_assembly_ENTIRE_EVERY_original_RESIDUAL_closing_choice_ACCEPTED
    (signature : Bool×Bool×Bool) (series promoteA promoteB survival : Bool)
    (residual : ElectionOriginalElevenResidual)
    (matched : ElectionOriginalElevenResidualQueriesMatch (electionOriginalNetworkClosureTag signature)
      series promoteA promoteB survival residual) :
    (if (electionNetworkOriginalResidualClosingFlags residual).1 then
      if (electionNetworkOriginalResidualClosingFlags residual).2 then signature.2.2 else signature.1
      else signature.2.1)=true := by
  rcases signature with ⟨a,b,c⟩
  cases residual <;> cases a <;> cases b <;> cases c <;>
    simp_all [electionNetworkOriginalResidualClosingFlags,ElectionOriginalElevenResidualQueriesMatch,
      electionOriginalNetworkClosureTag]

/-- The proper closed body is derived from the ACTUAL original graph
residual, rather than postulated as a rooted-constructor grammar premise. -/
theorem election_network_assembly_ENTIRE_EVERY_original_S_GRAPH_selected_CLOSURE_is_PROPER
    {A : Type} (graph : Sum (Fin 2) A→Sum (Fin 2) A→Prop) (residual : ElectionOriginalElevenResidual)
    (original : ElectionOriginalElevenGraphResidual graph residual) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure graph (Sum.inl 0) (Sum.inl 1)
      (electionNetworkOriginalResidualClosingFlags residual).1 (electionNetworkOriginalResidualClosingFlags residual).2) := by
  have selected := election_network_assembly_ENTIRE_EVERY_original_RESIDUAL_closing_choice_ACCEPTED
    (electionOriginalActualClosureSignature graph (Sum.inl 0) (Sum.inl 1))
    (electionOriginalElevenGraphSeriesBit graph) _ _ _ residual original
  have observed :
      (if (electionNetworkOriginalResidualClosingFlags residual).1 then
        if (electionNetworkOriginalResidualClosingFlags residual).2 then
          (electionOriginalActualClosureSignature graph (Sum.inl 0) (Sum.inl 1)).2.2
        else (electionOriginalActualClosureSignature graph (Sum.inl 0) (Sum.inl 1)).1
      else (electionOriginalActualClosureSignature graph (Sum.inl 0) (Sum.inl 1)).2.1)=
      decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure graph (Sum.inl 0) (Sum.inl 1)
        (electionNetworkOriginalResidualClosingFlags residual).1 (electionNetworkOriginalResidualClosingFlags residual).2)) := by
    cases residual <;> rfl
  rw [observed] at selected
  exact of_decide_eq_true selected

noncomputable def electionNetworkOriginalSeriesWholeClosedGraft {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=Fin 2) data.fst.physical) :=
  electionNetworkProtectedBlockGraft (finListing 2) vertices data.fst.physical
    (electionOriginalPoleClosure data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1)
      (electionNetworkOriginalResidualClosingFlags residual).1 (electionNetworkOriginalResidualClosingFlags residual).2)
    (election_network_assembly_ENTIRE_EVERY_original_S_GRAPH_selected_CLOSURE_is_PROPER _ residual data.snd.fst.down.property)
    (Sum.inl 0) (Sum.inl 1) data.snd.snd.val

/-- The ACTUAL whole graph, with its ACTUAL maximal proper body block,
compiled from the original fixed S graph and every whole rooted child. -/
noncomputable def electionNetworkOriginalSeriesWholeClosedGraph {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    ElectionBlockTreeOriginalMarkedGraph (Sum (Fin 2) U) :=
  electionBlockTreePhysicalCompile (sumListing (finListing 2) vertices)
    ⟨electionNetworkProtectedPhysicalFrame data.fst.physical,
      electionNetworkOriginalSeriesWholeClosedGraft vertices permutation residual data⟩

/-- Complete canonical recovery of EVERY protected physical frame,
EVERY original closed body arc and EVERY whole child GRAPH. The
extractor uses original actual block boundaries, not a source inverse. -/
theorem election_network_assembly_ENTIRE_ALL_original_S_BODY_CHILD_actual_GRAPH_canonical_RECOVERY
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    electionBlockTreeOriginalExtract (sumListing (finListing 2) vertices)
      (electionNetworkOriginalSeriesWholeClosedGraph vertices permutation residual data)=
      ⟨electionNetworkProtectedPhysicalFrame data.fst.physical,
        electionNetworkOriginalSeriesWholeClosedGraft vertices permutation residual data⟩ :=
  (electionBlockTreeWholeOriginalMarkedGraphGraftLabels (sumListing (finListing 2) vertices)).left_inverse _

/-- The induced actual marked base of the WHOLE compiled graph is
EXACTLY the selected pole closure of the original S body, arc for arc. -/
theorem election_network_assembly_ENTIRE_ALL_original_S_BODY_exact_WHOLE_GRAPH_BASE_restriction
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation)
    (a b : Sum (Fin 2) {u : U // data.fst.physical.base u}) :
    (electionNetworkOriginalSeriesWholeClosedGraph vertices permutation residual data).fst.val
      ((electionNetworkProtectedBaseLabels data.fst.physical).backward a).val
      ((electionNetworkProtectedBaseLabels data.fst.physical).backward b).val ↔
    electionOriginalPoleClosure data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1)
      (electionNetworkOriginalResidualClosingFlags residual).1 (electionNetworkOriginalResidualClosingFlags residual).2 a b := by
  have literal := election_block_tree_ENTIRE_independent_graft_BASE_restriction
    (electionNetworkProtectedPhysicalFrame data.fst.physical)
    (electionNetworkOriginalSeriesWholeClosedGraft vertices permutation residual data)
    ((electionNetworkProtectedBaseLabels data.fst.physical).backward a)
    ((electionNetworkProtectedBaseLabels data.fst.physical).backward b)
  simpa only [electionNetworkOriginalSeriesWholeClosedGraph,electionBlockTreePhysicalCompile,
    electionNetworkOriginalSeriesWholeClosedGraft,electionNetworkProtectedBlockGraft,transportedRelation,
    LabelIso.symm,LabelIso.right_inverse] using literal

/-- EVERY original ordinary body root retains its complete original
rooted child GRAPH on its SAME physical owner fibre. -/
theorem election_network_assembly_ENTIRE_ALL_original_S_BODY_WHOLE_actual_CHILD_restrictions
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation)
    (root : {u : U // data.fst.physical.base u}) (a b : ElectionBlockTreePhysicalFibre data.fst.physical root) :
    (electionNetworkOriginalSeriesWholeClosedGraph vertices permutation residual data).fst.val
      (Sum.inr a.val) (Sum.inr b.val) ↔ (data.snd.snd.val root).val a b := by
  have literal := election_block_tree_ENTIRE_independent_graft_CHILD_restriction
    (electionNetworkProtectedPhysicalFrame data.fst.physical)
    (electionNetworkOriginalSeriesWholeClosedGraft vertices permutation residual data)
    (⟨Sum.inr root.val,root.property⟩ : {v : Sum (Fin 2) U // (electionNetworkProtectedPhysicalFrame data.fst.physical).base v})
    ((electionNetworkProtectedOrdinaryFibreLabels data.fst.physical root).backward a)
    ((electionNetworkProtectedOrdinaryFibreLabels data.fst.physical root).backward b)
  exact literal

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionNetworkRemoveTwoPoleArcs {A : Type}
    (graph : Sum (Fin 2) A→Sum (Fin 2) A→Prop) (a b : Sum (Fin 2) A) : Prop :=
  graph a b ∧ ¬(a=Sum.inl 0 ∧ b=Sum.inl 1) ∧ ¬(a=Sum.inl 1 ∧ b=Sum.inl 0)

theorem election_network_assembly_ENTIRE_remove_added_POLE_arcs_recovers_original_BRANCH
    {A : Type} (graph : Sum (Fin 2) A→Sum (Fin 2) A→Prop)
    (noForward : ¬graph (Sum.inl 0) (Sum.inl 1)) (noBackward : ¬graph (Sum.inl 1) (Sum.inl 0))
    (forward backward : Bool) :
    electionNetworkRemoveTwoPoleArcs (electionOriginalPoleClosure graph (Sum.inl 0) (Sum.inl 1) forward backward)=graph := by
  funext a b
  apply propext
  constructor
  · rintro ⟨(edge | ⟨_,aa,bb⟩ | ⟨_,aa,bb⟩),noF,noB⟩
    · exact edge
    · exact False.elim (noF ⟨aa,bb⟩)
    · exact False.elim (noB ⟨aa,bb⟩)
  · intro edge
    refine ⟨Or.inl edge,?_,?_⟩
    · rintro ⟨rfl,rfl⟩
      exact noForward edge
    · rintro ⟨rfl,rfl⟩
      exact noBackward edge

/-- A graph-side body reader: restrict the actual assembled graph to
its actual marked block, keep its physical poles, and remove only the
two added pole arcs. It never reads the input body or any native tag. -/
noncomputable def electionNetworkOriginalSeriesRecoveredBody {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    Sum (Fin 2) {u : U // data.fst.physical.base u}→Sum (Fin 2) {u : U // data.fst.physical.base u}→Prop :=
  electionNetworkRemoveTwoPoleArcs (fun a b =>
    (electionNetworkOriginalSeriesWholeClosedGraph vertices permutation residual data).fst.val
      ((electionNetworkProtectedBaseLabels data.fst.physical).backward a).val
      ((electionNetworkProtectedBaseLabels data.fst.physical).backward b).val)

/-- ENTIRE original S-body GRAPH is recovered, before taking a native
classification or a source coefficient. Every original arc is retained. -/
theorem election_network_assembly_ENTIRE_ALL_original_S_WHOLE_GRAPH_recovers_ENTIRE_original_BODY
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    electionNetworkOriginalSeriesRecoveredBody vertices permutation residual data=data.snd.fst.down.val.val.val := by
  have literal : (fun a b =>
      (electionNetworkOriginalSeriesWholeClosedGraph vertices permutation residual data).fst.val
        ((electionNetworkProtectedBaseLabels data.fst.physical).backward a).val
        ((electionNetworkProtectedBaseLabels data.fst.physical).backward b).val)=
      electionOriginalPoleClosure data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1)
        (electionNetworkOriginalResidualClosingFlags residual).1 (electionNetworkOriginalResidualClosingFlags residual).2 :=
    funext (fun a => funext (fun b => propext
      (election_network_assembly_ENTIRE_ALL_original_S_BODY_exact_WHOLE_GRAPH_BASE_restriction vertices permutation residual data a b)))
  unfold electionNetworkOriginalSeriesRecoveredBody
  rw [literal]
  exact election_network_assembly_ENTIRE_remove_added_POLE_arcs_recovers_original_BRANCH _
    data.snd.fst.down.val.val.property.2.2.2.1 data.snd.fst.down.val.val.property.2.2.2.2 _ _

/-- Actual reconstructed body has the SAME COMPLETE native finite
code as its original S graph, including every promotion/survival query. -/
theorem election_network_assembly_ENTIRE_ALL_original_S_WHOLE_GRAPH_recovered_BODY_has_SAME_FULL_NATIVE_CODE
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    electionOriginalBlockFiniteCode (electionNetworkOriginalSeriesRecoveredBody vertices permutation residual data) (Sum.inl 0) (Sum.inl 1)=
      electionOriginalBlockFiniteCode data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1) := by
  rw [election_network_assembly_ENTIRE_ALL_original_S_WHOLE_GRAPH_recovers_ENTIRE_original_BODY]

/-- The precise original ELEVEN native output is DERIVED on the
reconstructed body of the actual WHOLE graph, never assumed on it. -/
theorem election_network_assembly_ENTIRE_ALL_original_S_WHOLE_GRAPH_recovered_BODY_returns_exact_NATIVE_RESIDUAL
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    electionOriginalElevenNativeClassify
      (electionOriginalBlockFiniteCode (electionNetworkOriginalSeriesRecoveredBody vertices permutation residual data) (Sum.inl 0) (Sum.inl 1))
      (electionOriginalElevenGraphSeriesBit (electionNetworkOriginalSeriesRecoveredBody vertices permutation residual data))=some residual := by
  rw [election_network_assembly_ENTIRE_ALL_original_S_WHOLE_GRAPH_recovers_ENTIRE_original_BODY]
  exact (election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate
    (subtypeListing vertices data.fst.physical.base) data.snd.fst.down.val.val.val residual).mpr data.snd.fst.down.property

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual private hole is a THIRD protected physical label,
separate from BOTH poles and all ordinary child-carrying body vertices. -/
def electionNetworkPoleHoleLabels {A : Type} :
    LabelIso (Sum (Fin 2) (Option A)) (Sum (Option (Fin 2)) A) where
  forward a := match a with
    | .inl p => .inl (some p)
    | .inr none => .inl none
    | .inr (some a) => .inr a
  backward a := match a with
    | .inl (some p) => .inl p
    | .inl none => .inr none
    | .inr a => .inr (some a)
  left_inverse a := by cases a with | inl p => rfl | inr a => cases a <;> rfl
  right_inverse a := by cases a with | inl p => cases p <;> rfl | inr a => rfl

noncomputable def electionNetworkOriginalHoledSDWholeClosedGraft {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=Option (Fin 2)) data.fst.physical) :=
  electionNetworkProtectedBlockGraft (optionListing (finListing 2)) vertices data.fst.physical
    (transportedRelation electionNetworkPoleHoleLabels
      (electionOriginalPoleClosure data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1) false true))
    ((election_physical_child_ENTIRE_original_block_relabel
      (sumListing (finListing 2) (optionListing (subtypeListing vertices data.fst.physical.base)))
      (sumListing (optionListing (finListing 2)) (subtypeListing vertices data.fst.physical.base))
      electionNetworkPoleHoleLabels _ (Sum.inl 0) (Sum.inl 1)).mpr
        (election_network_assembly_ENTIRE_EVERY_original_S_GRAPH_selected_CLOSURE_is_PROPER _ .d data.snd.fst.down.property))
    (Sum.inl (some 0)) (Sum.inl (some 1)) data.snd.snd.val

/-- Actual closed graph with its marked original D body and its
literal unfilled private hole, built from the genuine pointed population. -/
noncomputable def electionNetworkOriginalHoledSDWholeClosedGraph {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    ElectionBlockTreeOriginalMarkedGraph (Sum (Option (Fin 2)) U) :=
  electionBlockTreePhysicalCompile (sumListing (optionListing (finListing 2)) vertices)
    ⟨electionNetworkProtectedPhysicalFrame data.fst.physical,
      electionNetworkOriginalHoledSDWholeClosedGraft vertices permutation data⟩

theorem election_network_assembly_ENTIRE_original_HOLED_SD_BODY_CHILD_actual_GRAPH_canonical_RECOVERY
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    electionBlockTreeOriginalExtract (sumListing (optionListing (finListing 2)) vertices)
      (electionNetworkOriginalHoledSDWholeClosedGraph vertices permutation data)=
      ⟨electionNetworkProtectedPhysicalFrame data.fst.physical,
        electionNetworkOriginalHoledSDWholeClosedGraft vertices permutation data⟩ :=
  (electionBlockTreeWholeOriginalMarkedGraphGraftLabels (sumListing (optionListing (finListing 2)) vertices)).left_inverse _

theorem election_network_assembly_ENTIRE_original_HOLED_SD_exact_WHOLE_GRAPH_BASE_restriction
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation)
    (a b : Sum (Fin 2) (Option {u : U // data.fst.physical.base u})) :
    (electionNetworkOriginalHoledSDWholeClosedGraph vertices permutation data).fst.val
      ((electionNetworkProtectedBaseLabels data.fst.physical).backward (electionNetworkPoleHoleLabels.forward a)).val
      ((electionNetworkProtectedBaseLabels data.fst.physical).backward (electionNetworkPoleHoleLabels.forward b)).val ↔
      electionOriginalPoleClosure data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1) false true a b := by
  have literal := election_block_tree_ENTIRE_independent_graft_BASE_restriction
    (electionNetworkProtectedPhysicalFrame data.fst.physical)
    (electionNetworkOriginalHoledSDWholeClosedGraft vertices permutation data)
    ((electionNetworkProtectedBaseLabels data.fst.physical).backward (electionNetworkPoleHoleLabels.forward a))
    ((electionNetworkProtectedBaseLabels data.fst.physical).backward (electionNetworkPoleHoleLabels.forward b))
  simpa only [electionNetworkOriginalHoledSDWholeClosedGraph,electionBlockTreePhysicalCompile,
    electionNetworkOriginalHoledSDWholeClosedGraft,electionNetworkProtectedBlockGraft,transportedRelation,
    LabelIso.symm,LabelIso.right_inverse,LabelIso.left_inverse] using literal

noncomputable def electionNetworkOriginalHoledSDRecoveredBody {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    Sum (Fin 2) (Option {u : U // data.fst.physical.base u})→Sum (Fin 2) (Option {u : U // data.fst.physical.base u})→Prop :=
  electionNetworkRemoveTwoPoleArcs (fun a b =>
    (electionNetworkOriginalHoledSDWholeClosedGraph vertices permutation data).fst.val
      ((electionNetworkProtectedBaseLabels data.fst.physical).backward (electionNetworkPoleHoleLabels.forward a)).val
      ((electionNetworkProtectedBaseLabels data.fst.physical).backward (electionNetworkPoleHoleLabels.forward b)).val)

theorem election_network_assembly_ENTIRE_original_HOLED_SD_WHOLE_GRAPH_recovers_ENTIRE_original_BODY
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    electionNetworkOriginalHoledSDRecoveredBody vertices permutation data=data.snd.fst.down.val.val.val := by
  have literal : (fun a b =>
      (electionNetworkOriginalHoledSDWholeClosedGraph vertices permutation data).fst.val
        ((electionNetworkProtectedBaseLabels data.fst.physical).backward (electionNetworkPoleHoleLabels.forward a)).val
        ((electionNetworkProtectedBaseLabels data.fst.physical).backward (electionNetworkPoleHoleLabels.forward b)).val)=
      electionOriginalPoleClosure data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1) false true :=
    funext (fun a => funext (fun b => propext
      (election_network_assembly_ENTIRE_original_HOLED_SD_exact_WHOLE_GRAPH_BASE_restriction vertices permutation data a b)))
  unfold electionNetworkOriginalHoledSDRecoveredBody
  rw [literal]
  exact election_network_assembly_ENTIRE_remove_added_POLE_arcs_recovers_original_BRANCH _
    data.snd.fst.down.val.val.property.2.2.2.1 data.snd.fst.down.val.val.property.2.2.2.2 false true

theorem election_network_assembly_ENTIRE_original_HOLED_SD_WHOLE_GRAPH_recovered_BODY_has_SAME_FULL_NATIVE_CODE
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    electionOriginalBlockFiniteCode (electionNetworkOriginalHoledSDRecoveredBody vertices permutation data) (Sum.inl 0) (Sum.inl 1)=
      electionOriginalBlockFiniteCode data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1) := by
  rw [election_network_assembly_ENTIRE_original_HOLED_SD_WHOLE_GRAPH_recovers_ENTIRE_original_BODY]

theorem election_network_assembly_ENTIRE_original_HOLED_SD_WHOLE_GRAPH_recovered_BODY_returns_exact_NATIVE_D
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    electionOriginalElevenNativeClassify
      (electionOriginalBlockFiniteCode (electionNetworkOriginalHoledSDRecoveredBody vertices permutation data) (Sum.inl 0) (Sum.inl 1))
      (electionOriginalElevenGraphSeriesBit (electionNetworkOriginalHoledSDRecoveredBody vertices permutation data))=some .d := by
  rw [election_network_assembly_ENTIRE_original_HOLED_SD_WHOLE_GRAPH_recovers_ENTIRE_original_BODY]
  exact (election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate
    (optionListing (subtypeListing vertices data.fst.physical.base)) data.snd.fst.down.val.val.val .d).mpr data.snd.fst.down.property

/-- The distinguished physical private hole is literally UNFILLED:
its owner fibre consists of that same hole vertex alone. -/
theorem election_network_assembly_ENTIRE_original_HOLED_SD_actual_PRIVATE_HOLE_stays_UNFILLED
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation)
    (v : ElectionBlockTreePhysicalFibre (electionNetworkProtectedPhysicalFrame data.fst.physical)
      (⟨Sum.inl none,True.intro⟩ : {v : Sum (Option (Fin 2)) U // (electionNetworkProtectedPhysicalFrame data.fst.physical).base v})) :
    v.val=Sum.inl none :=
  election_network_assembly_ENTIRE_EVERY_protected_POLE_HOLE_fibre_SINGLETON data.fst.physical none v

/-- All ordinary root fibres retain their complete independent child
GRAPH, while the private hole and both poles receive none. -/
theorem election_network_assembly_ENTIRE_original_HOLED_SD_WHOLE_actual_CHILD_restrictions
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation)
    (root : {u : U // data.fst.physical.base u}) (a b : ElectionBlockTreePhysicalFibre data.fst.physical root) :
    (electionNetworkOriginalHoledSDWholeClosedGraph vertices permutation data).fst.val
      (Sum.inr a.val) (Sum.inr b.val) ↔ (data.snd.snd.val root).val a b := by
  have literal := election_block_tree_ENTIRE_independent_graft_CHILD_restriction
    (electionNetworkProtectedPhysicalFrame data.fst.physical)
    (electionNetworkOriginalHoledSDWholeClosedGraft vertices permutation data)
    (⟨Sum.inr root.val,root.property⟩ : {v : Sum (Option (Fin 2)) U // (electionNetworkProtectedPhysicalFrame data.fst.physical).base v})
    ((electionNetworkProtectedOrdinaryFibreLabels data.fst.physical root).backward a)
    ((electionNetworkProtectedOrdinaryFibreLabels data.fst.physical root).backward b)
  exact literal

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_network_assembly_ENTIRE_protected_FRAME_preserves_ALL_original_coordinates
    {P U : Type} (first second : ElectionBlockTreePhysicalFrame U)
    (same : electionNetworkProtectedPhysicalFrame (P:=P) first=electionNetworkProtectedPhysicalFrame second) : first=second := by
  rcases first with ⟨base,owner,pins⟩
  rcases second with ⟨otherBase,otherOwner,otherPins⟩
  have bases : base=otherBase := funext (fun u =>
    congrArg (fun frame : ElectionBlockTreePhysicalFrame (Sum P U) => frame.base (Sum.inr u)) same)
  cases bases
  have owners : owner=otherOwner := by
    funext u
    apply Subtype.ext
    exact Sum.inr.inj (congrArg (fun frame : ElectionBlockTreePhysicalFrame (Sum P U) =>
      (frame.owner (Sum.inr u)).val) same)
  cases owners
  rfl

theorem election_network_assembly_ENTIRE_ALL_original_S_BODY_CHILD_WHOLE_GRAPH_compiler_INJECTIVE
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (first second : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation)
    (same : electionNetworkOriginalSeriesWholeClosedGraph vertices permutation residual first=
      electionNetworkOriginalSeriesWholeClosedGraph vertices permutation residual second) : first=second := by
  have extracted := congrArg (electionBlockTreeOriginalExtract (sumListing (finListing 2) vertices)) same
  rw [election_network_assembly_ENTIRE_ALL_original_S_BODY_CHILD_actual_GRAPH_canonical_RECOVERY,
    election_network_assembly_ENTIRE_ALL_original_S_BODY_CHILD_actual_GRAPH_canonical_RECOVERY] at extracted
  have physical := election_network_assembly_ENTIRE_protected_FRAME_preserves_ALL_original_coordinates
    first.fst.physical second.fst.physical (congrArg Sigma.fst extracted)
  rcases first with ⟨frame,body,children⟩
  rcases second with ⟨other,otherBody,otherChildren⟩
  have frames : frame=other := by
    cases frame
    cases other
    cases physical
    rfl
  cases frames
  apply congrArg (fun pair => (⟨frame,pair⟩ : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation))
  apply Prod.ext
  · have bodySame := congrArg (fun graph : ElectionBlockTreeOriginalMarkedGraph (Sum (Fin 2) U) =>
      electionNetworkRemoveTwoPoleArcs (fun a b => graph.fst.val
        ((electionNetworkProtectedBaseLabels frame.physical).backward a).val
        ((electionNetworkProtectedBaseLabels frame.physical).backward b).val)) same
    change electionNetworkOriginalSeriesRecoveredBody vertices permutation residual ⟨frame,body,children⟩=
      electionNetworkOriginalSeriesRecoveredBody vertices permutation residual ⟨frame,otherBody,otherChildren⟩ at bodySame
    rw [election_network_assembly_ENTIRE_ALL_original_S_WHOLE_GRAPH_recovers_ENTIRE_original_BODY,
      election_network_assembly_ENTIRE_ALL_original_S_WHOLE_GRAPH_recovers_ENTIRE_original_BODY] at bodySame
    apply ULift.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact bodySame
  · apply Subtype.ext
    funext root
    apply Subtype.ext
    funext a b
    apply propext
    exact (election_network_assembly_ENTIRE_ALL_original_S_BODY_WHOLE_actual_CHILD_restrictions vertices permutation residual
      ⟨frame,body,children⟩ root a b).symm.trans
      ((Iff.of_eq (congrArg (fun graph : ElectionBlockTreeOriginalMarkedGraph (Sum (Fin 2) U) =>
        graph.fst.val (Sum.inr a.val) (Sum.inr b.val)) same)).trans
          (election_network_assembly_ENTIRE_ALL_original_S_BODY_WHOLE_actual_CHILD_restrictions vertices permutation residual
            ⟨frame,otherBody,otherChildren⟩ root a b))

theorem election_network_assembly_ENTIRE_original_HOLED_SD_BODY_CHILD_WHOLE_GRAPH_compiler_INJECTIVE
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (first second : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation)
    (same : electionNetworkOriginalHoledSDWholeClosedGraph vertices permutation first=
      electionNetworkOriginalHoledSDWholeClosedGraph vertices permutation second) : first=second := by
  have extracted := congrArg (electionBlockTreeOriginalExtract (sumListing (optionListing (finListing 2)) vertices)) same
  rw [election_network_assembly_ENTIRE_original_HOLED_SD_BODY_CHILD_actual_GRAPH_canonical_RECOVERY,
    election_network_assembly_ENTIRE_original_HOLED_SD_BODY_CHILD_actual_GRAPH_canonical_RECOVERY] at extracted
  have physical := election_network_assembly_ENTIRE_protected_FRAME_preserves_ALL_original_coordinates
    first.fst.physical second.fst.physical (congrArg Sigma.fst extracted)
  rcases first with ⟨frame,body,children⟩
  rcases second with ⟨other,otherBody,otherChildren⟩
  have frames : frame=other := by
    cases frame
    cases other
    cases physical
    rfl
  cases frames
  apply congrArg (fun pair => (⟨frame,pair⟩ : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation))
  apply Prod.ext
  · have bodySame := congrArg (fun graph : ElectionBlockTreeOriginalMarkedGraph (Sum (Option (Fin 2)) U) =>
      electionNetworkRemoveTwoPoleArcs (fun a b => graph.fst.val
        ((electionNetworkProtectedBaseLabels frame.physical).backward (electionNetworkPoleHoleLabels.forward a)).val
        ((electionNetworkProtectedBaseLabels frame.physical).backward (electionNetworkPoleHoleLabels.forward b)).val)) same
    change electionNetworkOriginalHoledSDRecoveredBody vertices permutation ⟨frame,body,children⟩=
      electionNetworkOriginalHoledSDRecoveredBody vertices permutation ⟨frame,otherBody,otherChildren⟩ at bodySame
    rw [election_network_assembly_ENTIRE_original_HOLED_SD_WHOLE_GRAPH_recovers_ENTIRE_original_BODY,
      election_network_assembly_ENTIRE_original_HOLED_SD_WHOLE_GRAPH_recovers_ENTIRE_original_BODY] at bodySame
    apply ULift.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact bodySame
  · apply Subtype.ext
    funext root
    apply Subtype.ext
    funext a b
    apply propext
    exact (election_network_assembly_ENTIRE_original_HOLED_SD_WHOLE_actual_CHILD_restrictions vertices permutation
      ⟨frame,body,children⟩ root a b).symm.trans
      ((Iff.of_eq (congrArg (fun graph : ElectionBlockTreeOriginalMarkedGraph (Sum (Option (Fin 2)) U) =>
        graph.fst.val (Sum.inr a.val) (Sum.inr b.val)) same)).trans
          (election_network_assembly_ENTIRE_original_HOLED_SD_WHOLE_actual_CHILD_restrictions vertices permutation
            ⟨frame,otherBody,otherChildren⟩ root a b))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionNetworkProtectedAction {P U : Type} (permutation : LabelIso U U) :
    LabelIso (Sum P U) (Sum P U) where
  forward v := match v with | .inl p => .inl p | .inr u => .inr (permutation.forward u)
  backward v := match v with | .inl p => .inl p | .inr u => .inr (permutation.backward u)
  left_inverse v := by cases v <;> simp only [permutation.left_inverse]
  right_inverse v := by cases v <;> simp only [permutation.right_inverse]

def electionNetworkProtectedFixedFrame {P U : Type} (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    ElectionBlockTreeFixedPhysicalFrame (electionNetworkProtectedAction (P:=P) permutation) where
  physical := electionNetworkProtectedPhysicalFrame frame.physical
  baseInvariant v := by cases v with | inl p => exact Iff.rfl | inr u => exact frame.baseInvariant u
  ownerCovariant v := by cases v with | inl p => rfl | inr u => exact congrArg Sum.inr (frame.ownerCovariant u)

theorem election_network_covariance_ENTIRE_EVERY_original_WHOLE_child_GRAPH_covariance
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (children : ElectionBlockTreeFixedWholeChildSection vertices permutation frame)
    (root : {u : U // frame.physical.base u}) (a b : ElectionBlockTreePhysicalFibre frame.physical root) :
    (children.val root).val a b↔
      (children.val ((electionBlockTreeFixedBasePermutation permutation frame).forward root)).val
        ((electionBlockTreeFixedChildStepLabels permutation frame root).forward a)
        ((electionBlockTreeFixedChildStepLabels permutation frame root).forward b) := by
  have same := congrArg Subtype.val (children.property root)
  have coordinates := congrArg (fun H => H
    ((electionBlockTreeFixedChildStepLabels permutation frame root).forward a)
    ((electionBlockTreeFixedChildStepLabels permutation frame root).forward b)) same
  exact ((transportedRelationIso (electionBlockTreeFixedChildStepLabels permutation frame root) (children.val root).val).edge_iff a b).trans
    (Iff.of_eq coordinates)

/-- The original and protected ordinary child actions commute on
EVERY full physical owner-fibre label, not only on its root or code. -/
theorem election_network_covariance_ENTIRE_protected_ordinary_CHILD_step_coordinates
    {P U : Type} (permutation : LabelIso U U) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (root : {u : U // frame.physical.base u})
    (v : ElectionBlockTreePhysicalFibre (electionNetworkProtectedPhysicalFrame frame.physical)
      (⟨Sum.inr root.val,root.property⟩ : {v : Sum P U // (electionNetworkProtectedPhysicalFrame frame.physical).base v})) :
    (electionNetworkProtectedOrdinaryFibreLabels frame.physical ((electionBlockTreeFixedBasePermutation permutation frame).forward root)).forward
      ((electionBlockTreeFixedChildStepLabels (electionNetworkProtectedAction permutation)
        (electionNetworkProtectedFixedFrame permutation frame) ⟨Sum.inr root.val,root.property⟩).forward v)=
    (electionBlockTreeFixedChildStepLabels permutation frame root).forward
      ((electionNetworkProtectedOrdinaryFibreLabels frame.physical root).forward v) := by
  rcases v with ⟨v,owner⟩
  cases v with
  | inl p => have impossible := congrArg Subtype.val owner;cases impossible
  | inr u => rfl

/-- WHOLE protected body/child covariance is derived from the actual
body fixedness and EVERY ordinary whole-child graph covariance. Both
poles and actual private holes retain their singleton physical fibres. -/
theorem election_network_covariance_ENTIRE_protected_WHOLE_GRAFT_from_original_BODY_and_ALL_CHILDREN
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (body : Sum P {u : U // frame.physical.base u}→Sum P {u : U // frame.physical.base u}→Prop)
    (proper : ElectionOriginalProperBlockCondition body)
    (first second : Sum P {u : U // frame.physical.base u})
    (fixed : PermutationInvariant (electionNetworkProtectedAction (electionBlockTreeFixedBasePermutation permutation frame)) body)
    (children : ElectionBlockTreeFixedWholeChildSection vertices permutation frame) :
    ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
      (electionNetworkProtectedFixedFrame permutation frame)
      (electionNetworkProtectedBlockGraft guards vertices frame.physical body proper first second children.val) := by
  constructor
  · intro a b
    change body ((electionNetworkProtectedBaseLabels frame.physical).forward a)
      ((electionNetworkProtectedBaseLabels frame.physical).forward b)↔_
    have coordinates (v : {v : Sum P U // (electionNetworkProtectedPhysicalFrame frame.physical).base v}) :
        (electionNetworkProtectedBaseLabels frame.physical).forward
          ((electionBlockTreeFixedBasePermutation (electionNetworkProtectedAction permutation)
            (electionNetworkProtectedFixedFrame permutation frame)).forward v)=
        (electionNetworkProtectedAction (electionBlockTreeFixedBasePermutation permutation frame)).forward
          ((electionNetworkProtectedBaseLabels frame.physical).forward v) := by
      rcases v with ⟨v,member⟩
      cases v <;> rfl
    change _↔body ((electionNetworkProtectedBaseLabels frame.physical).forward _)
      ((electionNetworkProtectedBaseLabels frame.physical).forward _)
    have ca := coordinates a
    have cb := coordinates b
    exact (fixed _ _).trans (Iff.of_eq
      ((congrArg (fun value => body value
        ((electionNetworkProtectedAction (electionBlockTreeFixedBasePermutation permutation frame)).forward
          ((electionNetworkProtectedBaseLabels frame.physical).forward b))) ca.symm).trans
        (congrArg (fun value => body
          ((electionNetworkProtectedBaseLabels frame.physical).forward
            ((electionBlockTreeFixedBasePermutation (electionNetworkProtectedAction permutation)
              (electionNetworkProtectedFixedFrame permutation frame)).forward a)) value) cb.symm)))
  · intro root a b
    rcases root with ⟨root,member⟩
    cases root with
    | inl p => exact Iff.rfl
    | inr u =>
      change (children.val ⟨u,member⟩).val
        ((electionNetworkProtectedOrdinaryFibreLabels frame.physical ⟨u,member⟩).forward a)
        ((electionNetworkProtectedOrdinaryFibreLabels frame.physical ⟨u,member⟩).forward b)↔_
      have law := election_network_covariance_ENTIRE_EVERY_original_WHOLE_child_GRAPH_covariance
        vertices permutation frame children ⟨u,member⟩
        ((electionNetworkProtectedOrdinaryFibreLabels frame.physical ⟨u,member⟩).forward a)
        ((electionNetworkProtectedOrdinaryFibreLabels frame.physical ⟨u,member⟩).forward b)
      change _↔(children.val ((electionBlockTreeFixedBasePermutation permutation frame).forward ⟨u,member⟩)).val
        ((electionNetworkProtectedOrdinaryFibreLabels frame.physical ((electionBlockTreeFixedBasePermutation permutation frame).forward ⟨u,member⟩)).forward
          ((electionBlockTreeFixedChildStepLabels (electionNetworkProtectedAction permutation)
            (electionNetworkProtectedFixedFrame permutation frame) ⟨Sum.inr u,member⟩).forward a))
        ((electionNetworkProtectedOrdinaryFibreLabels frame.physical ((electionBlockTreeFixedBasePermutation permutation frame).forward ⟨u,member⟩)).forward
          ((electionBlockTreeFixedChildStepLabels (electionNetworkProtectedAction permutation)
            (electionNetworkProtectedFixedFrame permutation frame) ⟨Sum.inr u,member⟩).forward b))
      have aa := election_network_covariance_ENTIRE_protected_ordinary_CHILD_step_coordinates permutation frame ⟨u,member⟩ a
      have bb := election_network_covariance_ENTIRE_protected_ordinary_CHILD_step_coordinates permutation frame ⟨u,member⟩ b
      exact law.trans (Iff.of_eq
        ((congrArg (fun value =>
          (children.val ((electionBlockTreeFixedBasePermutation permutation frame).forward ⟨u,member⟩)).val value
            ((electionBlockTreeFixedChildStepLabels permutation frame ⟨u,member⟩).forward
              ((electionNetworkProtectedOrdinaryFibreLabels frame.physical ⟨u,member⟩).forward b))) aa.symm).trans
          (congrArg (fun value =>
            (children.val ((electionBlockTreeFixedBasePermutation permutation frame).forward ⟨u,member⟩)).val
              ((electionNetworkProtectedOrdinaryFibreLabels frame.physical
                ((electionBlockTreeFixedBasePermutation permutation frame).forward ⟨u,member⟩)).forward
                  ((electionBlockTreeFixedChildStepLabels (electionNetworkProtectedAction permutation)
                    (electionNetworkProtectedFixedFrame permutation frame) ⟨Sum.inr u,member⟩).forward a)) value) bb.symm)))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Adding only fixed pole arcs preserves ACTUAL graph covariance. -/
theorem election_network_covariance_ENTIRE_original_POLE_CLOSURE_fixed
    {A : Type} (labels : LabelIso A A) (graph : A→A→Prop) (first second : A)
    (fixed : PermutationInvariant labels graph) (firstFixed : labels.forward first=first)
    (secondFixed : labels.forward second=second) (forward backward : Bool) :
    PermutationInvariant labels (electionOriginalPoleClosure graph first second forward backward) := by
  have coordinates (a p : A) (pin : labels.forward p=p) : labels.forward a=p↔a=p :=
    ⟨fun same => label_iso_injective labels (same.trans pin.symm),fun same => same ▸ pin⟩
  intro a b
  dsimp only [electionOriginalPoleClosure]
  rw [coordinates a first firstFixed,coordinates b second secondFixed,
    coordinates a second secondFixed,coordinates b first firstFixed]
  exact or_congr (fixed a b) Iff.rfl

theorem election_network_covariance_ENTIRE_ALL_original_S_WHOLE_closed_GRAFT_covariant
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
      (electionNetworkProtectedFixedFrame permutation data.fst)
      (electionNetworkOriginalSeriesWholeClosedGraft vertices permutation residual data) := by
  have original := (election_sp_section_ENTIRE_transport_fixed_IFF_covariance _ _).mp data.snd.fst.down.val.property
  have coordinates (a : Sum (Fin 2) {u : U // data.fst.physical.base u}) :
      (electionNetworkProtectedAction (electionBlockTreeFixedBasePermutation permutation data.fst)).forward a=
      (electionSPPhysicalPoleActionLabels false (electionBlockTreeFixedBasePermutation permutation data.fst)).forward a := by
    cases a <;> rfl
  have actual : PermutationInvariant (electionNetworkProtectedAction (electionBlockTreeFixedBasePermutation permutation data.fst))
      data.snd.fst.down.val.val.val := by
    intro a b
    rw [coordinates,coordinates]
    exact original a b
  have closed := election_network_covariance_ENTIRE_original_POLE_CLOSURE_fixed
    (electionNetworkProtectedAction (electionBlockTreeFixedBasePermutation permutation data.fst))
    data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1) actual rfl rfl
    (electionNetworkOriginalResidualClosingFlags residual).1 (electionNetworkOriginalResidualClosingFlags residual).2
  exact election_network_covariance_ENTIRE_protected_WHOLE_GRAFT_from_original_BODY_and_ALL_CHILDREN
    (finListing 2) vertices permutation data.fst _ _ (Sum.inl 0) (Sum.inl 1) closed data.snd.snd

/-- ALL ordinary S whole assemblies are fixed as ACTUAL whole graphs;
the native classification still belongs to their recovered original body. -/
theorem election_network_covariance_ENTIRE_ALL_original_S_WHOLE_GRAPH_fixed
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    PermutationInvariant (electionNetworkProtectedAction permutation)
      (electionNetworkOriginalSeriesWholeClosedGraph vertices permutation residual data).fst.val :=
  (election_block_tree_fixed_ENTIRE_union_FIXED_IFF_base_and_ALL_children_COVARIANT _
    (electionNetworkProtectedFixedFrame permutation data.fst) _).mpr
    (election_network_covariance_ENTIRE_ALL_original_S_WHOLE_closed_GRAFT_covariant vertices permutation residual data)

noncomputable def electionNetworkOriginalSeriesWholeFixedClosedSource {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    ElectionBlockTreeIndependentFixedPhysicalSource (electionNetworkProtectedAction (P:=Fin 2) permutation) :=
  ⟨electionNetworkProtectedFixedFrame permutation data.fst,
    ⟨electionNetworkOriginalSeriesWholeClosedGraft vertices permutation residual data,
      election_network_covariance_ENTIRE_ALL_original_S_WHOLE_closed_GRAFT_covariant vertices permutation residual data⟩⟩

noncomputable def electionNetworkOriginalSeriesWholeFixedClosedGraph {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    ElectionBlockTreeOriginalFixedMarkedGraph (electionNetworkProtectedAction (P:=Fin 2) permutation) :=
  electionBlockTreeFixedPhysicalCompile (sumListing (finListing 2) vertices) _
    (electionNetworkOriginalSeriesWholeFixedClosedSource vertices permutation residual data)

/-- The fixed graph is the SAME entire previously constructed original
graph and actual marked body, with physical fixedness now derived. -/
theorem election_network_covariance_ENTIRE_ALL_original_S_fixed_GRAPH_is_SAME_original_WHOLE_GRAPH
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    (electionNetworkOriginalSeriesWholeFixedClosedGraph vertices permutation residual data).val=
      electionNetworkOriginalSeriesWholeClosedGraph vertices permutation residual data := rfl

theorem election_network_covariance_ENTIRE_ALL_original_S_fixed_WHOLE_GRAPH_canonical_fixed_SOURCE_RECOVERY
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (data : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation) :
    electionBlockTreeOriginalFixedExtract (sumListing (finListing 2) vertices) _
      (electionNetworkOriginalSeriesWholeFixedClosedGraph vertices permutation residual data)=
        electionNetworkOriginalSeriesWholeFixedClosedSource vertices permutation residual data :=
  (electionBlockTreeWholeOriginalFixedMarkedSourceLabels (sumListing (finListing 2) vertices) _).left_inverse _

theorem election_network_covariance_ENTIRE_ALL_original_S_WHOLE_fixed_GRAPH_compiler_INJECTIVE
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual)
    (first second : ElectionNetworkOriginalRootedPopulation (.series residual) vertices permutation)
    (same : electionNetworkOriginalSeriesWholeFixedClosedGraph vertices permutation residual first=
      electionNetworkOriginalSeriesWholeFixedClosedGraph vertices permutation residual second) : first=second :=
  election_network_assembly_ENTIRE_ALL_original_S_BODY_CHILD_WHOLE_GRAPH_compiler_INJECTIVE vertices permutation residual first second
    (congrArg Subtype.val same)

/-- Hole relabeling commutes with the ACTUAL ordinary permutation;
none and both poles stay physically fixed, all ordinary vertices move. -/
theorem election_network_covariance_ENTIRE_HOLED_SD_closed_BODY_covariant
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    PermutationInvariant (electionNetworkProtectedAction (electionBlockTreeFixedBasePermutation permutation data.fst))
      (transportedRelation electionNetworkPoleHoleLabels
        (electionOriginalPoleClosure data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1) false true)) := by
  let action := electionSPPhysicalPoleActionLabels false (protectedOptionLabels (electionBlockTreeFixedBasePermutation permutation data.fst))
  let graph := electionOriginalPoleClosure data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1) false true
  have original := (election_sp_section_ENTIRE_transport_fixed_IFF_covariance _ _).mp data.snd.fst.down.val.property
  have closed : PermutationInvariant action graph := election_network_covariance_ENTIRE_original_POLE_CLOSURE_fixed
    action data.snd.fst.down.val.val.val (Sum.inl 0) (Sum.inl 1) original rfl rfl false true
  have coordinates (a : Sum (Option (Fin 2)) {u : U // data.fst.physical.base u}) :
      electionNetworkPoleHoleLabels.backward
        ((electionNetworkProtectedAction (electionBlockTreeFixedBasePermutation permutation data.fst)).forward a)=
      action.forward (electionNetworkPoleHoleLabels.backward a) := by
    cases a with | inl p => cases p <;> rfl | inr u => rfl
  intro a b
  change graph (electionNetworkPoleHoleLabels.backward a) (electionNetworkPoleHoleLabels.backward b)↔
    graph (electionNetworkPoleHoleLabels.backward _) (electionNetworkPoleHoleLabels.backward _)
  rw [coordinates,coordinates]
  exact closed _ _

theorem election_network_covariance_ENTIRE_original_HOLED_SD_WHOLE_closed_GRAFT_covariant
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
      (electionNetworkProtectedFixedFrame permutation data.fst)
      (electionNetworkOriginalHoledSDWholeClosedGraft vertices permutation data) :=
  election_network_covariance_ENTIRE_protected_WHOLE_GRAFT_from_original_BODY_and_ALL_CHILDREN
    (optionListing (finListing 2)) vertices permutation data.fst _ _ (Sum.inl (some 0)) (Sum.inl (some 1))
    (election_network_covariance_ENTIRE_HOLED_SD_closed_BODY_covariant vertices permutation data) data.snd.snd

theorem election_network_covariance_ENTIRE_original_HOLED_SD_WHOLE_GRAPH_fixed
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    PermutationInvariant (electionNetworkProtectedAction permutation)
      (electionNetworkOriginalHoledSDWholeClosedGraph vertices permutation data).fst.val :=
  (election_block_tree_fixed_ENTIRE_union_FIXED_IFF_base_and_ALL_children_COVARIANT _
    (electionNetworkProtectedFixedFrame permutation data.fst) _).mpr
    (election_network_covariance_ENTIRE_original_HOLED_SD_WHOLE_closed_GRAFT_covariant vertices permutation data)

noncomputable def electionNetworkOriginalHoledSDWholeFixedClosedSource {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    ElectionBlockTreeIndependentFixedPhysicalSource (electionNetworkProtectedAction (P:=Option (Fin 2)) permutation) :=
  ⟨electionNetworkProtectedFixedFrame permutation data.fst,
    ⟨electionNetworkOriginalHoledSDWholeClosedGraft vertices permutation data,
      election_network_covariance_ENTIRE_original_HOLED_SD_WHOLE_closed_GRAFT_covariant vertices permutation data⟩⟩

noncomputable def electionNetworkOriginalHoledSDWholeFixedClosedGraph {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    ElectionBlockTreeOriginalFixedMarkedGraph (electionNetworkProtectedAction (P:=Option (Fin 2)) permutation) :=
  electionBlockTreeFixedPhysicalCompile (sumListing (optionListing (finListing 2)) vertices) _
    (electionNetworkOriginalHoledSDWholeFixedClosedSource vertices permutation data)

theorem election_network_covariance_ENTIRE_original_HOLED_SD_fixed_GRAPH_is_SAME_original_WHOLE_GRAPH
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    (electionNetworkOriginalHoledSDWholeFixedClosedGraph vertices permutation data).val=
      electionNetworkOriginalHoledSDWholeClosedGraph vertices permutation data := rfl

theorem election_network_covariance_ENTIRE_original_HOLED_SD_fixed_WHOLE_GRAPH_canonical_fixed_SOURCE_RECOVERY
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation) :
    electionBlockTreeOriginalFixedExtract (sumListing (optionListing (finListing 2)) vertices) _
      (electionNetworkOriginalHoledSDWholeFixedClosedGraph vertices permutation data)=
        electionNetworkOriginalHoledSDWholeFixedClosedSource vertices permutation data :=
  (electionBlockTreeWholeOriginalFixedMarkedSourceLabels (sumListing (optionListing (finListing 2)) vertices) _).left_inverse _

theorem election_network_covariance_ENTIRE_original_HOLED_SD_WHOLE_fixed_GRAPH_compiler_INJECTIVE
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (first second : ElectionNetworkOriginalRootedPopulation .pointedSD vertices permutation)
    (same : electionNetworkOriginalHoledSDWholeFixedClosedGraph vertices permutation first=
      electionNetworkOriginalHoledSDWholeFixedClosedGraph vertices permutation second) : first=second :=
  election_network_assembly_ENTIRE_original_HOLED_SD_BODY_CHILD_WHOLE_GRAPH_compiler_INJECTIVE vertices permutation first second
    (congrArg Subtype.val same)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every enumerated object is a genuine physically fixed WHOLE
original graph with an ACTUAL marked body. There are no duplicate
whole graph/body objects across ANY independent physical allocations.
All global-cutoff source getters and native integer extractions count
this complete independent construction loop. Graph-intrinsic reverse
exhaustiveness is a separate obligation, not a hypothesis here. -/
theorem election_network_covariance_ENTIRE_ALL_original_S_actual_WHOLE_fixed_GRAPH_loop_COUNT_ALL_global_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (residual : ElectionOriginalElevenResidual) :
    let graphs := (electionNetworkOriginalRootedPopulationListing (.series residual) vertices permutation).elements.map
      (electionNetworkOriginalSeriesWholeFixedClosedGraph vertices permutation residual)
    graphs.Nodup ∧ ∀ bound,
      (electionRationalCycleGet (electionOriginalRootedNetworkBodySourceIndex (.series residual) bound)
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
        if vertices.elements.length≤bound then
          mkRat (graphs.length : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) else 0) ∧
      (electionRationalCycleGet (electionOriginalRootedNetworkBodySourceIndex (.series residual) bound)
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) : Rat)).floor.toNat=
        if vertices.elements.length≤bound then graphs.length else 0 := by
  dsimp only
  constructor
  · exact nodup_map_on (electionNetworkOriginalRootedPopulationListing (.series residual) vertices permutation).nodup
      (fun a _ b _ same => election_network_covariance_ENTIRE_ALL_original_S_WHOLE_fixed_GRAPH_compiler_INJECTIVE
        vertices permutation residual a b same)
  · intro bound
    constructor
    · simpa only [List.length_map] using
        election_network_cutoff_ENTIRE_EVERY_original_PHYSICAL_BODY_CHILD_population_ALL_global_N (.series residual) vertices permutation bound
    · simpa only [List.length_map] using
        election_network_cutoff_ENTIRE_EVERY_PHYSICAL_BODY_CHILD_SOURCE_native_INTEGER_population_ALL_global_N (.series residual) vertices permutation bound

/-- The literal unfilled-hole S-D source counts distinct ACTUAL fixed
whole original graphs/marked bodies in its independent construction
loop, at every global N, with complete centralizer and overflow zeros.
No reverse exhaustiveness or recursive eleven-state loop is assumed. -/
theorem election_network_covariance_ENTIRE_original_HOLED_SD_actual_WHOLE_fixed_GRAPH_loop_COUNT_ALL_global_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    let graphs := (electionNetworkOriginalRootedPopulationListing .pointedSD vertices permutation).elements.map
      (electionNetworkOriginalHoledSDWholeFixedClosedGraph vertices permutation)
    graphs.Nodup ∧ ∀ bound,
      (electionRationalCycleGet (electionOriginalRootedNetworkBodySourceIndex .pointedSD bound)
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
        if vertices.elements.length≤bound then
          mkRat (graphs.length : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) else 0) ∧
      (electionRationalCycleGet (electionOriginalRootedNetworkBodySourceIndex .pointedSD bound)
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) : Rat)).floor.toNat=
        if vertices.elements.length≤bound then graphs.length else 0 := by
  dsimp only
  constructor
  · exact nodup_map_on (electionNetworkOriginalRootedPopulationListing .pointedSD vertices permutation).nodup
      (fun a _ b _ same => election_network_covariance_ENTIRE_original_HOLED_SD_WHOLE_fixed_GRAPH_compiler_INJECTIVE
        vertices permutation a b same)
  · intro bound
    constructor
    · simpa only [List.length_map] using
        election_network_cutoff_ENTIRE_EVERY_original_PHYSICAL_BODY_CHILD_population_ALL_global_N .pointedSD vertices permutation bound
    · simpa only [List.length_map] using
        election_network_cutoff_ENTIRE_EVERY_PHYSICAL_BODY_CHILD_SOURCE_native_INTEGER_population_ALL_global_N .pointedSD vertices permutation bound

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Intrinsic protected-label boundary condition: all protected labels
are in the actual marked block; no ordinary physical vertex belongs to
a protected owner fibre. No source frame or inverse is assumed. -/
def ElectionNetworkProtectedFrameDomain {P U : Type}
    (frame : ElectionBlockTreePhysicalFrame (Sum P U)) : Prop :=
  (∀ p,frame.base (Sum.inl p)) ∧ ∀ u p,(frame.owner (Sum.inr u)).val≠Sum.inl p

theorem election_network_reverse_ENTIRE_actual_ordinary_vertex_has_ordinary_BLOCK_owner
    {P U : Type} (frame : ElectionBlockTreePhysicalFrame (Sum P U))
    (domain : ElectionNetworkProtectedFrameDomain frame) (u : U) :
    ∃ root : {v : U // frame.base (Sum.inr v)},(frame.owner (Sum.inr u)).val=Sum.inr root.val := by
  rcases owner : frame.owner (Sum.inr u) with ⟨v,member⟩
  cases v with
  | inl p => exact False.elim (domain.2 u p (congrArg Subtype.val owner))
  | inr v => exact ⟨⟨v,member⟩,rfl⟩

noncomputable def electionNetworkOrdinaryOwnerFromProtected {P U : Type}
    (frame : ElectionBlockTreePhysicalFrame (Sum P U)) (domain : ElectionNetworkProtectedFrameDomain frame)
    (u : U) : {v : U // frame.base (Sum.inr v)} :=
  Classical.choose (election_network_reverse_ENTIRE_actual_ordinary_vertex_has_ordinary_BLOCK_owner frame domain u)

theorem election_network_reverse_ENTIRE_ordinary_OWNER_is_actual_original_OWNER
    {P U : Type} (frame : ElectionBlockTreePhysicalFrame (Sum P U))
    (domain : ElectionNetworkProtectedFrameDomain frame) (u : U) :
    (frame.owner (Sum.inr u)).val=Sum.inr (electionNetworkOrdinaryOwnerFromProtected frame domain u).val :=
  Classical.choose_spec (election_network_reverse_ENTIRE_actual_ordinary_vertex_has_ordinary_BLOCK_owner frame domain u)

noncomputable def electionNetworkOrdinaryFixedFrameFromProtected {P U : Type}
    (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame (electionNetworkProtectedAction (P:=P) permutation))
    (domain : ElectionNetworkProtectedFrameDomain frame.physical) : ElectionBlockTreeFixedPhysicalFrame permutation where
  physical := {
    base u := frame.physical.base (Sum.inr u)
    owner := electionNetworkOrdinaryOwnerFromProtected frame.physical domain
    pins b := by
      apply Subtype.ext
      apply Sum.inr.inj
      exact (election_network_reverse_ENTIRE_ordinary_OWNER_is_actual_original_OWNER frame.physical domain b.val).symm.trans
        (congrArg Subtype.val (frame.physical.pins ⟨Sum.inr b.val,b.property⟩))}
  baseInvariant u := frame.baseInvariant (Sum.inr u)
  ownerCovariant u := by
    apply Sum.inr.inj
    exact (election_network_reverse_ENTIRE_ordinary_OWNER_is_actual_original_OWNER frame.physical domain (permutation.forward u)).symm.trans
      ((frame.ownerCovariant (Sum.inr u)).trans
        (congrArg (electionNetworkProtectedAction permutation).forward
          (election_network_reverse_ENTIRE_ordinary_OWNER_is_actual_original_OWNER frame.physical domain u)))

/-- ALL protected physical frame/owner coordinates are recovered,
including the original graph-side block-boundary owner at EVERY label. -/
theorem election_network_reverse_ENTIRE_intrinsic_protected_FRAME_recovered_EXACTLY
    {P U : Type} (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame (electionNetworkProtectedAction (P:=P) permutation))
    (domain : ElectionNetworkProtectedFrameDomain frame.physical) :
    electionNetworkProtectedFixedFrame permutation (electionNetworkOrdinaryFixedFrameFromProtected permutation frame domain)=frame := by
  apply election_block_tree_histogram_ENTIRE_fixed_physical_frame_ext
  · funext v
    apply propext
    cases v with
    | inl p => exact ⟨fun _ => domain.1 p,fun _ => True.intro⟩
    | inr u => exact Iff.rfl
  · intro v
    cases v with
    | inl p => exact (congrArg Subtype.val (frame.physical.pins ⟨Sum.inl p,domain.1 p⟩)).symm
    | inr u => exact (election_network_reverse_ENTIRE_ordinary_OWNER_is_actual_original_OWNER frame.physical domain u).symm

theorem election_network_reverse_ENTIRE_original_independent_protected_FRAME_has_intrinsic_DOMAIN
    {P U : Type} (frame : ElectionBlockTreePhysicalFrame U) :
    ElectionNetworkProtectedFrameDomain (electionNetworkProtectedPhysicalFrame (P:=P) frame) :=
  by
    constructor
    · intro p
      exact True.intro
    · intro u p impossible
      change Sum.inr (frame.owner u).val=Sum.inl p at impossible
      cases impossible

/-- Reframe a WHOLE fixed graph-side graft along a proved equality of
its actual physical frame. The original payload is retained literally. -/
noncomputable def electionNetworkFixedSourceReframe {V : Type} (permutation : LabelIso V V)
    (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) (same : frame=source.fst) :
    ElectionBlockTreeIndependentFixedPhysicalSource permutation :=
  ⟨frame,(fiberEqualityLabels (fun f : ElectionBlockTreeFixedPhysicalFrame permutation =>
    {graft : ElectionBlockTreePhysicalGraft f.physical // ElectionBlockTreeGraftCovariant permutation f graft}) same.symm).forward source.snd⟩

theorem election_network_reverse_ENTIRE_reframing_preserves_ENTIRE_original_fixed_SOURCE
    {V : Type} (permutation : LabelIso V V) (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) (same : frame=source.fst) :
    electionNetworkFixedSourceReframe permutation source frame same=source := by
  rcases source with ⟨old,payload⟩
  cases same
  rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionNetworkProtectedGraftBody {P U : Type} (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (data : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical)) :
    Sum P {u : U // frame.physical.base u}→Sum P {u : U // frame.physical.base u}→Prop :=
  transportedRelation (electionNetworkProtectedBaseLabels frame.physical) data.base

theorem election_network_reverse_ENTIRE_protected_GRAFT_body_fixed
    {P U : Type} (permutation : LabelIso U U) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (data : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical))
    (fixed : ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
      (electionNetworkProtectedFixedFrame permutation frame) data) :
    PermutationInvariant (electionNetworkProtectedAction (electionBlockTreeFixedBasePermutation permutation frame))
      (electionNetworkProtectedGraftBody permutation frame data) := by
  have coordinates (v : Sum P {u : U // frame.physical.base u}) :
      (electionNetworkProtectedBaseLabels frame.physical).backward
        ((electionNetworkProtectedAction (electionBlockTreeFixedBasePermutation permutation frame)).forward v)=
      (electionBlockTreeFixedBasePermutation (electionNetworkProtectedAction permutation)
        (electionNetworkProtectedFixedFrame permutation frame)).forward
        ((electionNetworkProtectedBaseLabels frame.physical).backward v) := by
    cases v <;> rfl
  intro a b
  change data.base ((electionNetworkProtectedBaseLabels frame.physical).backward a)
    ((electionNetworkProtectedBaseLabels frame.physical).backward b)↔_
  change _↔data.base ((electionNetworkProtectedBaseLabels frame.physical).backward _)
    ((electionNetworkProtectedBaseLabels frame.physical).backward _)
  rw [coordinates,coordinates]
  exact fixed.1 _ _

noncomputable def electionNetworkProtectedGraftFixedBody {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (data : {graft : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical) //
      ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
        (electionNetworkProtectedFixedFrame permutation frame) graft}) :
    ElectionRMTOriginalPhysicalFixedGraph (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) :=
  ⟨⟨electionNetworkProtectedGraftBody permutation frame data.val,
    (election_physical_child_ENTIRE_original_block_relabel
      (subtypeListing (sumListing guards vertices) (electionNetworkProtectedPhysicalFrame frame.physical).base)
      (sumListing guards (subtypeListing vertices frame.physical.base)) (electionNetworkProtectedBaseLabels frame.physical)
      data.val.base (Classical.choose data.val.baseOriginal.2)
        (Classical.choose (Classical.choose_spec data.val.baseOriginal.2))).mpr data.val.baseOriginal⟩,
    (election_sp_section_ENTIRE_transport_fixed_IFF_covariance _ _).mpr
      (election_network_reverse_ENTIRE_protected_GRAFT_body_fixed permutation frame data.val data.property)⟩

noncomputable def electionNetworkProtectedGraftOrdinaryChild {P U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (data : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical))
    (root : {u : U // frame.physical.base u}) :
    RootSubsetGraph (ElectionBlockTreePhysicalFibre frame.physical root) (fun _ => True) :=
  electionEverywhereGraphTransport (electionNetworkProtectedOrdinaryFibreLabels frame.physical root)
    (subtypeListing vertices (fun v => frame.physical.owner v=root))
    ⟨data.child ⟨Sum.inr root.val,root.property⟩,
      data.childStrong ⟨Sum.inr root.val,root.property⟩,
      data.childLoopless ⟨Sum.inr root.val,root.property⟩,
      fun r _ => data.childValid ⟨Sum.inr root.val,root.property⟩ r⟩

theorem election_network_reverse_ENTIRE_protected_child_STEP_backward_coordinates
    {P U : Type} (permutation : LabelIso U U) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (root : {u : U // frame.physical.base u}) (a : ElectionBlockTreePhysicalFibre frame.physical root) :
    (electionBlockTreeFixedChildStepLabels (electionNetworkProtectedAction (P:=P) permutation)
      (electionNetworkProtectedFixedFrame permutation frame) ⟨Sum.inr root.val,root.property⟩).forward
        ((electionNetworkProtectedOrdinaryFibreLabels frame.physical root).backward a)=
    (electionNetworkProtectedOrdinaryFibreLabels frame.physical ((electionBlockTreeFixedBasePermutation permutation frame).forward root)).backward
      ((electionBlockTreeFixedChildStepLabels permutation frame root).forward a) :=
  Subtype.ext rfl

noncomputable def electionNetworkProtectedGraftOrdinaryChildren {P U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (data : {graft : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical) //
      ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
        (electionNetworkProtectedFixedFrame permutation frame) graft}) :
    ElectionBlockTreeFixedWholeChildSection vertices permutation frame := by
  refine ⟨electionNetworkProtectedGraftOrdinaryChild vertices permutation frame data.val,?_⟩
  intro root
  apply Subtype.ext
  funext a b
  apply propext
  have original := data.property.2 ⟨Sum.inr root.val,root.property⟩
    ((electionNetworkProtectedOrdinaryFibreLabels frame.physical root).backward
      ((electionBlockTreeFixedChildStepLabels permutation frame root).backward a))
    ((electionNetworkProtectedOrdinaryFibreLabels frame.physical root).backward
      ((electionBlockTreeFixedChildStepLabels permutation frame root).backward b))
  change data.val.child ⟨Sum.inr root.val,root.property⟩
    ((electionNetworkProtectedOrdinaryFibreLabels frame.physical root).backward
      ((electionBlockTreeFixedChildStepLabels permutation frame root).backward a))
    ((electionNetworkProtectedOrdinaryFibreLabels frame.physical root).backward
      ((electionBlockTreeFixedChildStepLabels permutation frame root).backward b))↔_
  rw [election_network_reverse_ENTIRE_protected_child_STEP_backward_coordinates,
    election_network_reverse_ENTIRE_protected_child_STEP_backward_coordinates,
    LabelIso.right_inverse,LabelIso.right_inverse] at original
  exact original

abbrev ElectionNetworkIndependentProtectedBodyChild {P U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :=
  ElectionRMTOriginalPhysicalFixedGraph (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
    ElectionBlockTreeFixedWholeChildSection vertices permutation frame

noncomputable def electionNetworkProtectedBodyChildCompile {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (pair : ElectionNetworkIndependentProtectedBodyChild (P:=P) vertices permutation frame) :
    {graft : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical) //
      ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
        (electionNetworkProtectedFixedFrame permutation frame) graft} :=
  ⟨electionNetworkProtectedBlockGraft guards vertices frame.physical pair.fst.val.val pair.fst.val.property
    (Classical.choose pair.fst.val.property.2) (Classical.choose (Classical.choose_spec pair.fst.val.property.2)) pair.snd.val,
    election_network_covariance_ENTIRE_protected_WHOLE_GRAFT_from_original_BODY_and_ALL_CHILDREN
      guards vertices permutation frame pair.fst.val.val pair.fst.val.property
      (Classical.choose pair.fst.val.property.2) (Classical.choose (Classical.choose_spec pair.fst.val.property.2))
      ((election_sp_section_ENTIRE_transport_fixed_IFF_covariance _ _).mp pair.fst.property) pair.snd⟩

/-- BOTH directions retain the ENTIRE original body and WHOLE children.
This fixed-frame reverse uses actual induced base/child GRAPHs only. -/
noncomputable def electionNetworkProtectedGraftBodyChildLabels {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    LabelIso {graft : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical) //
      ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
        (electionNetworkProtectedFixedFrame permutation frame) graft}
      (ElectionNetworkIndependentProtectedBodyChild (P:=P) vertices permutation frame) where
  forward data := (electionNetworkProtectedGraftFixedBody guards vertices permutation frame data,
    electionNetworkProtectedGraftOrdinaryChildren vertices permutation frame data)
  backward := electionNetworkProtectedBodyChildCompile guards vertices permutation frame
  left_inverse data := by
    apply Subtype.ext
    apply election_block_tree_ENTIRE_independent_graft_ext
    · exact transported_relation_roundtrip (electionNetworkProtectedBaseLabels frame.physical) data.val.base
    · funext root a b
      rcases root with ⟨root,member⟩
      cases root with
      | inl p =>
        apply propext
        change False↔data.val.child ⟨Sum.inl p,member⟩ a b
        have same : a=b := Subtype.ext
          ((election_network_assembly_ENTIRE_EVERY_protected_POLE_HOLE_fibre_SINGLETON frame.physical p a).trans
            (election_network_assembly_ENTIRE_EVERY_protected_POLE_HOLE_fibre_SINGLETON frame.physical p b).symm)
        cases same
        exact ⟨False.elim,data.val.childLoopless ⟨Sum.inl p,member⟩ a⟩
      | inr u =>
        change data.val.child ⟨Sum.inr u,member⟩
          ((electionNetworkProtectedOrdinaryFibreLabels frame.physical ⟨u,member⟩).backward
            ((electionNetworkProtectedOrdinaryFibreLabels frame.physical ⟨u,member⟩).forward a))
          ((electionNetworkProtectedOrdinaryFibreLabels frame.physical ⟨u,member⟩).backward
            ((electionNetworkProtectedOrdinaryFibreLabels frame.physical ⟨u,member⟩).forward b))=data.val.child ⟨Sum.inr u,member⟩ a b
        rw [LabelIso.left_inverse,LabelIso.left_inverse]
  right_inverse pair := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact transported_relation_roundtrip (electionNetworkProtectedBaseLabels frame.physical).symm pair.fst.val.val
    · apply Subtype.ext
      funext root
      apply Subtype.ext
      exact transported_relation_roundtrip (electionNetworkProtectedOrdinaryFibreLabels frame.physical root).symm (pair.snd.val root).val

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_network_reverse_ENTIRE_protected_FIXED_frame_INJECTIVE
    {P U : Type} (permutation : LabelIso U U) (first second : ElectionBlockTreeFixedPhysicalFrame permutation)
    (same : electionNetworkProtectedFixedFrame (P:=P) permutation first=electionNetworkProtectedFixedFrame permutation second) : first=second := by
  have physical := election_network_assembly_ENTIRE_protected_FRAME_preserves_ALL_original_coordinates
    first.physical second.physical (congrArg ElectionBlockTreeFixedPhysicalFrame.physical same)
  rcases first with ⟨frame,inv,cov⟩
  rcases second with ⟨other,otherInv,otherCov⟩
  cases physical
  rfl

end ReducibleFlow.Formal
