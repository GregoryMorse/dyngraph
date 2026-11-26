module
public import SelfcoreChainLabelProfiles
public import TowerCanonicalAncestorFrames

@[expose] public section

/-! Extraction of independent physical label frames from genuine original
SCC-deletion ancestor frames. All strata and designated entries are recovered
from the original graph; no label allocation witness is assumed. -/
namespace ReducibleFlow.Formal
universe u
open Classical

def TowerPhysicalStratum (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (i : Fin (depth + 1))
    (v : state.carrier) : Prop :=
  frame.region i.val v ∧ (i.val < depth → ¬ frame.region (i.val + 1) v)

theorem tower_physical_stratum_exists (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (v : state.carrier) :
    ∃ i, TowerPhysicalStratum state frame i v := by
  classical
  by_cases last : frame.region depth v
  · exact ⟨⟨depth, by omega⟩, last, fun before => by change depth < depth at before; omega⟩
  · obtain ⟨i, member, outside⟩ := (tower_ancestor_exterior_partition state frame depth (by omega) v).mp last
    exact ⟨i.castSucc, member, fun _ => outside⟩

theorem tower_physical_stratum_unique (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (v : state.carrier)
    (i j : Fin (depth + 1)) (first : TowerPhysicalStratum state frame i v)
    (second : TowerPhysicalStratum state frame j v) : i = j := by
  have notBefore : ¬ i.val < j.val := by
    intro before
    exact first.2 (by omega) (tower_ancestor_frame_nested state frame (i.val + 1) j.val
      (by omega) (by omega) v second.1)
  have notAfter : ¬ j.val < i.val := by
    intro after
    exact second.2 (by omega) (tower_ancestor_frame_nested state frame (j.val + 1) i.val
      (by omega) (by omega) v first.1)
  exact Fin.ext (by omega)

noncomputable def towerPhysicalStratumOwner (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (v : state.carrier) : Fin (depth + 1) :=
  Classical.choose (tower_physical_stratum_exists state frame v)

theorem tower_physical_stratum_owner_iff (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (v : state.carrier) (i : Fin (depth + 1)) :
    towerPhysicalStratumOwner state frame v = i ↔ TowerPhysicalStratum state frame i v := by
  have chosen := Classical.choose_spec (tower_physical_stratum_exists state frame v)
  constructor
  · intro same
    exact same ▸ chosen
  · intro member
    exact tower_physical_stratum_unique state frame v _ _ chosen member

/-- Owner labels retain every complete original ancestor region, not just
its terminal node or its layer cardinalities. -/
theorem tower_physical_owner_region_iff (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (v : state.carrier)
    (j : Nat) (bounded : j ≤ depth) :
    frame.region j v ↔ j ≤ (towerPhysicalStratumOwner state frame v).val := by
  have selected := (tower_physical_stratum_owner_iff state frame v
    (towerPhysicalStratumOwner state frame v)).mp rfl
  constructor
  · intro member
    by_cases before : j ≤ (towerPhysicalStratumOwner state frame v).val
    · exact before
    · have earlier : (towerPhysicalStratumOwner state frame v).val < j := by omega
      exact False.elim (selected.2 (by omega)
        (tower_ancestor_frame_nested state frame
          ((towerPhysicalStratumOwner state frame v).val + 1) j (by omega) bounded v member))
  · intro before
    exact tower_ancestor_frame_nested state frame j
      (towerPhysicalStratumOwner state frame v).val before (by omega) v selected.1

theorem tower_physical_header_stratum (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (i : Fin (depth + 1)) :
    TowerPhysicalStratum state frame i (frame.header i.val) := by
  have member : frame.region i.val (frame.header i.val) := by
    cases value : i.val with
    | zero => rw [frame.initial]; trivial
    | succ j =>
      have before : j < depth := by omega
      rw [frame.nextRegion j before]
      exact frame.nextEntry j before
  refine ⟨member, ?_⟩
  intro before child
  rw [frame.nextRegion i.val before] at child
  exact child.2.1 rfl

noncomputable def selfcoreActualChainLabelFrame (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state (depth + 1)) (m : state.carrier)
    (marked : frame.region (depth + 1) m)
    (fat : ∃ v, frame.region (depth + 1) v ∧ v ≠ m) :
    SelfcoreChainLabelFrame state.header m depth (decide (frame.header (depth + 1) = m)) := by
  classical
  refine ⟨towerPhysicalStratumOwner state frame, fun i => frame.header i.val, ?_, ?_, ?_,
    frame.initialHeader, ?_, ?_⟩
  · apply (tower_physical_stratum_owner_iff state frame state.header 0).mpr
    rw [← frame.initialHeader]
    exact tower_physical_header_stratum state frame 0
  · exact (tower_physical_stratum_owner_iff state frame m ⟨depth + 1, by omega⟩).mpr
      ⟨marked, fun before => by change depth + 1 < depth + 1 at before; omega⟩
  · intro i
    exact (tower_physical_stratum_owner_iff state frame (frame.header i.val) i).mpr
      (tower_physical_header_stratum state frame i)
  · change frame.header (depth + 1) = m ↔ decide (frame.header (depth + 1) = m) = true
    simp only [decide_eq_true_eq]
  · obtain ⟨v, member, different⟩ := fat
    exact ⟨v, (tower_physical_stratum_owner_iff state frame v ⟨depth + 1, by omega⟩).mpr
      ⟨member, fun before => by change depth + 1 < depth + 1 at before; omega⟩, different⟩

/-- The extracted terminal pool is EXACTLY the original physical node,
including every vertex; entries are the original hierarchy headers. -/
theorem selfcore_actual_chain_terminal_region (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state (depth + 1)) (m : state.carrier)
    (marked : frame.region (depth + 1) m)
    (fat : ∃ v, frame.region (depth + 1) v ∧ v ≠ m) (v : state.carrier) :
    (selfcoreActualChainLabelFrame state frame m marked fat).owner v = ⟨depth + 1, by omega⟩ ↔
      frame.region (depth + 1) v := by
  change towerPhysicalStratumOwner state frame v = _ ↔ _
  rw [tower_physical_stratum_owner_iff]
  exact ⟨fun member => member.1, fun member => ⟨member, fun before => by change depth + 1 < depth + 1 at before; omega⟩⟩

theorem selfcore_actual_chain_all_regions (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state (depth + 1)) (m : state.carrier)
    (marked : frame.region (depth + 1) m)
    (fat : ∃ v, frame.region (depth + 1) v ∧ v ≠ m)
    (i : Fin (depth + 2)) (v : state.carrier) :
    frame.region i.val v ↔ i.val ≤ ((selfcoreActualChainLabelFrame state frame m marked fat).owner v).val :=
  tower_physical_owner_region_iff state frame v i.val (by omega)

theorem selfcore_actual_chain_all_entries (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state (depth + 1)) (m : state.carrier)
    (marked : frame.region (depth + 1) m)
    (fat : ∃ v, frame.region (depth + 1) v ∧ v ≠ m) (i : Fin (depth + 2)) :
    (selfcoreActualChainLabelFrame state frame m marked fat).entry i = frame.header i.val := rfl

/-- Every genuine original physical node containing m and another vertex
supplies an independent positive-depth label frame, with its exact terminal
region and entry. No ancestor frame or independent allocation is a premise. -/
theorem original_node_chain_label_frame_exists (state : MarkedStrongState.{u})
    (node : OriginalTowerReturnNode state) (m : state.carrier) (marked : node.region m)
    (fat : ∃ v, node.region v ∧ v ≠ m) :
    ∃ depth, ∃ flag, ∃ labels : SelfcoreChainLabelFrame state.header m depth flag,
      (∀ v, labels.owner v = ⟨depth + 1, by omega⟩ ↔ node.region v) ∧
      labels.entry ⟨depth + 1, by omega⟩ = node.entry.val := by
  classical
  obtain ⟨length, frame, region, header⟩ := tower_canonical_ancestor_frame_exists state node.descent
  have positive : 0 < length := by
    by_cases yes : 0 < length
    · exact yes
    have zero : length = 0 := by omega
    subst length
    have all : node.region = fun _ => True := region.symm.trans frame.initial
    exact False.elim (node.outsideHeader (by rw [all]; trivial))
  obtain ⟨depth, same⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : length ≠ 0)
  subst length
  let labels := selfcoreActualChainLabelFrame state frame m (region.symm ▸ marked) (region.symm ▸ fat)
  refine ⟨depth, _, labels, ?_, ?_⟩
  · intro v
    exact (selfcore_actual_chain_terminal_region state frame m _ _ v).trans
      (Iff.of_eq (congrFun region v))
  · exact header

end ReducibleFlow.Formal

