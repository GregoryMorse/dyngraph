module
public import PaperWholeSpaceEntryOccupancy
public import PaperWholeSpaceInitialSearchCorrect
public import PaperWholeSpaceGraphBounds
public import PaperRawHistoryBounds
public import PaperRawEntryFacts

@[expose] public section

/-! LEX:thm:correct and LEX:thm:complexity. The numerical envelope used
by the checked history covers the returned release-aware dictionaries.
This follows from their live-key inventory and the growth of the actual
universe and graph. Tree-bank indices use the executed tree's growth. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryAlignment
open History PaperGrowingStored PaperGraphSupport PaperBankProgram PaperRawHistoryModel
open PaperRawEntryFacts PaperTimeClausesModel

def Reserve (E : Nat → Nat → Bool) (V : List Nat) (foot : Footprint) : Prop :=
  (∀ bank, 27 * graphSize E V + 38 ≤ foot.banks bank) ∧ V.length ≤ foot.positions

theorem initial_reserve (E : Nat → Nat → Bool) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (model : PaperGraphIndex.Model E graph) (support : Support E V) (unique : V.Nodup) :
    Reserve E V (initialFootprint graph V records) := by
  have volume := PaperWholeSpaceInitialSearch.initial_volume_exact E V graph model support unique
  refine ⟨fun bank => ?_, ?_⟩
  · change 27 * (V.length + Size.arcs E V) + 38 ≤
      (PaperInitialSearchSeed.records records bank).length + 65536 * PaperInitialSearchFacts.volume graph V
    omega
  · change V.length ≤ PaperInitialSearchFacts.volume graph V
    omega

private theorem include_size (E : Nat → Nat → Bool) (V : List Nat) (v : Nat) (support : Support E V) :
    graphSize E (includeVertex V v) ≤ graphSize E V + 1 ∧ (includeVertex V v).length ≤ V.length + 1 := by
  by_cases present : v ∈ V
  · simp only [includeVertex,ite_eq_left present]
    exact ⟨by omega,by omega⟩
  have isolated := fresh_isolated E V v support present
  have degrees : Size.degree E (V ++ [v]) = Size.degree E V := by
    funext w
    simp only [Size.degree,List.filter_append,List.filter_cons,(isolated w).2,Bool.false_eq_true,
      ite_false,List.filter_nil,List.append_nil]
  have empty : Size.degree E V v = 0 := by
    have row : V.filter (E v) = [] := List.filter_eq_nil_iff.mpr (fun w _ => by simp [(isolated w).1])
    simp only [Size.degree,row,List.length_nil]
  have arcs : Size.arcs E (V ++ [v]) = Size.arcs E V := by
    simp only [Size.arcs,degrees,Size.weight,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,empty,Nat.add_zero]
  simp only [includeVertex,ite_eq_right present,graphSize,arcs,List.length_append,List.length_singleton]
  omega

private theorem add_vertices (E : Nat → Nat → Bool) (V vertices : List Nat) (support : Support E V) :
    let W := PaperRegistrationBatchSource.universe V vertices
    graphSize E W ≤ graphSize E V + vertices.length ∧ W.length ≤ V.length + vertices.length := by
  induction vertices generalizing V with
  | nil => exact ⟨by simp [PaperRegistrationBatchSource.universe],by simp [PaperRegistrationBatchSource.universe]⟩
  | cons v rest ih =>
    let one := includeVertex V v
    have step := include_size E V v support
    have tail := ih one (support_mono E V one support (include_subset V v))
    dsimp only [one] at tail
    dsimp only [PaperRegistrationBatchSource.universe]
    simp only [List.length_cons]
    exact ⟨by omega,by omega⟩

private theorem edited_size (ins : Bool) (E : Nat → Nat → Bool) (x y : Nat) (V : List Nat)
    (unique : V.Nodup) : graphSize (Dynamic.update ins E x y) V ≤ graphSize E V + 1 := by
  let updated := Dynamic.update ins E x y
  have arc : Size.arcs updated V ≤ Size.arcs E V + 1 := by
    apply PaperWholeSpaceGraphBounds.one_row (Size.degree updated V) (Size.degree E V) x V unique
    · intro p other
      unfold Size.degree
      rw [show updated p = E p from Dynamic.unchanged_tail ins E x y p other]
    · have subset : V.filter (updated x) ⊆ V.filter (E x) ++ [y] := by
        intro v hv
        obtain ⟨inV,edge⟩ := List.mem_filter.mp hv
        by_cases ny : v = y
        · exact List.mem_append_right _ (List.mem_singleton.mpr ny)
        · apply List.mem_append_left
          exact List.mem_filter.mpr ⟨inV,by simpa only [updated,Dynamic.update,ite_true,Dynamic.changed,ite_eq_right ny] using edge⟩
      have filtered : (V.filter (updated x)).Nodup := unique.filter _
      have count := List.Nodup.length_le_of_subset filtered subset
      simpa only [Size.degree,List.length_append,List.length_singleton] using count
  change V.length + Size.arcs updated V ≤ V.length + Size.arcs E V + 1
  omega

theorem next_size (action : Action Nat) (E : Nat → Nat → Bool) (V : List Nat)
    (r : Nat) (root : r ∈ V) (unique : V.Nodup) (support : Support E V) :
    graphSize (nextGraph E action) (nextUniverse V action) ≤ graphSize E V + 3 ∧
      (nextUniverse V action).length ≤ V.length + 2 := by
  cases action with
  | register v =>
    have added := include_size E V v support
    exact ⟨Nat.le_trans added.1 (by omega),Nat.le_trans added.2 (by omega)⟩
  | arc ins x y =>
    let vertices := if ins then [x,y] else []
    let W := PaperRegistrationBatchSource.universe V vertices
    have length : vertices.length ≤ 2 := by cases ins <;> simp [vertices]
    have picked : W = nextUniverse V (.arc ins x y) := prepared_universe ins V x y
    have enlarged : graphSize E W ≤ graphSize E V + vertices.length ∧ W.length ≤ V.length + vertices.length :=
      add_vertices E V vertices support
    have smaller := edited_size ins E x y W (universe_preserves r V vertices root unique).2.1
    rw [← picked]
    change graphSize (Dynamic.update ins E x y) W ≤ graphSize E V + 3 ∧ W.length ≤ V.length + 2
    exact ⟨by omega,by omega⟩

theorem advance_reserve (action : Action Nat) (E : Nat → Nat → Bool) (V : List Nat) (r : Nat)
    (root : r ∈ V) (unique : V.Nodup) (support : Support E V) (foot : Footprint)
    (covered : Reserve E V foot) (B : Nat) (positive : 1 ≤ B) :
    Reserve (nextGraph E action) (nextUniverse V action) (advance foot B) := by
  obtain ⟨size,vertices⟩ := next_size action E V r root unique support
  refine ⟨fun bank => ?_, ?_⟩
  · have reserved := covered.1 bank
    change 27 * graphSize (nextGraph E action) (nextUniverse V action) + 38 ≤ foot.banks bank + 131072 * B + 512
    omega
  · have reserved := covered.2
    change (nextUniverse V action).length ≤ foot.positions + 2 * B
    omega

theorem returned_below {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (before after : Witness) (foot : Footprint) (B : Nat) (oldBelow : Below before foot)
    (reserve : Reserve E V (advance foot B)) (source : State Nat) (bounds : Nat → Option Nat)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source after.records after.position bounds)
    (keys : PaperWholeSpaceEntry.OnlyCertificate bits (after.records .certificate))
    (root : r ∈ V) (unique : V.Nodup) (support : Support E V)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (modeled : ∀ seed, Represented bits seed after (old seed) source bounds)
    (tree : PaperTreeCallGrowth.Growth before.tree after.tree (256 * B)) : Below after (advance foot B) := by
  have size := PaperWholeSpaceEntry.occupied_banks bits E r V order source after.records after.position bounds
    inv keys root unique support (fun bank => ((modeled (PaperAffineHash.sample width 0 0)).fields.banks bank).1.words)
  have orderSize : order.length ≤ V.length := by
    have rooted := inv.logical.2.1.core.core.core.core.rooted
    have ready := Completion.ready_prefix E r V order root unique
      (by intro empty; have head := rooted.1; rw [empty] at head; cases head) rooted.2.2.2
    exact rooted.2.1.length_le_of_subset ready.subset
  refine ⟨fun bank => Nat.le_trans (size bank) (reserve.1 bank), ?_, ?_, ?_, ?_⟩
  · exact Nat.le_trans tree.children (Nat.add_le_add_right oldBelow.2.1 _)
  · exact Nat.le_trans tree.roots (Nat.add_le_add_right oldBelow.2.2.1 _)
  · exact Nat.le_trans tree.scalar (Nat.add_le_add_right oldBelow.2.2.2.1 _)
  · exact Nat.le_trans inv.positionCount (Nat.le_trans orderSize reserve.2)

end DynamicLexBFS.PaperWholeSpaceHistoryAlignment
