module
public import StandaloneValidHeaderSelfcoreMidObservations

@[expose] public section

/-! Literal _sc_mid decoration schedule: ordered dictionary items, recursive
j+1 calls, q/g history, mutable degree append/pop and both inner branches.
The histogram callback is explicit; its actual packed evaluator remains separate. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderSelfcoreMidHistory := List (List Nat)

def standaloneValidHeaderSelfcoreMidMItems :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey → StandaloneValidHeaderSelfcoreMidHistory → List Nat →
    (StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int × List Nat) → Int × List Nat
  | [], _history, degrees, _next => (0,degrees)
  | entry::rest, history, degrees, next =>
    let child := next (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2])
    let later := standaloneValidHeaderSelfcoreMidMItems rest history child.2.dropLast next
    (entry.2*child.1+later.1,later.2)

def standaloneValidHeaderSelfcoreMidTerminal (entryMark : Bool) (size : Nat) (flatStrong : Int)
    (inner : FiniteWeightedTable Nat) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int) : Int :=
  if entryMark then
    ((List.range (size+2)).map (fun q => flatStrong*(Binomial (size+1) q : Int)*
      histograms (history++[[q]]) degrees)).sum
  else weightedTableObservation inner (fun q => histograms (history++[[q]]) degrees)

def standaloneValidHeaderSelfcoreMidRec (k : Nat)
    (middle : Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) : Int × List Nat :=
  if terminal : j.val=k then
    (standaloneValidHeaderSelfcoreMidTerminal entryMark size flatStrong inner history degrees histograms,degrees)
  else standaloneValidHeaderSelfcoreMidMItems (middle j.val) history degrees
    (fun nextHistory nextDegrees => standaloneValidHeaderSelfcoreMidRec k middle entryMark size flatStrong inner histograms
      ⟨j.val+1,by omega⟩ nextHistory nextDegrees)
termination_by k-j.val

def standaloneValidHeaderSelfcoreMidDecorationSum (k : Nat)
    (middle : Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) : Int :=
  if terminal : j.val=k then standaloneValidHeaderSelfcoreMidTerminal entryMark size flatStrong inner history degrees histograms
  else weightedTableObservation (middle j.val) (fun key =>
    standaloneValidHeaderSelfcoreMidDecorationSum k middle entryMark size flatStrong inner histograms
      ⟨j.val+1,by omega⟩ (history++[[key.1,key.2.1]]) (degrees++[key.2.2]))
termination_by k-j.val

theorem standalone_valid_header_selfcore_mid_items_append_pop_weighted
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (next : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int × List Nat)
    (restored : ∀ h d, (next h d).2=d) :
    standaloneValidHeaderSelfcoreMidMItems table history degrees next=
      (weightedTableObservation table (fun key => (next (history++[[key.1,key.2.1]]) (degrees++[key.2.2])).1),degrees) := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    simp only [standaloneValidHeaderSelfcoreMidMItems,restored,List.dropLast_concat,ih,
      weightedTableObservation,List.map_cons,List.sum_cons]

theorem standalone_valid_header_selfcore_mid_literal_rec_restores_and_counts
    (k : Nat) (middle : Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) :
    standaloneValidHeaderSelfcoreMidRec k middle entryMark size flatStrong inner histograms j history degrees=
      (standaloneValidHeaderSelfcoreMidDecorationSum k middle entryMark size flatStrong inner histograms j history degrees,degrees) := by
  have all : ∀ distance, ∀ index : Fin (k+1), k-index.val=distance →
      ∀ history degrees,
      standaloneValidHeaderSelfcoreMidRec k middle entryMark size flatStrong inner histograms index history degrees=
        (standaloneValidHeaderSelfcoreMidDecorationSum k middle entryMark size flatStrong inner histograms index history degrees,degrees) := by
    intro distance
    induction distance using Nat.strongRecOn with
    | ind distance ih =>
      intro index measured history degrees
      by_cases terminal : index.val=k
      · rw [standaloneValidHeaderSelfcoreMidRec.eq_def,standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
        simp only [dite_eq_left terminal]
      · have bounded : index.val+1<k+1 := by omega
        have less : k-(index.val+1)<distance := by omega
        let nextIndex : Fin (k+1) := ⟨index.val+1,bounded⟩
        have child : ∀ h d,
            standaloneValidHeaderSelfcoreMidRec k middle entryMark size flatStrong inner histograms nextIndex h d=
              (standaloneValidHeaderSelfcoreMidDecorationSum k middle entryMark size flatStrong inner histograms nextIndex h d,d) :=
          fun h d => ih _ less nextIndex rfl h d
        rw [standaloneValidHeaderSelfcoreMidRec.eq_def,standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
        simp only [dite_eq_right terminal]
        rw [standalone_valid_header_selfcore_mid_items_append_pop_weighted _ history degrees _
          (fun h d => congrArg Prod.snd (child h d))]
        apply Prod.ext
        · dsimp only
          apply congrArg (weightedTableObservation (middle index.val))
          funext key
          exact congrArg Prod.fst (child (history++[[key.1,key.2.1]]) (degrees++[key.2.2]))
        · rfl
  exact all (k-j.val) j rfl history degrees

def standaloneValidHeaderSelfcoreMidSchedule (k : Nat) (positive : 0<k)
    (middle : Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int) (initialDegree : Nat) : Int × List Nat :=
  standaloneValidHeaderSelfcoreMidRec k middle entryMark size flatStrong inner histograms
    ⟨1,by omega⟩ [] [initialDegree]

theorem standalone_valid_header_selfcore_mid_start_one_initial_degree_exact
    (k : Nat) (positive : 0<k) (middle : Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int) (initialDegree : Nat) :
    standaloneValidHeaderSelfcoreMidSchedule k positive middle entryMark size flatStrong inner histograms initialDegree=
      (standaloneValidHeaderSelfcoreMidDecorationSum k middle entryMark size flatStrong inner histograms
        ⟨1,by omega⟩ [] [initialDegree],[initialDegree]) :=
  standalone_valid_header_selfcore_mid_literal_rec_restores_and_counts k middle entryMark size flatStrong inner histograms _ [] [initialDegree]

theorem standalone_valid_header_selfcore_mid_literal_M_step_WHOLE_original_count
    {V : Type} (s : Nat) (vertices : FiniteListing V) (sizeV : vertices.elements.length=s+3)
    (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k : Nat) (middle : Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int)
    (j : Fin (k+1)) (notTerminal : j.val≠k)
    (counted : StandaloneValidHeaderSelfcoreMTableModels s (middle j.val))
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) :
    standaloneValidHeaderSelfcoreMidRec k middle entryMark size flatStrong inner histograms j history degrees=
      (((flatMarkedWholeIsGraphListing vertices h x r).elements.map (fun graph =>
        let key := flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r
        standaloneValidHeaderSelfcoreMidDecorationSum k middle entryMark size flatStrong inner histograms
          ⟨j.val+1,by omega⟩ (history++[[key.1,key.2.1]]) (degrees++[key.2.2]))).sum,degrees) := by
  rw [standalone_valid_header_selfcore_mid_literal_rec_restores_and_counts,
    standaloneValidHeaderSelfcoreMidDecorationSum.eq_def,dite_eq_right notTerminal]
  exact congrArg (fun value : Int => (value,degrees))
    (standalone_valid_header_selfcore_M_table_WHOLE_weighted_callbacks s vertices sizeV h x r hx hr xr
      (middle j.val) counted (fun key => standaloneValidHeaderSelfcoreMidDecorationSum k middle entryMark size flatStrong inner histograms
        ⟨j.val+1,by omega⟩ (history++[[key.1,key.2.1]]) (degrees++[key.2.2])))

theorem standalone_valid_header_selfcore_mid_terminal_Is_WHOLE_original_count
    {V : Type} (s : Nat) (vertices : FiniteListing V) (sizeV : vertices.elements.length=s+2)
    (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (flatStrong : Int) (inner : FiniteWeightedTable Nat) (counted : StandaloneValidHeaderSelfcoreIsTableModels s inner)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int) :
    standaloneValidHeaderSelfcoreMidTerminal false s flatStrong inner history degrees histograms=
      ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
        (fun graph => histograms (history++[[graphInDegree vertices graph.val.val.val r]]) degrees)).sum :=
  standalone_valid_header_selfcore_Is_table_WHOLE_weighted_callbacks s vertices sizeV h x r hx hr xr inner counted
    (fun q => histograms (history++[[q]]) degrees)

theorem standalone_valid_header_selfcore_mid_terminal_FS_WHOLE_graph_subset_count
    {V : Type} (s : Nat) (vertices : FiniteListing V) (sizeV : vertices.elements.length=s+1) (h : V)
    (inner : FiniteWeightedTable Nat) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int) :
    standaloneValidHeaderSelfcoreMidTerminal true s (FlatStrongNumber (s+1) : Int) inner history degrees histograms=
      ((flatStrongGraphListing vertices h).elements.map (fun _ =>
        ((predicateCandidates vertices.elements).map (fun selected =>
          histograms (history++[[selectionSize vertices.elements selected]]) degrees)).sum)).sum := by
  have subsets := subset_integer_size_sum vertices (fun q => histograms (history++[[q]]) degrees)
  rw [standalone_cfg_prefix_as_range,sizeV] at subsets
  rw [finite_listing_constant_integer,flat_marked_physical_flat_strong_native_count vertices h,sizeV,subsets]
  simp only [standaloneValidHeaderSelfcoreMidTerminal,ite_true,Int.mul_assoc,sum_map_mul_left_integer]
  exact Int.mul_comm _ _

end ReducibleFlow.Formal

