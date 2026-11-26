module
public import Init.Data.Rat.Lemmas
public import Init.Data.List.Sort.Basic

@[expose] public section
/-!
# Independent graph-enumeration interfaces (uncompressed development)
Only canonical Lean core is imported. Reviewed implementation holes have
complete selected defining equations; Solution supplies admission-free values.
T1/T2 is literal, and graph populations
are explicit. Every claim is all-order, with its stated boundary hypotheses.
Basic path/SEM coverage lists may contain duplicates; counted FiniteListings
are complete and duplicate-free. Selected population-enumerator order is
irrelevant by the permutation/observation theorems. See INTERFACE_COVERAGE.json
for principal-row coverage and the separate publication-size gate.
-/
@[expose] public section
noncomputable section
set_option maxErrors 1000
namespace ReducibleFlow.Formal
section PublicationInitialUniverses
universe u w
variable {V : Type u}
/-- Reflexive directed reachability, built by appending one edge. -/
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c
/-- Strong connectivity includes every ordered pair of vertices. -/
def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b
/-- Edges remaining after deletion of a vertex. -/
def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop := a ≠ x ∧ b ≠ x ∧ E a b
/-- Mutual reachability in the specified relation. -/
def SameSCC (E : V → V → Prop) (a b : V) : Prop := Reach E a b ∧ Reach E b a
/-- Domination with endpoint cases explicit; otherwise deletion blocks paths. -/
def Dominates (E : V → V → Prop) (root x target : V) : Prop := x = root ∨ x = target ∨ ¬ Reach (deleteVertex E x) root target
/-- No edge closes a directed walk into a cycle. -/
def Acyclic (F : V → V → Prop) : Prop := ∀ u v, F u v → ¬ Reach F v u
/-- Acyclic retained edges; each omitted edge returns to a tail dominator. -/
def HUreducible (E : V → V → Prop) (root : V) : Prop := ∃ F : V → V → Prop, (∀ u v, F u v → E u v) ∧ Acyclic F ∧ (∀ u v, E u v → ¬ F u v → Dominates E root v u)
/-- The actual SCC containing t after deleting root; root itself is excluded. -/
def DeletedSCC (E : V → V → Prop) (root t v : V) : Prop := v ≠ root ∧ SameSCC (deleteVertex E root) t v
/-- All edges entering the same deleted SCC have the same target. -/
def SingleEntryAfterDeletion (E : V → V → Prop) : Prop := ∀ root t, t ≠ root → ∀ u v p q, ¬ DeletedSCC E root t u → DeletedSCC E root t v → ¬ DeletedSCC E root t p → DeletedSCC E
    root t q → E u v → E p q → v = q
def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v
def dropLoop (E : V → V → Prop) (x a b : V) : Prop := E a b ∧ ¬ (a = x ∧ b = x)
abbrev Survivors (v : V) := {x : V // x ≠ v}
noncomputable def mergeMap (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩
def contractRelation (E : V → V → Prop) (u v : V) (different : u ≠ v) (a b : Survivors v) : Prop := ∃ x y, E x y ∧ mergeMap u v different x = a ∧ mergeMap u v different y = b
/-- T1 deletes an existing loop; T2 merges an actual unique predecessor edge.
The vertex removed by T2 cannot be the root. The terminal graph is the
edgeless singleton, not an arbitrary acyclic graph. -/
inductive T1T2Collapse : {V : Type u} → (V → V → Prop) → V → Prop where
  | terminal {V : Type u} {E : V → V → Prop} {root : V}
      (single : ∀ v, v = root) (empty : ∀ a b, ¬ E a b) : T1T2Collapse E root
  | loop {V : Type u} {E : V → V → Prop} {root x : V}
      (edge : E x x) (rest : T1T2Collapse (dropLoop E x) root) : T1T2Collapse E root
  | merge {V : Type u} {E : V → V → Prop} {root u v : V}
      (edge : E u v) (different : u ≠ v) (notRoot : root ≠ v)
      (unique : ∀ x, E x v → x = u)
      (rest : T1T2Collapse (contractRelation E u v different) ⟨root, notRoot⟩) :
      T1T2Collapse E root
def insertEdge (E : V → V → Prop) (a b u v : V) : Prop := E u v ∨ (u = a ∧ v = b)
def inside (E : V → V → Prop) (S : V → Prop) (a b : V) : Prop := S a ∧ S b ∧ E a b
inductive Walk (E : V → V → Prop) : V → List V → V → Prop where
  | nil {a} : Walk E a [] a
  | cons {a b c xs} : E a b → Walk E b xs c → Walk E a (a :: xs) c
inductive Path (E : V → V → Prop) : V → List V → V → Prop where
  | nil {a} : Path E a [] a
  | cons {a b c xs} : E a b → Path E b xs c →
      a ∉ xs ++ [c] → Path E a (a :: xs) c
structure SimpleCycle (E : V → V → Prop) (a : V) (xs : List V) : Prop where
  walk : Walk E a xs a
  nonempty : xs ≠ []
  nodup : xs.Nodup
def HasCycleHeaders (E : V → V → Prop) (root : V) : Prop := ∀ a xs, SimpleCycle E a xs → ∃ d, d ∈ xs ∧ ∀ w, w ∈ xs → Dominates E root d w
/-- Complete duplicate-free listings specify ordinary finite cardinality;
their construction is a proof witness, not the counting algorithm. -/
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements
noncomputable def finiteCardinality {A : Type u} (finite : Nonempty (FiniteListing A)) : Nat := (Classical.choice finite).elements.length
def finListing (n : Nat) : FiniteListing (Fin n) := ⟨List.finRange n, by sorry, by sorry⟩
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v
def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root
def Sink (E : V → V → Prop) (sink : V) : Prop := ∀ v, ¬ E sink v
def withoutLoops (E : V → V → Prop) (a b : V) : Prop := a ≠ b ∧ E a b
abbrev SimpleCoreFamily (Q : (V → V → Prop) → Prop) := {E : V → V → Prop // Loopless E ∧ Q E}
/-- Only finiteness proofs are left open; both counted populations are explicit. -/
theorem graph_family_finite (vertices : FiniteListing V) (Q : (V → V → Prop) → Prop) : Nonempty (FiniteListing {E // Q E}) := by sorry
theorem core_family_finite (vertices : FiniteListing V) (Q : (V → V → Prop) → Prop) : Nonempty (FiniteListing (SimpleCoreFamily Q)) := by sorry
noncomputable def labeledCount (vertices : FiniteListing V) (Q : (V → V → Prop) → Prop) : Nat := finiteCardinality (graph_family_finite vertices Q)
noncomputable def simpleLabeledCount (vertices : FiniteListing V) (Q : (V → V → Prop) → Prop) : Nat := finiteCardinality (core_family_finite vertices Q)
def RootedReducible (root : V) (E : V → V → Prop) : Prop := Flow E root ∧ T1T2Collapse E root
def RootedSource (root : V) (E : V → V → Prop) : Prop := RootedReducible root E ∧ Source E root
def RootedSourceSink (root sink : V) (E : V → V → Prop) : Prop := RootedReducible root E ∧ Source E root ∧ Sink E sink ∧ ∀ v, Reach E v sink
structure GraphIso {V : Type u} {W : Type w}
    (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)
def RootedIsomorphic (root : V) (E F : V → V → Prop) : Prop := ∃ iso : GraphIso E F, iso.forward root = root
def rootedFamilySetoid (root : V) (P : (V → V → Prop) → Prop) : Setoid {E // P E} where
  r := fun a b => RootedIsomorphic root a.val b.val
  iseqv := by sorry
abbrev SimpleReducible (root : V) := {E : V → V → Prop // Loopless E ∧ Flow E root ∧ T1T2Collapse E root}
abbrev LoopySourceReducible (root : V) := {F : V → V → Prop // Source F root ∧ Flow F root ∧ T1T2Collapse F root}
def SimpleReducibleOrbits (root : V) := Quotient (rootedFamilySetoid root (fun E => Loopless E ∧ Flow E root ∧ T1T2Collapse E root))
def LoopySourceOrbits (root : V) := Quotient (rootedFamilySetoid root (fun F => Source F root ∧ Flow F root ∧ T1T2Collapse F root))
theorem simple_orbits_finite (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V) : Nonempty (FiniteListing (SimpleReducibleOrbits root)) := by sorry
theorem source_orbits_finite (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V) : Nonempty (FiniteListing (LoopySourceOrbits root)) := by sorry
def encodeEntryLoops (E : V → V → Prop) (root a b : V) : Prop := b ≠ root ∧ ((a = b ∧ E a root) ∨ (a ≠ b ∧ E a b))
def decodeEntryLoops (F : V → V → Prop) (root a b : V) : Prop := a ≠ b ∧ ((b = root ∧ F a a) ∨ (b ≠ root ∧ F a b))
def encodeFamily (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V)
    (graph : SimpleReducible root) : LoopySourceReducible root := ⟨encodeEntryLoops graph.val root, by sorry⟩
def decodeFamily (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V)
    (graph : LoopySourceReducible root) : SimpleReducible root := ⟨decodeEntryLoops graph.val root, by sorry⟩
/-- The manuscript's all-orders SEM characterization, with finiteness explicit. -/
theorem all_root_hu_iff_sem {E : V → V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) : (∀ root, HUreducible E root) ↔ SingleEntryAfterDeletion E :=
    by sorry
theorem sem_characterization {E : V → V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) : (∀ root, T1T2Collapse E root) ↔ SingleEntryAfterDeletion E
    := by sorry
theorem finite_collapse_iff_hu {E : V → V → Prop} {root : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) : T1T2Collapse E root ↔ HUreducible E root :=
    by sorry
theorem everywhere_reversal {E : V → V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) : ∀ root,
    T1T2Collapse (fun a b => E b a) root := by sorry
theorem reducible_under_deletion {E F : V → V → Prop} {root : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (subset : ∀ u v, F u v → E u v) (flow : Flow F root) (reducible
    : T1T2Collapse E root) : T1T2Collapse F root := by sorry
theorem reducible_backedge_insertion {E : V → V → Prop} {root a b : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) (reducible : T1T2Collapse E root)
    (dom : Dominates E root b a) : T1T2Collapse (insertEdge E a b) root := by sorry
theorem labeled_unrestricted_loop_factor (n : Nat) (Q : (Fin n → Fin n → Prop) → Prop) (invariance : ∀ E, Q E ↔ Q (withoutLoops E)) : labeledCount (finListing n) Q =
    simpleLabeledCount (finListing n) Q * 2 ^ n := by sorry
theorem labeled_reducible_loop_factor {n : Nat} (root : Fin n) : labeledCount (finListing n) (RootedReducible root) = simpleLabeledCount (finListing n) (RootedReducible root) * 2 ^
    n := by sorry
theorem labeled_source_loop_factor {n : Nat} (root : Fin n) : labeledCount (finListing n) (RootedSource root) = simpleLabeledCount (finListing n) (RootedSource root) * 2 ^ (n - 1)
    := by sorry
theorem labeled_source_sink_loop_factor {n : Nat} (root sink : Fin n) : labeledCount (finListing n) (RootedSourceSink root sink) = simpleLabeledCount (finListing n)
    (RootedSourceSink root sink) * 2 ^ (n - 2) := by sorry
theorem labeled_entry_edge_factor {n : Nat} (root : Fin n) : simpleLabeledCount (finListing n) (RootedReducible root) = 2 ^ (n - 1) * simpleLabeledCount (finListing n)
    (RootedSource root) := by sorry
theorem family_decode_encode (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V) (graph : SimpleReducible root) : decodeFamily vertices complete root (encodeFamily
    vertices complete root graph) = graph := by sorry
theorem family_encode_decode (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V) (graph : LoopySourceReducible root) : encodeFamily vertices complete root (decodeFamily
    vertices complete root graph) = graph := by sorry
theorem encoding_respects_iso {root : V} {E F : V → V → Prop} (isomorphic : RootedIsomorphic root E F) : RootedIsomorphic root (encodeEntryLoops E root) (encodeEntryLoops F root)
    := by sorry
theorem decoding_respects_iso {root : V} {E F : V → V → Prop} (isomorphic : RootedIsomorphic root E F) : RootedIsomorphic root (decodeEntryLoops E root) (decodeEntryLoops F root)
    := by sorry
theorem loop_encoding_unlabeled_counts (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V) : finiteCardinality (simple_orbits_finite vertices complete root) =
    finiteCardinality (source_orbits_finite vertices complete root) := by sorry
theorem cycle_header_characterization {E : V → V → Prop} {root : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) : T1T2Collapse E root ↔ HasCycleHeaders
    E root := by sorry
theorem reducible_strong_set_header {E : V → V → Prop} {root : V} {S : V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices) (reducible : T1T2Collapse E root) (nonempty : ∃
    v, S v) (strong : ∀ a b, S a → S b → Reach (inside E S) a b) : ∃ k, S k ∧ (S root → k = root) ∧ ∀ w, S w → Dominates E root k w := by sorry
theorem reducible_scc_header {E : V → V → Prop} {root t : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) (reducible : T1T2Collapse E root) (ht : t ≠
    root) : ∃ k, DeletedSCC E root t k ∧ (∀ w, DeletedSCC E root t w → Dominates E root k w) ∧ (∀ u v, ¬ DeletedSCC E root t u → DeletedSCC E root t v → E u v → v = k) ∧ (∃ xs,
    Path E root xs k ∧ ∀ w, w ∈ xs → ¬ DeletedSCC E root t w) := by sorry
theorem common_entry_path_split {E : V → V → Prop} {S : V → Prop} {root k target : V} {xs : List V} (entry : ∀ u v, ¬ S u → S v → E u v → v = k) (outsideRoot : ¬ S root) (targetIn
    : S target) (path : Path E root xs target) : ∃ ps qs, Path E root ps k ∧ Path (inside E S) k qs target ∧ xs = ps ++ qs ∧ ∀ w, w ∈ ps → ¬ S w := by sorry
/-! Independent counting populations: no table, oracle or program is a premise. -/
def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)
def NatPrefixSum (n : Nat) (weight : Nat → Nat) : Nat := ((finListing n).elements.map (fun i => weight i.val)).sum
def IntPrefixSum (n : Nat) (weight : Nat → Int) : Int := ((finListing n).elements.map (fun i => weight i.val)).sum
def AlternatingSign (n : Nat) : Int := (-1 : Int) ^ n
noncomputable def selectionSize (labels : List V) (selected : V → Prop) : Nat := by
  classical
  exact (labels.filter (fun v => decide (selected v))).length
def ValidHeader (E : V → V → Prop) := {h : V // T1T2Collapse E h}
theorem listed_subtype_finite (listing : FiniteListing V) (P : V → Prop) : Nonempty (FiniteListing {v // P v}) := by sorry
noncomputable def ValidHeaderNumber (listing : FiniteListing V) (E : V → V → Prop) : Nat := finiteCardinality (listed_subtype_finite listing (T1T2Collapse E))
def RootSubsetGraph (V : Type u) (selected : V → Prop) := {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}
noncomputable def RootSubsetNumber (listing : FiniteListing V) (selected : V → Prop) : Nat := finiteCardinality (graph_family_finite listing (fun E => Strong E ∧ Loopless E ∧ ∀ h,
    selected h → T1T2Collapse E h))
def initialRootSubset (m s : Nat) (v : Fin m) : Prop := v.val < s
noncomputable def RootMomentNumber (m s : Nat) : Nat := RootSubsetNumber (finListing m) (initialRootSubset m s)
def HeaderDistributionFamily (V : Type u) (listing : FiniteListing V) (j : Nat) := {E : V → V → Prop // Strong E ∧ Loopless E ∧ ValidHeaderNumber listing E = j}
noncomputable def HeaderDistribution (m j : Nat) : Nat := finiteCardinality (graph_family_finite (finListing m) (fun E => Strong E ∧ Loopless E ∧ ValidHeaderNumber (finListing m) E
    = j))
def StrongSimpleGraph (V : Type u) := {E : V → V → Prop // Strong E ∧ Loopless E}
def StrongRootedGraph (V : Type u) (h : V) := {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}
noncomputable def StrongRootNumber : Nat → Nat
  | 0 => 0
  | n + 1 => finiteCardinality (graph_family_finite (finListing (n+1))
      (fun E => Strong E ∧ Loopless E ∧ T1T2Collapse E ⟨0,Nat.zero_lt_succ n⟩))
noncomputable def EverywhereStrongNumber (m : Nat) : Nat := RootSubsetNumber (finListing m) (fun _ => True)
noncomputable def StrongSimpleNumber (m : Nat) : Nat := finiteCardinality (graph_family_finite (finListing m) (fun E => Strong E ∧ Loopless E))
def SomewhereStrongGraph (V : Type u) := {graph : StrongSimpleGraph V // ∃ h, T1T2Collapse graph.val h}
theorem somewhere_population_finite (m : Nat) : Nonempty (FiniteListing (SomewhereStrongGraph (Fin m))) := by sorry
noncomputable def SomewhereStrongNumber (m : Nat) : Nat := finiteCardinality (somewhere_population_finite m)
theorem root_subset_number_equal_size (listing : FiniteListing V) (P Q : V → Prop) (same : selectionSize listing.elements P = selectionSize listing.elements Q) : RootSubsetNumber
    listing P = RootSubsetNumber listing Q := by sorry
theorem root_moment_independent_subset (m s : Nat) (bounded : s ≤ m) (selected : Fin m → Prop) (size : selectionSize (finListing m).elements selected = s) : RootSubsetNumber
    (finListing m) selected = RootMomentNumber m s := by sorry
theorem root_moment_binomial_identity (m s : Nat) (bounded : s ≤ m) : Binomial m s * RootMomentNumber m s = NatPrefixSum (m + 1) (fun j => Binomial j s * HeaderDistribution m j) :=
    by sorry
theorem header_distribution_binomial_inversion (m j : Nat) (bounded : j ≤ m) : (HeaderDistribution m j : Int) = IntPrefixSum (m - j + 1) (fun t => AlternatingSign t * (Binomial (j
    + t) j : Int) * (Binomial m (j + t) : Int) * (RootMomentNumber m (j + t) : Int)) := by sorry
theorem valid_header_number_not_one {E : V → V → Prop} (listing : FiniteListing V) (size : 2 ≤ listing.elements.length) (strong : Strong E) : ValidHeaderNumber listing E ≠ 1 := by
    sorry
theorem header_distribution_one_zero (m : Nat) (nontrivial : 2 ≤ m) : HeaderDistribution m 1 = 0 := by sorry
theorem one_header_moment_identity (m : Nat) (nontrivial : 2 ≤ m) : IntPrefixSum m (fun t => AlternatingSign t * ((t + 1 : Nat) : Int) * (Binomial m (t + 1) : Int) *
    (RootMomentNumber m (t + 1) : Int)) = 0 := by sorry
theorem somewhere_strong_inclusion_exclusion (m : Nat) : (SomewhereStrongNumber m : Int) = IntPrefixSum m (fun t => AlternatingSign (t + 2) * (Binomial m (t + 1) : Int) *
    (RootMomentNumber m (t + 1) : Int)) := by sorry
theorem root_moment_one (m : Nat) (positive : 1 ≤ m) : RootMomentNumber m 1 = StrongRootNumber m := by sorry
theorem root_moment_all (m : Nat) : RootMomentNumber m m = EverywhereStrongNumber m := by sorry
theorem everywhere_strong_number_distribution (m : Nat) : EverywhereStrongNumber m = HeaderDistribution m m := by sorry
theorem header_distribution_total_mass (m : Nat) : ((finListing (m + 1)).elements.map (fun j => HeaderDistribution m j.val)).sum = StrongSimpleNumber m := by sorry
theorem sink_scc_header_reducible {E : V → V → Prop} {h t b : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (valid : T1T2Collapse E h) (member :
    DeletedSCC E h t b) (entry : ∀ u v, ¬ DeletedSCC E h t u → DeletedSCC E h t v → E u v → v = b) (sink : ∀ u v, DeletedSCC E h t u → ¬ DeletedSCC E h t v → E u v → v = h) :
    T1T2Collapse E b := by sorry
theorem second_valid_header {E : V → V → Prop} {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (valid : T1T2Collapse E h) (nontrivial : ∃ v, v ≠ h) :
    ∃ b, b ≠ h ∧ T1T2Collapse E b := by sorry
/-! A numerical recurrence specification with graph-defined output counts.
Every intermediate table is constrained by its boundary and recurrence
equations; no unspecified counting function is selected by the Comparator. -/
structure LabeledRecurrenceSpecification
    (B D : Nat → Nat → Nat) (A : Nat → Nat → Nat → Nat)
    (G : Nat → Nat → Nat → Int) (H : Nat → Nat → Nat → Nat → Int) : Prop where
  blockEmpty : ∀ k, B 0 k = if k = 0 then 1 else 0
  blockZero : ∀ n, B (n+1) 0 = 0
  blockStep : ∀ n k, B (n+1) (k+1) = NatPrefixSum (n+1) (fun i =>
    Binomial n i * (i+1) * StrongRootNumber (i+1) * B (n-i) k)
  dagZero : ∀ n, (D n 0 : Int) = if n = 0 then 1 else 0
  dagAbove : ∀ n k, n < k → D n k = 0
  dagStep : ∀ n k, 0 < k → k ≤ n → (D n k : Int) =
    IntPrefixSum k (fun j => AlternatingSign (j+2) * IntPrefixSum (n-k+1) (fun i =>
      (Binomial n (j+1+i) : Int) * B (j+1+i) (j+1) *
      (2^((j+1+i)*(k-(j+1))) : Nat) * D (n-(j+1+i)) (k-(j+1))))
  reachZero : ∀ a n, (A a n 0 : Int) = if n = 0 then 1 else 0
  reachStep : ∀ a n k, (A a n k : Int) = (2^(a*k) : Nat) * (D n k : Int) -
    IntPrefixSum k (fun m => IntPrefixSum (n+1) (fun s =>
      (Binomial n s : Int) * A a s m * (2^((n-s)*m) : Nat) * D (n-s) (k-m)))
  marked : ∀ u v k, G u v k = IntPrefixSum (k+1) (fun m => AlternatingSign m *
    (D u (k-m) : Int) * B v m * (2^(u*m) : Nat))
  markedReachZero : ∀ a u v, H a u v 0 = if u = 0 ∧ v = 0 then 1 else 0
  markedReachStep : ∀ a u v k, H a u v k = (2^(a*k) : Nat) * G u v k -
    IntPrefixSum k (fun m => IntPrefixSum (u+1) (fun i => IntPrefixSum (v+1) (fun j =>
      (Binomial u i : Int) * Binomial v j * H a i j m *
        (2^((u-i)*m) : Nat) * G (u-i) (v-j) (k-m))))
  sourceCount : ∀ n (h : Fin n), (simpleLabeledCount (finListing n) (RootedSource h) : Int) =
    IntPrefixSum n (fun k => (A 1 (n-1) k : Int))
  rootedCount : ∀ n (h : Fin n), (simpleLabeledCount (finListing n) (RootedReducible h) : Int) =
    IntPrefixSum n (fun m => (Binomial (n-1) m : Int) *
      ((StrongRootNumber (m+1) : Int) * IntPrefixSum (n-(m+1)+1)
        (fun k => (A (m+1) (n-(m+1)) k : Int))))
  rootSeed : StrongRootNumber 1 = 1
  strongCount : ∀ n, 0 < n → (StrongRootNumber (n+1) : Int) =
    IntPrefixSum (n+1) (fun m => (Binomial n m : Int) * (2^(n-m) : Nat) *
      IntPrefixSum (n+1) (fun k => H 1 (n-m) m k))
theorem labeled_recurrence_specification_exists : ∃ B D A G H, LabeledRecurrenceSpecification B D A G H := by sorry
/-! Explicit cached arithmetic algorithm and its output/cost interfaces. -/
inductive CachedIntExpr (Address : Type u) where
  | literal : Int → CachedIntExpr Address
  | read : Address → CachedIntExpr Address
  | add : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | sub : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | mul : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
def CachedIntExpr.eval {Address : Type u} (values : Address → Int) : CachedIntExpr Address → Int
  | .literal value => value
  | .read address => values address
  | .add first second => first.eval values + second.eval values
  | .sub first second => first.eval values - second.eval values
  | .mul first second => first.eval values * second.eval values
def CachedIntExpr.operations {Address : Type u} : CachedIntExpr Address → Nat
  | .literal _ => 0
  | .read _ => 0
  | .add first second => first.operations + second.operations + 1
  | .sub first second => first.operations + second.operations + 1
  | .mul first second => first.operations + second.operations + 1
def cachedListSum {Address : Type u} : List (CachedIntExpr Address) → CachedIntExpr Address
  | [] => .literal 0
  | first :: rest => .add first (cachedListSum rest)
def cachedPrefixSum {Address : Type u} (n : Nat) (term : Nat → CachedIntExpr Address) : CachedIntExpr Address := cachedListSum ((finListing n).elements.map (fun i => term i.val))
def cachedStore {Address : Type u} [DecidableEq Address] (values : Address → Int) (target : Address) (value : Int) : Address → Int := fun address => if address = target then value
    else values address
def executeCachedExpressions {Address : Type u} [DecidableEq Address]
    (expression : Address → CachedIntExpr Address) : List Address → (Address → Int) → (Address → Int)
  | [], values => values
  | target :: rest, values => executeCachedExpressions expression rest
      (cachedStore values target ((expression target).eval values))
def cachedProgramOperations {Address : Type u} (expression : Address → CachedIntExpr Address) (cells : List Address) : Nat := (cells.map (fun target => (expression
    target).operations)).sum
inductive LabeledTableAddress where
  | binomial : Nat → Nat → LabeledTableAddress
  | dyadic : Nat → LabeledTableAddress
  | strong : Nat → LabeledTableAddress
  | blocks : Nat → Nat → LabeledTableAddress
  | acyclic : Nat → Nat → LabeledTableAddress
  | reachable : Nat → Nat → Nat → LabeledTableAddress
  | marked : Nat → Nat → Nat → LabeledTableAddress
  | markedReachable : Nat → Nat → Nat → Nat → LabeledTableAddress
  | source : Nat → LabeledTableAddress
  | rooted : Nat → LabeledTableAddress
  deriving DecidableEq
abbrev LabeledTableExpr := CachedIntExpr LabeledTableAddress
def labeledStrongExpression : Nat → LabeledTableExpr
  | 0 => .literal 0
  | 1 => .literal 1
  | n + 2 => cachedPrefixSum (n + 2) (fun m =>
      .mul (.mul (.read (.binomial (n + 1) m)) (.read (.dyadic (n + 1 - m))))
        (cachedPrefixSum (n + 2) (fun k => .read (.markedReachable 1 (n + 1 - m) m k))))
def labeledBlockExpression : Nat → Nat → LabeledTableExpr
  | 0, k => .literal (if k = 0 then 1 else 0)
  | _n + 1, 0 => .literal 0
  | n + 1, k + 1 => cachedPrefixSum (n + 1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n i)) (.literal (i + 1))) (.read (.strong (i + 1))))
        (.read (.blocks (n - i) k)))
def labeledAcyclicExpression (n k : Nat) : LabeledTableExpr := if k = 0 then .literal (if n = 0 then 1 else 0) else if k ≤ n then cachedPrefixSum k (fun j => .mul (.literal
    (AlternatingSign (j + 2))) (cachedPrefixSum (n - k + 1) (fun i => .mul (.mul (.mul (.read (.binomial n (j + 1 + i))) (.read (.blocks (j + 1 + i) (j + 1)))) (.read (.dyadic ((j
    + 1 + i) * (k - (j + 1)))))) (.read (.acyclic (n - (j + 1 + i)) (k - (j + 1))))))) else .literal 0
def labeledReachableExpression (a n k : Nat) : LabeledTableExpr := if k = 0 then .literal (if n = 0 then 1 else 0) else .sub (.mul (.read (.dyadic (a * k))) (.read (.acyclic n k)))
    (cachedPrefixSum k (fun m => cachedPrefixSum (n + 1) (fun s => .mul (.mul (.mul (.read (.binomial n s)) (.read (.reachable a s m))) (.read (.dyadic ((n - s) * m)))) (.read
    (.acyclic (n - s) (k - m))))))
def labeledMarkedExpression (unmarked marked k : Nat) : LabeledTableExpr := cachedPrefixSum (k + 1) (fun m => .mul (.mul (.mul (.literal (AlternatingSign m)) (.read (.acyclic
    unmarked (k - m)))) (.read (.blocks marked m))) (.read (.dyadic (unmarked * m))))
def labeledMarkedReachableExpression (a unmarked marked k : Nat) : LabeledTableExpr := if k = 0 then .literal (if unmarked = 0 ∧ marked = 0 then 1 else 0) else .sub (.mul (.read
    (.dyadic (a * k))) (.read (.marked unmarked marked k))) (cachedPrefixSum k (fun m => cachedPrefixSum (unmarked + 1) (fun i => cachedPrefixSum (marked + 1) (fun j => .mul (.mul
    (.mul (.mul (.read (.binomial unmarked i)) (.read (.binomial marked j))) (.read (.markedReachable a i j m))) (.read (.dyadic ((unmarked - i) * m)))) (.read (.marked (unmarked -
    i) (marked - j) (k - m)))))))
noncomputable def labeledSourceExpression : Nat → LabeledTableExpr := by sorry
theorem labeled_source_expression_zero_spec : labeledSourceExpression 0 = .literal 0 := by sorry
theorem labeled_source_expression_succ_spec (n : Nat) : labeledSourceExpression (n+1) = cachedPrefixSum (n+1) (fun k => .read (.reachable 1 n k)) := by sorry
noncomputable def labeledRootedExpression : Nat → LabeledTableExpr := by sorry
theorem labeled_rooted_expression_zero_spec : labeledRootedExpression 0 = .literal 0 := by sorry
theorem labeled_rooted_expression_succ_spec (n : Nat) : labeledRootedExpression (n+1) = .mul (.read (.dyadic n)) (.read (.source (n+1))) := by sorry
def labeledTableExpression : LabeledTableAddress → LabeledTableExpr
  | .binomial 0 k => .literal (if k = 0 then 1 else 0)
  | .binomial (_n + 1) 0 => .literal 1
  | .binomial (n + 1) (k + 1) => .add (.read (.binomial n k)) (.read (.binomial n (k + 1)))
  | .dyadic 0 => .literal 1
  | .dyadic (n + 1) => .add (.read (.dyadic n)) (.read (.dyadic n))
  | .strong n => labeledStrongExpression n
  | .blocks n k => labeledBlockExpression n k
  | .acyclic n k => labeledAcyclicExpression n k
  | .reachable a n k => labeledReachableExpression a n k
  | .marked unmarked marked k => labeledMarkedExpression unmarked marked k
  | .markedReachable a unmarked marked k => labeledMarkedReachableExpression a unmarked marked k
  | .source n => labeledSourceExpression n
  | .rooted n => labeledRootedExpression n
def LabeledTableWithin (bound : Nat) : LabeledTableAddress → Prop
  | .binomial n k => n ≤ bound ∧ k ≤ bound
  | .dyadic exponent => exponent ≤ bound * bound
  | .strong n => n ≤ bound
  | .blocks n k => n ≤ bound ∧ k ≤ bound
  | .acyclic n k => n ≤ bound ∧ k ≤ bound
  | .reachable a n k => a ≤ bound ∧ n ≤ bound ∧ k ≤ bound
  | .marked unmarked marked k => unmarked + marked ≤ bound ∧ k ≤ bound
  | .markedReachable a unmarked marked k => a ≤ bound ∧ unmarked + marked ≤ bound ∧ k ≤ bound
  | .source n => n ≤ bound
  | .rooted n => n ≤ bound
def labeledTableMainBase (bound : Nat) : Nat := bound * bound + 1 + (bound + 1) * (bound + 1)
def labeledTableMainRank (bound mass stage index : Nat) : Nat := labeledTableMainBase bound + (mass * 8 + stage) * (bound + 1) + index
def labeledTableRank (bound : Nat) : LabeledTableAddress → Nat
  | .binomial n k => bound * bound + 1 + n * (bound + 1) + k
  | .dyadic exponent => exponent
  | .strong n => labeledTableMainRank bound n 0 0
  | .blocks n k => labeledTableMainRank bound n 1 k
  | .acyclic n k => labeledTableMainRank bound n 2 k
  | .marked unmarked marked k => labeledTableMainRank bound (unmarked + marked) 3 k
  | .reachable _ n k => labeledTableMainRank bound n 4 k
  | .markedReachable _ unmarked marked k => labeledTableMainRank bound (unmarked + marked) 5 k
  | .source n => labeledTableMainRank bound n 6 0
  | .rooted n => labeledTableMainRank bound n 7 0
def listProduct {A : Type u} {B : Type w} (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))
instance labeledTableWithinDecidable (bound : Nat) (address : LabeledTableAddress) :
    Decidable (LabeledTableWithin bound address) := by
  cases address <;> unfold LabeledTableWithin <;> infer_instance
def labeledTableRawCells (bound : Nat) : List LabeledTableAddress :=
  let points := List.range (bound + 1)
  let pairs := listProduct points points
  let triples := listProduct points pairs
  let quadruples := listProduct points triples
  ((List.range (bound * bound + 1)).map LabeledTableAddress.dyadic) ++
    pairs.map (fun p => .binomial p.1 p.2) ++
    points.map LabeledTableAddress.strong ++
    pairs.map (fun p => .blocks p.1 p.2) ++
    pairs.map (fun p => .acyclic p.1 p.2) ++
    triples.map (fun p => .reachable p.1 p.2.1 p.2.2) ++
    triples.map (fun p => .marked p.1 p.2.1 p.2.2) ++
    quadruples.map (fun p => .markedReachable p.1 p.2.1 p.2.2.1 p.2.2.2) ++
    points.map LabeledTableAddress.source ++ points.map LabeledTableAddress.rooted
def labeledTableCells (bound : Nat) : List LabeledTableAddress := (labeledTableRawCells bound).filter (fun address => decide (LabeledTableWithin bound address))
def labeledTableOrderedCells (bound : Nat) : List LabeledTableAddress := (labeledTableCells bound).mergeSort (fun first second => decide (labeledTableRank bound first ≤
    labeledTableRank bound second))
def labeledTableCache (bound : Nat) : LabeledTableAddress → Int := executeCachedExpressions labeledTableExpression (labeledTableOrderedCells bound) (fun _ => 0)
def labeledTableArithmeticWork (bound : Nat) : Nat := cachedProgramOperations labeledTableExpression (labeledTableOrderedCells bound)
noncomputable def CachedIntExpr.intermediates {Address : Type u} (values : Address → Int) : CachedIntExpr Address → List Int := by sorry
noncomputable def cachedExecutionIntermediates {Address : Type u} [DecidableEq Address]
    (expression : Address → CachedIntExpr Address) : List Address → (Address → Int) → List Int := by sorry
def labeledOperandScale (bound : Nat) : Nat := (bound + 1) * (bound + 1)
def labeledTableIntermediates (bound : Nat) : List Int := cachedExecutionIntermediates labeledTableExpression (labeledTableOrderedCells bound) (fun _ => 0)
def IntegerFitsSignedBits (value : Int) (bits : Nat) : Prop := value.natAbs < 2 ^ (bits - 1)
def labeledTableOperandBits (bound : Nat) : Nat := 60 * labeledOperandScale bound + 2
structure CachedBitCostModel (Address : Type u) where
  literal : Int → Nat
  read : Address → Int → Nat
  store : Address → Int → Nat
  add : Int → Int → Nat
  sub : Int → Int → Nat
  mul : Int → Int → Nat
noncomputable def CachedIntExpr.bitWork {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) :
    CachedIntExpr Address → Nat := by sorry
noncomputable def cachedProgramBitWork {Address : Type u} [DecidableEq Address]
    (model : CachedBitCostModel Address) (expression : Address → CachedIntExpr Address) :
    List Address → (Address → Int) → Nat := by sorry
def labeledTableBitWork (model : CachedBitCostModel LabeledTableAddress) (bound : Nat) : Nat := cachedProgramBitWork model labeledTableExpression (labeledTableOrderedCells bound)
    (fun _ => 0)
def fixedWordBitCostModel (multiplication : Nat → Nat) (bits : Nat) : CachedBitCostModel LabeledTableAddress where
  literal := fun _ => 8 * bits
  read := fun _ _ => 8 * bits
  store := fun _ _ => 8 * bits
  add := fun _ _ => 8 * bits
  sub := fun _ _ => 8 * bits
  mul := fun _ _ => multiplication bits
def EventuallyCostDominated (cost upper : Nat → Nat) : Prop := ∃ constant cutoff, ∀ size, cutoff ≤ size → cost size ≤ constant * upper size
def RegularMultiplicationCost (multiplication : Nat → Nat) (growth : Nat) : Prop := (∀ bits, 0 < bits → bits ≤ multiplication bits) ∧ (∀ first second, first ≤ second →
    multiplication first ≤ multiplication second) ∧ (∀ bits, 0 < bits → multiplication (248 * bits) ≤ growth * multiplication bits)
theorem labeled_table_cached_strong_count (bound n : Nat) (positive : 0 < bound) (nBound : n ≤ bound) : labeledTableCache bound (.strong n) = (StrongRootNumber n : Int) := by sorry
theorem labeled_table_cached_source_count (bound n : Nat) (nBound : n + 1 ≤ bound) : labeledTableCache bound (.source (n + 1)) = (simpleLabeledCount (finListing (n + 1))
    (RootedSource ⟨0, Nat.zero_lt_succ n⟩) : Int) := by sorry
theorem labeled_table_cached_rooted_count (bound n : Nat) (nBound : n + 1 ≤ bound) : labeledTableCache bound (.rooted (n + 1)) = (simpleLabeledCount (finListing (n + 1))
    (RootedReducible ⟨0, Nat.zero_lt_succ n⟩) : Int) := by sorry
theorem labeled_table_arithmetic_work_bound (bound : Nat) : labeledTableArithmeticWork bound ≤ 100 * (bound + 1) ^ 7 := by sorry
theorem labeled_table_operands_all_quadratic (bound : Nat) (positive : 0 < bound) : (∀ value, value ∈ labeledTableIntermediates bound → IntegerFitsSignedBits value
    (labeledTableOperandBits bound)) ∧ labeledTableOperandBits bound ≤ 62 * (bound + 1) ^ 2 := by sorry
theorem labeled_table_bit_complexity (multiplication : Nat → Nat) (growth : Nat) (regular : RegularMultiplicationCost multiplication growth) : EventuallyCostDominated (fun bound =>
    labeledTableBitWork (fixedWordBitCostModel multiplication (labeledTableOperandBits bound)) bound) (fun bound => bound ^ 7 * multiplication (bound * bound)) := by sorry
variable {V : Type u}
/-! Sharp edge bound, with ordered endpoint pairs and doubled trees explicit. -/
abbrev DirectedEdge (E : V → V → Prop) := {pair : V × V // E pair.1 pair.2}
theorem publication_edge_population_finite (vertices : FiniteListing V) (E : V → V → Prop) : Nonempty (FiniteListing (DirectedEdge E)) := by sorry
noncomputable def publicationDirectedEdgeNumber (vertices : FiniteListing V) (E : V → V → Prop) : Nat := finiteCardinality (publication_edge_population_finite vertices E)
structure RootedParentTree (V : Type u) (h : V) where
  parent : V → V
  root : parent h = h
  acyclic : Acyclic (fun a b => b ≠ h ∧ a = parent b)
  flow : Flow (fun a b => b ≠ h ∧ a = parent b) h
def TreeArc {h : V} (tree : RootedParentTree V h) (a b : V) : Prop := b ≠ h ∧ a = tree.parent b
def doubledTree {h : V} (tree : RootedParentTree V h) (a b : V) : Prop := TreeArc tree a b ∨ TreeArc tree b a
theorem publication_everywhere_edge_bound {E : V → V → Prop} (vertices : FiniteListing V) (strong : Strong E) (loopless : ∀ v, ¬ E v v) (everywhere : ∀ root, T1T2Collapse E root) :
    publicationDirectedEdgeNumber vertices E ≤ 2 * (vertices.elements.length - 1) := by sorry
theorem publication_doubled_tree_edge_number {h : V} (tree : RootedParentTree V h) (vertices : FiniteListing V) : publicationDirectedEdgeNumber vertices (doubledTree tree) = 2 *
    (vertices.elements.length - 1) := by sorry
theorem doubled_tree_everywhere {h : V} (tree : RootedParentTree V h) (vertices : List V) (complete : ∀ v, v ∈ vertices) : ∀ root, T1T2Collapse (doubledTree tree) root := by sorry
theorem doubled_tree_strong {h : V} (tree : RootedParentTree V h) : Strong (doubledTree tree) := by sorry
theorem doubled_tree_loopless {h : V} (tree : RootedParentTree V h) : ∀ v, ¬ doubledTree tree v v := by sorry
theorem publication_fin_listing_elements (n : Nat) : (finListing n).elements = List.finRange n := by sorry
theorem publication_rooted_setoid_relation (root : V) (P : (V → V → Prop) → Prop) (a b : {E // P E}) : (rootedFamilySetoid root P).r a b ↔ RootedIsomorphic root a.val b.val := by
    sorry
theorem publication_encode_family_value (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V) (graph : SimpleReducible root) : (encodeFamily vertices complete root
    graph).val = encodeEntryLoops graph.val root := by sorry
theorem publication_decode_family_value (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V) (graph : LoopySourceReducible root) : (decodeFamily vertices complete root
    graph).val = decodeEntryLoops graph.val root := by sorry
theorem publication_valid_header_number_spec (listing : FiniteListing V) (E : V → V → Prop) : ValidHeaderNumber listing E = finiteCardinality (listed_subtype_finite listing
    (T1T2Collapse E)) := by sorry
theorem publication_root_subset_number_spec (listing : FiniteListing V) (selected : V → Prop) : RootSubsetNumber listing selected = finiteCardinality (graph_family_finite listing
    (fun E => Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h)) := by sorry
theorem publication_header_distribution_spec (m j : Nat) : HeaderDistribution m j = finiteCardinality (graph_family_finite (finListing m) (fun E => Strong E ∧ Loopless E ∧
    ValidHeaderNumber (finListing m) E = j)) := by sorry
theorem publication_strong_simple_number_spec (m : Nat) : StrongSimpleNumber m = finiteCardinality (graph_family_finite (finListing m) (fun E => Strong E ∧ Loopless E)) := by sorry
theorem publication_somewhere_strong_number_spec (m : Nat) : SomewhereStrongNumber m = finiteCardinality (somewhere_population_finite m) := by sorry
theorem publication_strong_root_number_zero_spec : StrongRootNumber 0 = 0 := by sorry
theorem publication_strong_root_number_succ_spec (n : Nat) : StrongRootNumber (n+1) = finiteCardinality (graph_family_finite (finListing (n+1)) (fun E => Strong E ∧ Loopless E ∧
    T1T2Collapse E ⟨0,Nat.zero_lt_succ n⟩)) := by sorry
theorem publication_address_decision_correct (a b : LabeledTableAddress) : decide (a = b) = true ↔ a = b := by sorry
/-! The two endpoint variants use the same constrained reachable table A. -/
def RootedExit (h exit : V) (E : V → V → Prop) : Prop := RootedReducible h E ∧ ∀ v, Reach E v exit
abbrev FreshSourceSinkGraph (V : Type u) (h : V) := {edges : Option V → Option V → Prop // Loopless edges ∧ RootedSourceSink (some h) none edges}
theorem publication_fresh_source_sink_population_finite (n : Nat) : Nonempty (FiniteListing (FreshSourceSinkGraph (Fin (n+1)) ⟨0,Nat.zero_lt_succ n⟩)) := by sorry
noncomputable def SourceSinkNumber : Nat → Nat := by sorry
noncomputable def RootedExitNumber : Nat → Nat := by sorry
structure SinkExitRecurrenceSpecification (A T : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a, T a 0 0 = 1
  step : ∀ a n k, (T a n k : Int) = (2^n : Nat) * (A a n k : Int) -
    IntPrefixSum n (fun s => (Binomial n s : Int) * IntPrefixSum k (fun m =>
      (T a s m : Int) * (A (a+s) (n-s) (k-m) : Int)))
  one : SourceSinkNumber 1 = 1
  two : SourceSinkNumber 2 = 1
  count : ∀ n, (SourceSinkNumber (n+3) : Int) =
    2 * IntPrefixSum (n+2) (fun k => (T 1 (n+1) k : Int))
  above : ∀ a n k, n < k → T a n k = 0
structure PointedExitRecurrenceSpecification (A F : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a k, F a 0 k = 0
  step : ∀ a n k, (F a (n+1) k : Int) = (A a (n+1) k : Int) -
    IntPrefixSum n (fun s => (Binomial n s : Int) * IntPrefixSum (k+1) (fun m =>
      (F a (s+1) m : Int) * (A (a+(s+1)) (n-s) (k-m) : Int)))
  one : RootedExitNumber 1 = 1
  count : ∀ n, (RootedExitNumber (n+2) : Int) = (StrongRootNumber (n+2) : Int) +
    IntPrefixSum (n+1) (fun m => (Binomial n m : Int) * (StrongRootNumber (m+1) : Int) *
      IntPrefixSum (n+2-(m+1)+1) (fun k => (F (m+1) (n+2-(m+1)) k : Int)))
  above : ∀ a n k, n < k → F a n k = 0
theorem publication_labeled_endpoint_recurrences : ∃ B D A G H T F, LabeledRecurrenceSpecification B D A G H ∧ SinkExitRecurrenceSpecification A T ∧
    PointedExitRecurrenceSpecification A F := by sorry
theorem publication_source_sink_zero_spec : SourceSinkNumber 0 = 0 := by sorry
theorem publication_source_sink_one_spec : SourceSinkNumber 1 = simpleLabeledCount (finListing 1) (RootedSourceSink ⟨0,Nat.zero_lt_succ 0⟩ ⟨0,Nat.zero_lt_succ 0⟩) := by sorry
theorem publication_source_sink_succ_spec (n : Nat) : SourceSinkNumber (n+2) = finiteCardinality (publication_fresh_source_sink_population_finite n) := by sorry
theorem publication_rooted_exit_zero_spec : RootedExitNumber 0 = 0 := by sorry
theorem publication_rooted_exit_one_spec : RootedExitNumber 1 = simpleLabeledCount (finListing 1) (RootedExit ⟨0,Nat.zero_lt_succ 0⟩ ⟨0,Nat.zero_lt_succ 0⟩) := by sorry
theorem publication_rooted_exit_succ_spec (n : Nat) : RootedExitNumber (n+2) = simpleLabeledCount (finListing (n+2)) (RootedExit ⟨0,Nat.lt.step (Nat.zero_lt_succ n)⟩
    ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) := by sorry
theorem publication_intermediates_literal {Address : Type u} (values : Address → Int) (value : Int) : CachedIntExpr.intermediates values (.literal value) = [value] := by sorry
theorem publication_intermediates_read {Address : Type u} (values : Address → Int) (address : Address) : CachedIntExpr.intermediates values (.read address) = [values address] := by
    sorry
theorem publication_intermediates_add {Address : Type u} (values : Address → Int) (first second : CachedIntExpr Address) : CachedIntExpr.intermediates values (.add first second) =
    (first.eval values + second.eval values) :: (first.intermediates values ++ second.intermediates values) := by sorry
theorem publication_intermediates_sub {Address : Type u} (values : Address → Int) (first second : CachedIntExpr Address) : CachedIntExpr.intermediates values (.sub first second) =
    (first.eval values - second.eval values) :: (first.intermediates values ++ second.intermediates values) := by sorry
theorem publication_intermediates_mul {Address : Type u} (values : Address → Int) (first second : CachedIntExpr Address) : CachedIntExpr.intermediates values (.mul first second) =
    (first.eval values * second.eval values) :: (first.intermediates values ++ second.intermediates values) := by sorry
theorem publication_bit_work_literal {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) (value : Int) : CachedIntExpr.bitWork model values (.literal
    value) = model.literal value := by sorry
theorem publication_bit_work_read {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) (address : Address) : CachedIntExpr.bitWork model values (.read
    address) = model.read address (values address) := by sorry
theorem publication_bit_work_add {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) (first second : CachedIntExpr Address) : CachedIntExpr.bitWork
    model values (.add first second) = first.bitWork model values + second.bitWork model values + model.add (first.eval values) (second.eval values) := by sorry
theorem publication_bit_work_sub {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) (first second : CachedIntExpr Address) : CachedIntExpr.bitWork
    model values (.sub first second) = first.bitWork model values + second.bitWork model values + model.sub (first.eval values) (second.eval values) := by sorry
theorem publication_bit_work_mul {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) (first second : CachedIntExpr Address) : CachedIntExpr.bitWork
    model values (.mul first second) = first.bitWork model values + second.bitWork model values + model.mul (first.eval values) (second.eval values) := by sorry
theorem publication_execution_intermediates_nil {Address : Type u} [DecidableEq Address] (expression : Address → CachedIntExpr Address) (values : Address → Int) :
    cachedExecutionIntermediates expression [] values = [] := by sorry
theorem publication_execution_intermediates_cons {Address : Type u} [DecidableEq Address] (expression : Address → CachedIntExpr Address) (values : Address → Int) (target : Address)
    (rest : List Address) : cachedExecutionIntermediates expression (target :: rest) values = (expression target).intermediates values ++ cachedExecutionIntermediates expression
    rest (cachedStore values target ((expression target).eval values)) := by sorry
theorem publication_program_bit_work_nil {Address : Type u} [DecidableEq Address] (model : CachedBitCostModel Address) (expression : Address → CachedIntExpr Address) (values :
    Address → Int) : cachedProgramBitWork model expression [] values = 0 := by sorry
theorem publication_program_bit_work_cons {Address : Type u} [DecidableEq Address] (model : CachedBitCostModel Address) (expression : Address → CachedIntExpr Address) (values :
    Address → Int) (target : Address) (rest : List Address) : cachedProgramBitWork model expression (target :: rest) values = (expression target).bitWork model values + model.store
    target ((expression target).eval values) + cachedProgramBitWork model expression rest (cachedStore values target ((expression target).eval values)) := by sorry
/-! Actual flat, return-leaf, block and all-root populations and their unique rational series. -/
def ValidFlatGraph (V : Type u) (h : V) := {E : V → V → Prop // Strong E ∧ Acyclic (deleteVertex E h) ∧ (∀ v, ¬ E v v) ∧ ∀ root, T1T2Collapse E root}
def attachReturn (E : V → V → Prop) (u h : V) : Option V → Option V → Prop
  | some a, some b => E a b
  | some a, none => a = u
  | none, some b => b = h
  | none, none => False
def returnLeafBase (F : Option V → Option V → Prop) (a b : V) : Prop := F (some a) (some b)
structure ReturnLeafCertificate (h : V) (F : Option V → Option V → Prop) : Prop where
  baseStrong : Strong (returnLeafBase F)
  flat : Acyclic (deleteVertex F (some h))
  loopless : ∀ v, ¬ F v v
  everywhere : ∀ root, T1T2Collapse F root
  outgoing : ∀ v, F none v ↔ v = some h
  incoming : ∃ u, ∀ v, F v none ↔ v = some u
def ReturnLeafGraph (V : Type u) (h : V) := {F : Option V → Option V → Prop // ReturnLeafCertificate h F}
def SeseBlockStructure (V : Type u) := {triple : (V → V → Prop) × (V × V) // (∀ x, ¬ triple.1 x x) ∧ Strong triple.1 ∧ ∀ root, T1T2Collapse (attachReturn triple.1 triple.2.2
    triple.2.1) root}
theorem valid_flat_graphs_finite (vertices : FiniteListing V) (h : V) : Nonempty (FiniteListing (ValidFlatGraph V h)) := by sorry
theorem return_leaf_graphs_finite (vertices : FiniteListing V) (h : V) : Nonempty (FiniteListing (ReturnLeafGraph V h)) := by sorry
theorem sese_block_structures_finite (vertices : FiniteListing V) : Nonempty (FiniteListing (SeseBlockStructure V)) := by sorry
noncomputable def publicationFlatNumber (n : Nat) : Nat := finiteCardinality (valid_flat_graphs_finite (finListing (n+1)) ⟨0,Nat.zero_lt_succ n⟩)
noncomputable def publicationReturnNumber (n : Nat) : Nat := finiteCardinality (return_leaf_graphs_finite (finListing (n+1)) ⟨0,Nat.zero_lt_succ n⟩)
noncomputable def publicationBlockNumber (n : Nat) : Nat := finiteCardinality (sese_block_structures_finite (finListing n))
def Factorial : Nat → Nat | 0 => 1 | n+1 => (n+1) * Factorial n
abbrev RationalSeries := Nat → Rat
def rationalSeriesProduct (first second : RationalSeries) : RationalSeries := fun n => ((List.finRange (n+1)).map (fun i => first i.val * second (n-i.val))).sum
def rationalSeriesOne : RationalSeries := fun n => if n = 0 then 1 else 0
def rationalSeriesShift (series : RationalSeries) : RationalSeries | 0 => 0 | n+1 => series n
def rationalSeriesDerivative (series : RationalSeries) : RationalSeries := fun n => (n+1 : Nat) * series (n+1)
noncomputable def rationalSeriesExp (content : RationalSeries) : RationalSeries := by sorry
def rationalSeriesPower (content : RationalSeries) : Nat → RationalSeries
  | 0 => rationalSeriesOne | k+1 => rationalSeriesProduct (rationalSeriesPower content k) content
def rationalSeriesCompose (outer inner : RationalSeries) : RationalSeries := fun n => ((List.finRange (n+1)).map (fun b => outer b.val * rationalSeriesPower inner b.val n)).sum
noncomputable def publicationFlatCoefficients : RationalSeries := fun n => mkRat (publicationFlatNumber n : Int) (Factorial n)
noncomputable def publicationReturnCoefficients : RationalSeries := fun n => mkRat (publicationReturnNumber n : Int) (Factorial n)
abbrev publicationReturnDenominator (tau : RationalSeries) : RationalSeries := fun n => 2 * rationalSeriesExp tau n - rationalSeriesOne n - 2 * rationalSeriesProduct tau
    (rationalSeriesExp tau) n
abbrev publicationReturnNumerator (tau : RationalSeries) : RationalSeries := rationalSeriesProduct (rationalSeriesProduct tau (rationalSeriesExp tau)) (fun n => 2 *
    rationalSeriesExp tau n - rationalSeriesOne n)
structure PublicationEverywhereSeriesSystem (tau marked blocks : RationalSeries) : Prop where
  tauZero : tau 0 = 0
  flat : publicationFlatCoefficients = rationalSeriesExp tau
  tauEquation : tau = rationalSeriesShift (rationalSeriesProduct
    (fun n => 2 * rationalSeriesExp tau n - rationalSeriesOne n)
    (fun n => 2 * rationalSeriesExp tau n - rationalSeriesOne n - tau n))
  denominatorUnit : publicationReturnDenominator tau 0 = 1
  markedEquation : rationalSeriesProduct (publicationReturnDenominator tau) marked = publicationReturnNumerator tau
  returns : publicationReturnCoefficients = fun n => rationalSeriesExp tau n + marked n
  blockZero : blocks 0 = 0
  blockEquation : blocks = rationalSeriesShift (rationalSeriesCompose publicationReturnCoefficients blocks)
theorem publication_everywhere_series_system : ∃ tau marked blocks, PublicationEverywhereSeriesSystem tau marked blocks ∧ (∀ n, blocks n = mkRat (publicationBlockNumber n : Int)
    (Factorial n)) ∧ (∀ n, mkRat (EverywhereStrongNumber (n+1) : Int) (Factorial n) = rationalSeriesCompose publicationFlatCoefficients blocks n) ∧ (∀ t p c,
    PublicationEverywhereSeriesSystem t p c → t = tau ∧ p = marked ∧ c = blocks) := by sorry
theorem publication_factorial_zero : Factorial 0 = 1 := by sorry
theorem publication_factorial_succ (n : Nat) : Factorial (n+1) = (n+1) * Factorial n := by sorry
theorem publication_shift_zero (series : RationalSeries) : rationalSeriesShift series 0 = 0 := by sorry
theorem publication_shift_succ (series : RationalSeries) (n : Nat) : rationalSeriesShift series (n+1) = series n := by sorry
theorem rational_exp_zero (content : RationalSeries) : rationalSeriesExp content 0 = 1 := by sorry
theorem rational_exp_recurrence (content : RationalSeries) (n : Nat) : rationalSeriesExp content (n+1) = mkRat 1 (n+1) * rationalSeriesProduct (rationalSeriesDerivative content)
    (rationalSeriesExp content) n := by sorry
theorem publication_power_zero (content : RationalSeries) : rationalSeriesPower content 0 = rationalSeriesOne := by sorry
theorem publication_power_succ (content : RationalSeries) (k : Nat) : rationalSeriesPower content (k+1) = rationalSeriesProduct (rationalSeriesPower content k) content := by sorry
theorem publication_attach_old (E : V → V → Prop) (u h a b : V) : attachReturn E u h (some a) (some b) ↔ E a b := by sorry
theorem publication_attach_in (E : V → V → Prop) (u h a : V) : attachReturn E u h (some a) none ↔ a = u := by sorry
theorem publication_attach_out (E : V → V → Prop) (u h b : V) : attachReturn E u h none (some b) ↔ b = h := by sorry
theorem publication_attach_none (E : V → V → Prop) (u h : V) : ¬ attachReturn E u h none none := by sorry
/-! SCC-header elections and a complete two-colour counting recurrence. -/
def inducedRelation (E : V → V → Prop) (S : V → Prop) (a b : {v : V // S v}) : Prop := E a.val b.val
def sccSetoid (E : V → V → Prop) : Setoid V where
  r := SameSCC E
  iseqv := by sorry
def Component (E : V → V → Prop) := Quotient (sccSetoid E)
def componentOf (E : V → V → Prop) (v : V) : Component E := Quotient.mk (sccSetoid E) v
def Condensation (E : V → V → Prop) (C D : Component E) : Prop := C ≠ D ∧ ∃ a b, componentOf E a = C ∧ componentOf E b = D ∧ E a b
abbrev SourceComponent (E : V → V → Prop) := {C : Component E // Source (Condensation E) C}
abbrev HeaderElection (E : V → V → Prop) := ∀ C : SourceComponent E, {v : V // componentOf E v = C.val}
def componentRelation (E : V → V → Prop) (C : Component E) := inducedRelation E (fun v => componentOf E v = C)
def electionRelation (E : V → V → Prop) (election : HeaderElection E) : Option V → Option V → Prop
  | none, none => False
  | none, some v => ∃ C : SourceComponent E, (election C).val = v
  | some _, none => False
  | some a, some b => E a b
def ComponentEntryAt (E : V → V → Prop) (C : Component E) (h : {v : V // componentOf E v = C}) : Prop := ∀ a b, E a b → componentOf E b = C → componentOf E a ≠ C → b = h.val
def NonSourceElectionRegions (E : V → V → Prop) : Prop := ∀ C : Component E, ¬ Source (Condensation E) C → ∃ h : {v : V // componentOf E v = C}, ComponentEntryAt E C h ∧
    T1T2Collapse (componentRelation E C) h
def ValidSourceElection (E : V → V → Prop) (election : HeaderElection E) : Prop := ∀ C : SourceComponent E, T1T2Collapse (componentRelation E C.val) (election C)
def SomeElectionReducible (E : V → V → Prop) : Prop := ∃ election : HeaderElection E, T1T2Collapse (electionRelation E election) none
def EveryElectionReducible (E : V → V → Prop) : Prop := ∀ election : HeaderElection E, T1T2Collapse (electionRelation E election) none
inductive ElectionMode where | some | every
def ElectionModeValid (mode : ElectionMode) (E : V → V → Prop) : Prop :=
  match mode with | .some => SomeElectionReducible E | .every => EveryElectionReducible E
def SourceElectionModeValid (mode : ElectionMode) (E : V → V → Prop) (C : SourceComponent E) : Prop :=
  match mode with
  | .some => ∃ h : {v : V // componentOf E v = C.val}, T1T2Collapse (componentRelation E C.val) h
  | .every => ∀ h : {v : V // componentOf E v = C.val}, T1T2Collapse (componentRelation E C.val) h
theorem election_structure_iff (vertices : FiniteListing V) (E : V → V → Prop) (election : HeaderElection E) : T1T2Collapse (electionRelation E election) none ↔
    NonSourceElectionRegions E ∧ ValidSourceElection E election := by sorry
theorem election_mode_component_iff (vertices : FiniteListing V) (mode : ElectionMode) (E : V → V → Prop) : ElectionModeValid mode E ↔ NonSourceElectionRegions E ∧ ∀ C,
    SourceElectionModeValid mode E C := by sorry
noncomputable def publicationElectionNumber (mode : ElectionMode) (n : Nat) : Nat := simpleLabeledCount (finListing n) (ElectionModeValid mode)
noncomputable def publicationElectionStrongNumber (mode : ElectionMode) (n : Nat) : Nat :=
  match mode with | .some => SomewhereStrongNumber n | .every => EverywhereStrongNumber n
noncomputable def publicationOrdinaryKernel (n : Nat) : Int := (n * StrongRootNumber n : Nat)
noncomputable def publicationCorrectionKernel (mode : ElectionMode) (n : Nat) : Int := (publicationElectionStrongNumber mode n : Int) - publicationOrdinaryKernel n
structure PublicationElectionRecurrence (mode : ElectionMode) (B D : Nat → Nat → Nat → Int) : Prop where
  blockEmpty : ∀ ku km, B 0 ku km = if ku = 0 ∧ km = 0 then 1 else 0
  blockAbove : ∀ n ku km, n < ku+km → B n ku km = 0
  blockZero : ∀ n, B (n+1) 0 0 = 0
  blockStep : ∀ n ku km, B (n+1) ku km = IntPrefixSum (n+1) (fun i => (Binomial n i : Int) *
    ((if 0 < ku then publicationOrdinaryKernel (i+1) * B (n-i) (ku-1) km else 0) +
     (if 0 < km then publicationCorrectionKernel mode (i+1) * B (n-i) ku (km-1) else 0)))
  dagEmpty : ∀ ku km, D 0 ku km = if ku = 0 ∧ km = 0 then 1 else 0
  dagAbove : ∀ n ku km, n < ku+km → D n ku km = 0
  dagZero : ∀ n, D (n+1) 0 0 = 0
  dagStep : ∀ n ku km, ku ≤ n+1 → km ≤ n+1 → D (n+1) ku km =
    IntPrefixSum (ku+1) (fun a => IntPrefixSum (km+1) (fun b => IntPrefixSum (n+1) (fun i =>
      (if a+b = 0 then 0 else AlternatingSign (a+b+1)) * (Binomial (n+1) (i+1) : Int) *
      B (i+1) a b * (2^((i+1)*(ku-a)) : Nat) * D (n-i) (ku-a) (km-b))))
  graphCount : ∀ n, (publicationElectionNumber mode n : Int) =
    IntPrefixSum (n+1) (fun ku => IntPrefixSum (n+1) (fun km => D n ku km))
theorem publication_election_recurrence (mode : ElectionMode) : ∃ B D, PublicationElectionRecurrence mode B D := by sorry
theorem publication_scc_relation (E : V → V → Prop) (a b : V) : (sccSetoid E).r a b ↔ SameSCC E a b := by sorry
theorem publication_election_none (E : V → V → Prop) (election : HeaderElection E) : ¬ electionRelation E election none none := by sorry
theorem publication_election_source (E : V → V → Prop) (election : HeaderElection E) (v : V) : electionRelation E election none (some v) ↔ ∃ C : SourceComponent E, (election C).val
    = v := by sorry
theorem publication_election_no_return (E : V → V → Prop) (election : HeaderElection E) (v : V) : ¬ electionRelation E election (some v) none := by sorry
theorem publication_election_old (E : V → V → Prop) (election : HeaderElection E) (a b : V) : electionRelation E election (some a) (some b) ↔ E a b := by sorry
theorem publication_election_some_kernel (n : Nat) : publicationElectionStrongNumber .some n = SomewhereStrongNumber n := by sorry
theorem publication_election_every_kernel (n : Nat) : publicationElectionStrongNumber .every n = EverywhereStrongNumber n := by sorry
/-! Canonical hierarchies, region assemblies, return composition and peel. -/
def ChildRegion (E : V → V → Prop) (S : V → Prop) (root t v : V) : Prop := S v ∧ DeletedSCC (inside E S) root t v
inductive EntryHierarchy (E : V → V → Prop) : (V → Prop) → V → Prop where
  | node {S root} (rootIn : S root) (entry : ∀ u v, ¬ S u → S v → E u v → v = root)
      (header : V → V) (headerIn : ∀ t, S t → t ≠ root → ChildRegion E S root t (header t))
      (children : ∀ t, S t → t ≠ root → EntryHierarchy E (ChildRegion E S root t) (header t)) : EntryHierarchy E S root
inductive HierarchyDescent (E : V → V → Prop) (S : V → Prop) (root : V) : (V → Prop) → V → Prop where
  | self : HierarchyDescent E S root S root
  | child {P : V → Prop} {p t e : V} (parent : HierarchyDescent E S root P p)
      (member : P t) (different : t ≠ p) (headerIn : ChildRegion E P p t e)
      (certificate : EntryHierarchy E (ChildRegion E P p t) e) : HierarchyDescent E S root (ChildRegion E P p t) e
section CanonicalAssemblies
variable {I : Type w}
def BlockCross (E : V → V → Prop) (label : V → I) (i j : I) : Prop := i ≠ j ∧ ∃ a b, label a = i ∧ label b = j ∧ E a b
structure RegionAssembly (E : V → V → Prop) (root : V) (label : V → I) (header : I → V) : Prop where
  header_in : ∀ i, label (header i) = i
  root_header : header (label root) = root
  strong : ∀ a b, label a = label b → Reach (inside E (fun v => label v = label a)) a b
  reducible : ∀ i, T1T2Collapse (inducedRelation E (fun v => label v = i)) ⟨header i, header_in i⟩
  entry : ∀ a b, E a b → label a ≠ label b → b = header (label b)
  acyclic : Acyclic (BlockCross E label)
  reachable : Flow (BlockCross E label) (label root)
theorem assembly_scc_iff {E : V → V → Prop} {root a b : V} {label : V → I} {header : I → V} (assembly : RegionAssembly E root label header) : SameSCC E a b ↔ label a = label b :=
    by sorry
theorem assembly_reducible {E : V → V → Prop} {root : V} {label : V → I} {header : I → V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (assembly : RegionAssembly E root label
    header) : T1T2Collapse E root := by sorry
theorem canonical_assembly_exists {E : V → V → Prop} {root : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) (reducible : T1T2Collapse E root) : ∃
    header, RegionAssembly E root (componentOf E) header := by sorry
theorem assembly_edge_split {E : V → V → Prop} {root a b : V} {label : V → I} {header : I → V} (assembly : RegionAssembly E root label header) : E a b ↔ (label a = label b ∧ E a b)
    ∨ (label a ≠ label b ∧ b = header (label b) ∧ E a b) := by sorry
theorem assembly_partition_unique {J : Type w} {E : V → V → Prop} {root a b : V} {label : V → I} {header : I → V} {otherLabel : V → J} {otherHeader : J → V} (first : RegionAssembly
    E root label header) (second : RegionAssembly E root otherLabel otherHeader) : label a = label b ↔ otherLabel a = otherLabel b := by sorry
theorem assembly_headers_unique {J : Type w} {E : V → V → Prop} {root t : V} {label : V → I} {header : I → V} {otherLabel : V → J} {otherHeader : J → V} (first : RegionAssembly E
    root label header) (second : RegionAssembly E root otherLabel otherHeader) : header (label t) = otherHeader (otherLabel t) := by sorry
end CanonicalAssemblies
universe v
def quotientRelation {Q : Type v} (E : V → V → Prop) (f : V → Q) (a b : Q) : Prop := a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ E x y
noncomputable def blockVertex (S : V → Prop) (a : V) : Option {w // ¬ S w} := by
  classical
  exact if h : S a then none else some ⟨a, h⟩
def blockRelation (E : V → V → Prop) (S : V → Prop) := quotientRelation E (blockVertex S)
def returnRelation (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) : Option {w // S w} → Option {w // S w} → Prop
  | some a, some d => E a.val d.val
  | some a, none => ∃ w, ¬ S w ∧ E a.val w
  | none, some d => d = b
  | none, none => False
def rootSkeleton (E : V → V → Prop) (h : V) := quotientRelation E (componentOf (deleteVertex E h))
def RootReturnCertificates (E : V → V → Prop) (h : V) : Prop := ∀ t, t ≠ h → ∃ b : {q // DeletedSCC E h t q}, (∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b.val)
    ∧ ∀ root, T1T2Collapse (returnRelation E (DeletedSCC E h t) b) root
def ExitSource (E : V → V → Prop) (S : V → Prop) (a : V) : Prop := S a ∧ ∃ b, ¬ S b ∧ E a b
theorem hierarchy_characterization {E : V → V → Prop} {root : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) : T1T2Collapse E root ↔ EntryHierarchy E
    (fun _ => True) root := by sorry
theorem top_block_escape {E : V → V → Prop} {h t b u v : V} {xs : List V} (entry : ∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b) (headerIn : DeletedSCC E h t b)
    (member : DeletedSCC E h t u) (outside : ¬ DeletedSCC E h t v) (edge : E u v) (path : Path E v xs b) : (∀ w, w ∈ xs → ¬ DeletedSCC E h t w) ∧ h ∈ xs ++ [b] := by sorry
theorem return_composition_iff {E : V → V → Prop} {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (original : T1T2Collapse E h) : (∀ root,
    T1T2Collapse E root) ↔ (∀ root, T1T2Collapse (rootSkeleton E h) root) ∧ RootReturnCertificates E h := by sorry
theorem top_block_unique_exit {E : V → V → Prop} {h t : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root)
    (different : t ≠ h) : ∃ a, ExitSource E (DeletedSCC E h t) a ∧ ∀ w, ExitSource E (DeletedSCC E h t) w → w = a := by sorry
theorem descendant_unique_exit {E : V → V → Prop} {S : V → Prop} {root e outside : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (everywhere : ∀ r,
    T1T2Collapse E r) (initial : EntryHierarchy E (fun _ => True) root) (descent : HierarchyDescent E (fun _ => True) root S e) (proper : ¬ S outside) : ∃ a, ExitSource E S a ∧ ∀
    w, ExitSource E S w → w = a := by sorry
theorem root_condensation_edge_unique {E : V → V → Prop} {h a b c d : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E
    root) (sameSource : componentOf (deleteVertex E h) a = componentOf (deleteVertex E h) c) (sameTarget : componentOf (deleteVertex E h) b = componentOf (deleteVertex E h) d)
    (crossing : componentOf (deleteVertex E h) a ≠ componentOf (deleteVertex E h) b) (first : E a b) (second : E c d) : a = c ∧ b = d := by sorry
theorem root_condensation_edge_realization {E : V → V → Prop} {h : V} {C D : Component (deleteVertex E h)} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E)
    (everywhere : ∀ root, T1T2Collapse E root) (edge : quotientRelation E (componentOf (deleteVertex E h)) C D) : ∃ a b, componentOf (deleteVertex E h) a = C ∧ componentOf
    (deleteVertex E h) b = D ∧ E a b ∧ ∀ c d, componentOf (deleteVertex E h) c = C → componentOf (deleteVertex E h) d = D → E c d → c = a ∧ d = b := by sorry
theorem peel_reducible_iff {E : V → V → Prop} {S : V → Prop} {b x : {q // S q}} {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (entry : ∀ a d, ¬ S a → S d → E a d → d =
    b.val) (strong : Strong E) (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d) (outsideRoot : ¬ S h) (escape : ∀ u v, S u → ¬ S v → E u v → ∀ xs, Path E v xs b.val → h ∈
    xs ++ [b.val]) : T1T2Collapse E x.val ↔ T1T2Collapse (blockRelation E S) none ∧ T1T2Collapse (returnRelation E S b) (some x) := by sorry
theorem top_block_peel {E : V → V → Prop} {h t : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (original : T1T2Collapse E h) (different : t ≠ h) : ∃ b :
    {q // DeletedSCC E h t q}, (∀ u v, ¬ DeletedSCC E h t u → DeletedSCC E h t v → E u v → v = b.val) ∧ ∀ x : {q // DeletedSCC E h t q}, T1T2Collapse E x.val ↔ T1T2Collapse
    (blockRelation E (DeletedSCC E h t)) none ∧ T1T2Collapse (returnRelation E (DeletedSCC E h t) b) (some x) := by sorry
theorem publication_return_internal (E : V → V → Prop) (S : V → Prop) (b a d : {w // S w}) : returnRelation E S b (some a) (some d) ↔ E a.val d.val := by sorry
theorem publication_return_exit (E : V → V → Prop) (S : V → Prop) (b a : {w // S w}) : returnRelation E S b (some a) none ↔ ∃ w, ¬ S w ∧ E a.val w := by sorry
theorem publication_return_entry (E : V → V → Prop) (S : V → Prop) (b d : {w // S w}) : returnRelation E S b none (some d) ↔ d = b := by sorry
theorem publication_return_none (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) : ¬ returnRelation E S b none none := by sorry
theorem block_vertex_none {S : V → Prop} {a : V} : blockVertex S a = none ↔ S a := by sorry
theorem block_vertex_some (S : V → Prop) (a : {w // ¬ S w}) : blockVertex S a.val = some a := by sorry
theorem publication_source_some (E : V → V → Prop) (C : SourceComponent E) : SourceElectionModeValid .some E C ↔ ∃ h : {v : V // componentOf E v = C.val}, T1T2Collapse
    (componentRelation E C.val) h := by sorry
theorem publication_source_every (E : V → V → Prop) (C : SourceComponent E) : SourceElectionModeValid .every E C ↔ ∀ h : {v : V // componentOf E v = C.val}, T1T2Collapse
    (componentRelation E C.val) h := by sorry
/-! Common-entry detours, strong-fibre contraction and flat/return consequences. -/
def StrongFibers {Q : Type v} (E : V → V → Prop) (f : V → Q) : Prop := ∀ a b, f a = f b → Reach (inside E (fun w => f w = f a)) a b
variable {Q : Type v}
def DominatorCone (E : V → V → Prop) (h x v : V) : Prop := Dominates E h x v
def UniqueConeEscapeTargets (E : V → V → Prop) (h : V) : Prop := ∀ x, x ≠ h → ∀ a d p q, DominatorCone E h x a → ¬ DominatorCone E h x d → DominatorCone E h x p → ¬ DominatorCone E
    h x q → E a d → E p q → d = q
theorem exit_return_segment {E : V → V → Prop} {S : V → Prop} {b v : V} (entry : ∀ a d, ¬ S a → S d → E a d → d = b) (outside : ¬ S v) (reachable : Reach E v b) : ∃ xs, Path E v xs
    b ∧ (∀ w, w ∈ xs → ¬ S w) := by sorry
theorem exit_detour_path {E : V → V → Prop} {S : V → Prop} {b u v : V} (entry : ∀ a d, ¬ S a → S d → E a d → d = b) (member : S u) (outside : ¬ S v) (edge : E u v) (reachable :
    Reach E v b) (different : u ≠ b) : ∃ xs, Path E u (u :: xs) b ∧ (∀ w, w ∈ xs → ¬ S w) := by sorry
theorem exit_detour_cycle {E : V → V → Prop} {S : V → Prop} {b v : V} (entry : ∀ a d, ¬ S a → S d → E a d → d = b) (headerIn : S b) (outside : ¬ S v) (edge : E b v) (reachable :
    Reach E v b) : ∃ xs, SimpleCycle E b (b :: xs) ∧ (∀ w, w ∈ xs → ¬ S w) := by sorry
theorem quotient_reducible {E : V → V → Prop} {f : V → Q} {root : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (onto : ∀ q, ∃ v, f v = q) (fibers : StrongFibers E f) (flow
    : Flow E root) (reducible : T1T2Collapse E root) : T1T2Collapse (quotientRelation E f) (f root) := by sorry
theorem strong_block_quotient_reducible {E : V → V → Prop} {S : V → Prop} {root : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (nonempty : ∃ v, S v) (strong : ∀ a b, S a →
    S b → Reach (inside E S) a b) (flow : Flow E root) (reducible : T1T2Collapse E root) : T1T2Collapse (blockRelation E S) (blockVertex S root) := by sorry
theorem common_entry_unquotient_reducible {E : V → V → Prop} {S : V → Prop} {root b : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (entry : ∀ a d, ¬ S a → S d → E a d → d
    = b) (outsideRoot : ¬ S root) (flow : Flow E root) (inner : HUreducible (inside E S) b) (outer : T1T2Collapse (blockRelation E S) (blockVertex S root)) : T1T2Collapse E root :=
    by sorry
theorem hierarchy_block_quotient_iff {E : V → V → Prop} {S : V → Prop} {h b root : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (original :
    T1T2Collapse E h) (descent : HierarchyDescent E (fun _ => True) h S b) (outsideRoot : ¬ S root) : T1T2Collapse E root ↔ T1T2Collapse (blockRelation E S) (blockVertex S root) :=
    by sorry
theorem flat_sem_iff {E : V → V → Prop} {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (flat : Acyclic (deleteVertex E h)) : (∀ root, T1T2Collapse E
    root) ↔ UniqueConeEscapeTargets E h := by sorry
theorem flat_cone_escape_target {E : V → V → Prop} {h x : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (everywhere
    : ∀ root, T1T2Collapse E root) (different : x ≠ h) : ∃ e, DeletedSCC E x h e ∧ (∃ a, DominatorCone E h x a ∧ E a e) ∧ ∀ a d, DominatorCone E h x a → ¬ DominatorCone E h x d → E
    a d → d = e := by sorry
theorem unique_return_irreducible {E : V → V → Prop} {x u v : V} (vertices : List V) (complete : ∀ w, w ∈ vertices) (strong : Strong E) (deletedStrong : ∀ a b, a ≠ x → b ≠ x →
    Reach (inside E (fun w => w ≠ x)) a b) (ux : u ≠ x) (vx : v ≠ x) (different : u ≠ v) (first : E u x) (second : E v x) : ¬ T1T2Collapse E u ∨ ¬ T1T2Collapse E v := by sorry
theorem sink_deletion_reducible {E : V → V → Prop} {sink : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (_sink : ∀ v, ¬ E sink v) (root : {v // v ≠ sink}) (flow : Flow
    (inducedRelation E (fun v => v ≠ sink)) root) (valid : T1T2Collapse E root.val) : T1T2Collapse (inducedRelation E (fun v => v ≠ sink)) root := by sorry
theorem return_deletion_everywhere {E : V → V → Prop} {r : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (everywhere : ∀ root, T1T2Collapse E root) (survivingStrong :
    Strong (inducedRelation E (fun v => v ≠ r))) : ∀ root, T1T2Collapse (inducedRelation E (fun v => v ≠ r)) root := by sorry
/-! Full hierarchy, detour-trace and election-boundary payloads. -/
def FlowOn (E : V → V → Prop) (S : V → Prop) (root : V) : Prop := ∀ v, S v → Reach (inside E S) root v
noncomputable def blockTrace (S : V → Prop) (xs : List V) : List V := by
  classical
  exact xs.filter (fun a => decide (S a))
def returnTrace {S : V → Prop} (xs : List (Option {w // S w})) : List V := xs.filterMap (fun q => q.map Subtype.val)
def electionBoundaryGraph (a b : Fin 3) : Prop := (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2)) ∨ (a = 2 ∧ b = 1)
theorem descent_header_in {E : V → V → Prop} {S T : V → Prop} {root e : V} (initial : EntryHierarchy E S root) (descent : HierarchyDescent E S root T e) : T e := by sorry
theorem descendant_header_dominates {E : V → V → Prop} {S T : V → Prop} {root e : V} (initial : EntryHierarchy E S root) (descent : HierarchyDescent E S root T e) : ∀ v, T v →
    Dominates E root e v := by sorry
theorem descendant_standalone {E : V → V → Prop} {S T : V → Prop} {root e : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (initial : EntryHierarchy E S root) (flow : FlowOn
    E S root) (descent : HierarchyDescent E S root T e) : T1T2Collapse (inducedRelation E T) ⟨e, descent_header_in initial descent⟩ := by sorry
theorem descendant_dominates_iff {E : V → V → Prop} {T : V → Prop} {root e : V} (initial : EntryHierarchy E (fun _ => True) root) (flow : Flow E root) (descent : HierarchyDescent E
    (fun _ => True) root T e) (u v : {w : V // T w}) : Dominates E root u.val v.val ↔ Dominates (inducedRelation E T) ⟨e, descent_header_in initial descent⟩ u v := by sorry
theorem child_region_global_scc {E : V → V → Prop} {S : V → Prop} {root t : V} (entry : ∀ u v, ¬ S u → S v → E u v → v = root) (ht : S t) : ChildRegion E S root t = DeletedSCC E
    root t := by sorry
theorem hierarchy_least_cycle_block {E : V → V → Prop} {S : V → Prop} {root : V} (hierarchy : EntryHierarchy E S root) (flow : FlowOn E S root) (a : V) (xs : List V) (cycle :
    SimpleCycle (inside E S) a xs) : ∃ T e, HierarchyDescent E S root T e ∧ (∀ v, v ∈ xs → T v) ∧ e ∈ xs ∧ (∀ U f, HierarchyDescent E S root U f → (∀ v, v ∈ xs → U v) → ∀ v, T v →
    U v) := by sorry
theorem return_path_compression {E : V → V → Prop} {S : V → Prop} {b a w : {q // S q}} (entry : ∀ u v, ¬ S u → S v → E u v → v = b.val) {xs : List V} (path : Path E a.val xs w.val)
    : ∃ ys, Path (returnRelation E S b) (some a) ys (some w) ∧ returnTrace (ys ++ [some w]) = blockTrace S (xs ++ [w.val]) := by sorry
theorem return_path_expansion {E : V → V → Prop} {S : V → Prop} {b a w : {q // S q}} (entry : ∀ u v, ¬ S u → S v → E u v → v = b.val) (strong : Strong E) {xs : List (Option {q // S
    q})} (path : Path (returnRelation E S b) (some a) xs (some w)) : ∃ zs, Path E a.val zs w.val ∧ blockTrace S (zs ++ [w.val]) = returnTrace (xs ++ [some w]) := by sorry
theorem return_path_contains_iff {E : V → V → Prop} {S : V → Prop} {b : {w // S w}} (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val) (strong : Strong E) (x d w : {q // S q}) : (∀
    xs, Path E x.val xs w.val → d.val ∈ xs ++ [w.val]) ↔ (∀ xs, Path (returnRelation E S b) (some x) xs (some w) → some d ∈ xs ++ [some w]) := by sorry
theorem cone_common_entry {E : V → V → Prop} {h x : V} : ∀ a d, ¬ DominatorCone E h x a → DominatorCone E h x d → E a d → d = x := by sorry
theorem acyclic_every_election (vertices : FiniteListing V) (E : V → V → Prop) (acyclic : Acyclic E) : EveryElectionReducible E := by sorry
theorem acyclic_some_every_election_iff (vertices : FiniteListing V) (E : V → V → Prop) (acyclic : Acyclic E) : SomeElectionReducible E ↔ EveryElectionReducible E := by sorry
theorem election_boundary_loopless : ∀ v, ¬ electionBoundaryGraph v v := by sorry
theorem election_first_difference_at_three : SomeElectionReducible electionBoundaryGraph ∧ ¬ EveryElectionReducible electionBoundaryGraph := by sorry
theorem election_no_difference_below_three (n : Nat) (small : n < 3) (E : Fin n → Fin n → Prop) : SomeElectionReducible E ↔ EveryElectionReducible E := by sorry
/-! Finite population enumerators: exhaustive and duplicate-free; order is irrelevant.
These are not production algorithms. Their types fix the entire populations;
the selected permutation theorem fixes all sum/product/cardinality observations. -/
theorem publication_subtypes_finite {A : Type u} (listing : FiniteListing A) (P : A → Prop) : Nonempty (FiniteListing {a // P a}) := by sorry
noncomputable def subtypeListing {A : Type u} (listing : FiniteListing A) (P : A → Prop) : FiniteListing {a // P a} := Classical.choice (publication_subtypes_finite listing P)
theorem publication_quotients_finite {A : Type u} (listing : FiniteListing A) (setoid : Setoid A) : Nonempty (FiniteListing (Quotient setoid)) := by sorry
noncomputable def quotientListing {A : Type u} (listing : FiniteListing A) (setoid : Setoid A) : FiniteListing (Quotient setoid) := Classical.choice (publication_quotients_finite
    listing setoid)
theorem publication_predicates_finite {A : Type u} (vertices : List A) (complete : ∀ a, a ∈ vertices) : Nonempty (FiniteListing (A → Prop)) := by sorry
noncomputable def predicateListing {A : Type u} (vertices : List A) (complete : ∀ a, a ∈ vertices) : FiniteListing (A → Prop) := Classical.choice (publication_predicates_finite
    vertices complete)
theorem publication_partitions_finite (vertices : FiniteListing V) : Nonempty (FiniteListing (Setoid V)) := by sorry
noncomputable def unrootedPartitionListing (vertices : FiniteListing V) : FiniteListing (Setoid V) := Classical.choice (publication_partitions_finite vertices)
abbrev PartitionBlock (partition : Setoid V) (block : Quotient partition) := {v : V // Quotient.mk partition v = block}
noncomputable def partitionBlockListing (vertices : FiniteListing V) (partition : Setoid V) (block : Quotient partition) : FiniteListing (PartitionBlock partition block) :=
    subtypeListing vertices _
abbrev PartitionMassVector (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) := ∀ block : Quotient partition, Fin (((partitionBlockListing vertices partition
    block).elements.map (fun v => mass v.val)).sum + 1)
theorem publication_mass_vectors_finite (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) : Nonempty (FiniteListing (PartitionMassVector vertices partition
    mass)) := by sorry
noncomputable def partitionMassVectorListing (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) : FiniteListing (PartitionMassVector vertices partition mass) :=
    Classical.choice (publication_mass_vectors_finite vertices partition mass)
theorem publication_somewhere_finite (vertices : FiniteListing V) : Nonempty (FiniteListing (SomewhereStrongGraph V)) := by sorry
noncomputable def somewhereStrongGraphListing (listing : FiniteListing V) : FiniteListing (SomewhereStrongGraph V) := Classical.choice (publication_somewhere_finite listing)
theorem publication_edges_finite (vertices : FiniteListing V) (E : V → V → Prop) : Nonempty (FiniteListing (DirectedEdge E)) := by sorry
noncomputable def edgeListing (vertices : FiniteListing V) (E : V → V → Prop) : FiniteListing (DirectedEdge E) := Classical.choice (publication_edges_finite vertices E)
theorem publication_listing_permutation {A : Type u} (first second : FiniteListing A) : first.elements.Perm second.elements := by sorry
theorem publication_listing_observations {A : Type u} (first second : FiniteListing A) : (∀ w : A → Nat, (first.elements.map w).sum = (second.elements.map w).sum ∧
    (first.elements.map w).prod = (second.elements.map w).prod) ∧ (∀ w : A → Int, (first.elements.map w).sum = (second.elements.map w).sum) ∧ first.elements.length =
    second.elements.length := by sorry
/-! The weighted graph population and explicit inverse-contraction coefficients. -/
noncomputable def graphOutDegree (vertices : FiniteListing V) (E : V → V → Prop) (v : V) : Nat := by
  classical
  exact ((edgeListing vertices E).elements.filter (fun edge => decide (edge.val.1 = v))).length
noncomputable def graphMassWeight (vertices : FiniteListing V) (capacity : V → Nat) (E : V → V → Prop) : Nat := (vertices.elements.map (fun v => capacity v ^ graphOutDegree
    vertices E v)).prod
noncomputable def unpointedHeaderMass (vertices : FiniteListing V) (capacity : V → Nat) : Nat := ((somewhereStrongGraphListing vertices).elements.map (fun graph => graphMassWeight
    vertices capacity graph.val.val)).sum
noncomputable def retainedBlockTotalMass (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) : Nat := ((subtypeListing vertices allowed).elements.map (fun v => mass
    v.val)).sum
noncomputable def blockUnsignedMassFactor (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) : Nat := if vertices.elements.length = 1 then selectionSize
    vertices.elements allowed else (((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum ^ (vertices.elements.length - 2)) * (((subtypeListing
    vertices allowed).elements.map (fun r => (2 ^ mass r.val - 1) * 2 ^ (retainedBlockTotalMass vertices mass allowed - mass r.val))).sum)
noncomputable def blockSignedMassFactor (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) : Int := AlternatingSign (vertices.elements.length - selectionSize
    vertices.elements allowed) * (blockUnsignedMassFactor vertices mass allowed : Int)
noncomputable def blockMassKernel (vertices : FiniteListing V) (mass : V → Nat) (t : Nat) : Int := ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed
    => if retainedBlockTotalMass vertices mass allowed = t then blockSignedMassFactor vertices mass allowed else 0)).sum
noncomputable def partitionSieveSign (vertices : FiniteListing V) (partition : Setoid V) : Int := if (quotientListing vertices partition).elements.length = vertices.elements.length
    then 0 else AlternatingSign (vertices.elements.length - (quotientListing vertices partition).elements.length + 1)
noncomputable def partitionVectorHeaderMass (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) (vector : PartitionMassVector vertices partition mass) : Nat :=
    unpointedHeaderMass (quotientListing vertices partition) (fun block => 2 ^ (vector block).val - 1)
theorem canonical_inverse_mass_recurrence (vertices : FiniteListing V) (base : V) (mass : V → Nat) (size : 2 ≤ vertices.elements.length) : (unpointedHeaderMass vertices (fun v => 2
    ^ mass v - 1) : Int) = AlternatingSign (vertices.elements.length + 1) * ((Factorial (vertices.elements.length - 1) * (vertices.elements.map (fun v => 2 ^ mass v - 1)).prod :
    Nat) : Int) + ((unrootedPartitionListing vertices).elements.map (fun partition => partitionSieveSign vertices partition * ((partitionMassVectorListing vertices partition
    mass).elements.map (fun vector => ((quotientListing vertices partition).elements.map (fun block => blockMassKernel (partitionBlockListing vertices partition block) (fun v =>
    mass v.val) (vector block).val)).prod * (partitionVectorHeaderMass vertices partition mass vector : Int))).sum)).sum := by sorry
theorem block_mass_kernel_zero (vertices : FiniteListing V) (mass : V → Nat) (positive : ∀ v, 0 < mass v) : blockMassKernel vertices mass 0 = 0 := by sorry
theorem block_mass_kernel_above_total (vertices : FiniteListing V) (mass : V → Nat) (t : Nat) (above : (vertices.elements.map mass).sum < t) : blockMassKernel vertices mass t = 0
    := by sorry
theorem singleton_header_mass (vertices : FiniteListing V) (size : vertices.elements.length = 1) (capacity : V → Nat) : unpointedHeaderMass vertices capacity = 1 := by sorry
theorem unit_input_existential_count (n : Nat) : unpointedHeaderMass (finListing n) (fun _ => 2 ^ (1 : Nat) - 1) = SomewhereStrongNumber n := by sorry
theorem partition_block_count_bound (vertices : FiniteListing V) (partition : Setoid V) : (quotientListing vertices partition).elements.length ≤ vertices.elements.length := by
    sorry
theorem publication_mass_decreases (vertices : FiniteListing V) (partition : Setoid V) (nonzero : partitionSieveSign vertices partition ≠ 0) : (quotientListing vertices
    partition).elements.length < vertices.elements.length := by sorry
/- Every selected enumerator is specified as a complete mathematical population.
The order is deliberately unspecified, not a claimed algorithmic optimization. -/
theorem publication_subtype_enumerator {A : Type u} (listing : FiniteListing A) (P : A → Prop) : (subtypeListing listing P).elements.Nodup ∧ ∀ a, a ∈ (subtypeListing listing
    P).elements := by sorry
theorem publication_quotient_enumerator {A : Type u} (listing : FiniteListing A) (setoid : Setoid A) : (quotientListing listing setoid).elements.Nodup ∧ ∀ q, q ∈ (quotientListing
    listing setoid).elements := by sorry
theorem publication_predicate_enumerator {A : Type u} (vertices : List A) (complete : ∀ a, a ∈ vertices) : (predicateListing vertices complete).elements.Nodup ∧ ∀ P, P ∈
    (predicateListing vertices complete).elements := by sorry
theorem publication_partition_enumerator (vertices : FiniteListing V) : (unrootedPartitionListing vertices).elements.Nodup ∧ ∀ P, P ∈ (unrootedPartitionListing vertices).elements
    := by sorry
theorem publication_vector_enumerator (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) : (partitionMassVectorListing vertices partition mass).elements.Nodup ∧ ∀
    vector, vector ∈ (partitionMassVectorListing vertices partition mass).elements := by sorry
theorem publication_somewhere_enumerator (vertices : FiniteListing V) : (somewhereStrongGraphListing vertices).elements.Nodup ∧ ∀ graph, graph ∈ (somewhereStrongGraphListing
    vertices).elements := by sorry
theorem publication_edge_enumerator (vertices : FiniteListing V) (E : V → V → Prop) : (edgeListing vertices E).elements.Nodup ∧ ∀ edge, edge ∈ (edgeListing vertices E).elements :=
    by sorry
/- Complete arithmetic equations also fix implementation metadata-neutral values. -/
theorem publication_partition_block_listing (vertices : FiniteListing V) (partition : Setoid V) (block : Quotient partition) : partitionBlockListing vertices partition block =
    subtypeListing vertices (fun v => Quotient.mk partition v = block) := by sorry
theorem publication_outdegree_equation (vertices : FiniteListing V) (E : V → V → Prop) (v : V) : graphOutDegree vertices E v = ((edgeListing vertices E).elements.filter (fun edge
    => @decide (edge.val.1 = v) (Classical.propDecidable _))).length := by sorry
theorem publication_graph_mass_equation (vertices : FiniteListing V) (capacity : V → Nat) (E : V → V → Prop) : graphMassWeight vertices capacity E = (vertices.elements.map (fun v
    => capacity v ^ graphOutDegree vertices E v)).prod := by sorry
theorem publication_header_mass_equation (vertices : FiniteListing V) (capacity : V → Nat) : unpointedHeaderMass vertices capacity = ((somewhereStrongGraphListing
    vertices).elements.map (fun graph => graphMassWeight vertices capacity graph.val.val)).sum := by sorry
theorem publication_retained_mass_equation (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) : retainedBlockTotalMass vertices mass allowed = ((subtypeListing
    vertices allowed).elements.map (fun v => mass v.val)).sum := by sorry
theorem publication_unsigned_factor_equation (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) : blockUnsignedMassFactor vertices mass allowed = if
    vertices.elements.length = 1 then selectionSize vertices.elements allowed else (((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum ^
    (vertices.elements.length - 2)) * (((subtypeListing vertices allowed).elements.map (fun r => (2 ^ mass r.val - 1) * 2 ^ (retainedBlockTotalMass vertices mass allowed - mass
    r.val))).sum) := by sorry
theorem publication_vector_header_mass_equation (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) (vector : PartitionMassVector vertices partition mass) :
    partitionVectorHeaderMass vertices partition mass vector = unpointedHeaderMass (quotientListing vertices partition) (fun block => 2 ^ (vector block).val - 1) := by sorry
/-! Unpointed T2 acts on actual partitions of the original labels. -/
def PartitionCross (E : V → V → Prop) (R : Setoid V) (a b : V) : Prop := ¬ R.r a b ∧ ∃ x y, R.r x a ∧ R.r y b ∧ E x y
def PartitionEligible (E : V → V → Prop) (R : Setoid V) (p v : V) : Prop := PartitionCross E R p v ∧ ∀ x, PartitionCross E R x v → R.r x p
def MergeGroup (R : Setoid V) (p v x : V) : Prop := R.r x p ∨ R.r x v
def MergeRelation (R : Setoid V) (p v x y : V) : Prop := R.r x y ∨ (MergeGroup R p v x ∧ MergeGroup R p v y)
def mergePartition (R : Setoid V) (p v : V) : Setoid V where
  r := MergeRelation R p v
  iseqv := by sorry
def PartitionStep (E : V → V → Prop) (R S : Setoid V) : Prop := ∃ p v, PartitionEligible E R p v ∧ S = mergePartition R p v
def PartitionNormal (E : V → V → Prop) (R : Setoid V) : Prop := ∀ p v, ¬ PartitionEligible E R p v
def discretePartition (V : Type u) : Setoid V where
  r := Eq
  iseqv := by sorry
def PartitionOneCell (R : Setoid V) : Prop := ∃ a, ∀ b, R.r b a
def HasUnpointedHeader (E : V → V → Prop) : Prop := ∃ root, T1T2Collapse E root
theorem unpointed_contraction_theorem (vertices : FiniteListing V) (E : V → V → Prop) (loopless : Loopless E) (strong : Strong E) : ∃ N, Reach (PartitionStep E) (discretePartition
    V) N ∧ PartitionNormal E N ∧ (∀ T, Reach (PartitionStep E) (discretePartition V) T → PartitionNormal E T → T = N) ∧ (PartitionOneCell N ↔ HasUnpointedHeader E) := by sorry
theorem publication_merge_relation (R : Setoid V) (p v x y : V) : (mergePartition R p v).r x y ↔ MergeRelation R p v x y := by sorry
theorem publication_discrete_relation (x y : V) : (discretePartition V).r x y ↔ x = y := by sorry
/-! Label invariance and total-mass support of the preceding recurrence. -/
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
variable {W : Type w}
theorem integer_mass_state_relabel (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W) (first : V → Nat) (second : W → Nat) (masses : ∀ v, first v = second
    (iso.forward v)) : unpointedHeaderMass source (fun v => 2 ^ first v - 1) = unpointedHeaderMass target (fun v => 2 ^ second v - 1) := by sorry
theorem publication_mass_total_bound (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) (vector : PartitionMassVector vertices partition mass) : ((quotientListing
    vertices partition).elements.map (fun block => (vector block).val)).sum ≤ (vertices.elements.map mass).sum := by sorry
/-! Bipartite coverage: every row used, mandatory columns hit, free columns optional. -/
def PublicationCoveragePopulation (t a b : Nat) :=
  {E : Fin t → Sum (Fin a) (Fin b) → Prop // (∀ r, ∃ c, E r c) ∧ ∀ m, ∃ r, E r (.inr m)}
theorem publication_coverage_finite (t a b : Nat) : Nonempty (FiniteListing (PublicationCoveragePopulation t a b)) := by sorry
noncomputable def publicationCoverageNumber (t a b : Nat) : Nat := finiteCardinality (publication_coverage_finite t a b)
theorem publication_coverage_source_sieve (t a b : Nat) : (publicationCoverageNumber t a b : Int) = IntPrefixSum (t+1) (fun z => AlternatingSign (t-z) * (Binomial t z : Int) *
    (2^(z*a) : Nat) * ((2^z-1)^b : Nat)) := by sorry
theorem publication_coverage_target_sieve (p m r : Nat) : (publicationCoverageNumber p r m : Int) = IntPrefixSum (m+1) (fun z => AlternatingSign (m-z) * (Binomial m z : Int) *
    ((2^(z+r)-1)^p : Nat)) := by sorry

/-! Flat strong graphs: actual DAG source/sink populations, not free table values. -/
def PublicationDAGSourceSinkPopulation (n k l : Nat) := {dag : {E : Fin n → Fin n → Prop // Acyclic E} //
  selectionSize (finListing n).elements (Source dag.val) = k ∧ selectionSize (finListing n).elements (Sink dag.val) = l}
theorem publication_dag_source_sink_finite (n k l : Nat) : Nonempty (FiniteListing (PublicationDAGSourceSinkPopulation n k l)) := by sorry
noncomputable def publicationDAGSourceSinkNumber (n k l : Nat) : Nat := finiteCardinality (publication_dag_source_sink_finite n k l)
theorem publication_flat_strong_finite (n : Nat) : Nonempty (FiniteListing {E : Option (Fin n) → Option (Fin n) → Prop // Strong E ∧ Acyclic (deleteVertex E none) ∧ Loopless E}) :=
    by sorry
noncomputable def publicationFlatStrongNumber (n : Nat) : Nat := finiteCardinality (publication_flat_strong_finite n)
theorem publication_flat_strong_count (n : Nat) : publicationFlatStrongNumber n = NatPrefixSum (n+1) (fun k => NatPrefixSum (n+1) (fun l => publicationDAGSourceSinkNumber n k l *
    2^(n-k) * 2^(n-l))) := by sorry

/-! Region counting and return attachment use the original graph populations. -/
def RootSourceCore (V : Type u) (h : V) := {E : V → V → Prop // Flow E h ∧ Loopless E ∧ Source E h ∧ T1T2Collapse E h}
def SinkComponent (E : V → V → Prop) (c : Component E) : Prop := ∀ a b, componentOf E a = c → componentOf E b ≠ c → ¬ E a b
theorem publication_root_source_core_finite (vertices : FiniteListing V) (h : V) : Nonempty (FiniteListing (RootSourceCore V h)) := by sorry
noncomputable def publicationRootSourceCoreListing (vertices : FiniteListing V) (h : V) : FiniteListing (RootSourceCore V h) := Classical.choice (publication_root_source_core_finite vertices h)
noncomputable def publicationSinkListing (vertices : FiniteListing V) (E : V → V → Prop) : FiniteListing {c : Component E // SinkComponent E c} := subtypeListing (quotientListing vertices (sccSetoid E)) _
noncomputable def publicationComponentSize (vertices : FiniteListing V) {E : V → V → Prop} (c : Component E) : Nat := (subtypeListing vertices (fun v => componentOf E v = c)).elements.length
noncomputable def publicationCoreReturnWeight (vertices : FiniteListing V) {h : V} (core : RootSourceCore V h) : Nat :=
  ((publicationSinkListing vertices core.val).elements.map (fun c => 2 ^ publicationComponentSize vertices c.val - 1)).prod *
    2 ^ (vertices.elements.length - 1 - ((publicationSinkListing vertices core.val).elements.map (fun c => publicationComponentSize vertices c.val)).sum)
theorem publication_region_count (vertices : FiniteListing V) (h : V) (nontrivial : ∃ v, v ≠ h) : StrongRootNumber vertices.elements.length = ((publicationRootSourceCoreListing
    vertices h).elements.map (publicationCoreReturnWeight vertices)).sum := by sorry
/-- The resolved-target form of the all-UP criterion: every escape from an old
cone containing the attachment point must return to the old root. -/
theorem publication_return_attachment {E : V → V → Prop} {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (loopless : Loopless E) (everywhere : ∀ root, T1T2Collapse E root) : (∀ root, T1T2Collapse (attachReturn E h h) root) ∧ ∀ u, (∀ root, T1T2Collapse (attachReturn E u h) root) ↔
    ∀ x, x ≠ h → Dominates E h x u → ∀ p q, DominatorCone E h x p → ¬ DominatorCone E h x q → E p q → q = h := by sorry

theorem publication_sink_listing_spec (vertices : FiniteListing V) (E : V → V → Prop) : publicationSinkListing vertices E = subtypeListing (quotientListing vertices (sccSetoid E))
    (SinkComponent E) := by sorry
theorem publication_component_size_spec (vertices : FiniteListing V) {E : V → V → Prop} (c : Component E) : publicationComponentSize vertices c = (subtypeListing vertices (fun v =>
    componentOf E v = c)).elements.length := by sorry
theorem publication_core_return_weight_spec (vertices : FiniteListing V) {h : V} (core : RootSourceCore V h) : publicationCoreReturnWeight vertices core = ((publicationSinkListing
    vertices core.val).elements.map (fun c => 2 ^ publicationComponentSize vertices c.val - 1)).prod * 2 ^ (vertices.elements.length - 1 - ((publicationSinkListing vertices
    core.val).elements.map (fun c => publicationComponentSize vertices c.val)).sum) := by sorry

/-! Cone-focus grammar: independent combinatorial data and its explicit edge rule. -/
def TreeChild {h : V} (tree : RootedParentTree V h) (p c : V) : Prop := c ≠ h ∧ tree.parent c = p
def TreeCone {h : V} (tree : RootedParentTree V h) (x v : V) : Prop := Reach (TreeArc tree) x v
structure ResolvedTreeFocus {h : V} (tree : RootedParentTree V h) (focus : V → Option V) where
  target : V → V
  root : target h = h
  some : ∀ x y, x ≠ h → focus x = some y → target x = y
  up : ∀ x, x ≠ h → focus x = none → target x = target (tree.parent x)
def SiblingFocus {h : V} (tree : RootedParentTree V h) (focus : V → Option V) : Prop :=
  ∀ x y, x ≠ h → focus x = some y → TreeChild tree (tree.parent x) y ∧ y ≠ x
def GrammarFocusArc {h : V} (focus : V → Option V) (a b : V) : Prop := a ≠ h ∧ focus a = some b
structure FlatGrammarData (V : Type u) (h : V) where
  tree : RootedParentTree V h
  focus : V → Option V
  rootFocus : focus h = none
  siblings : SiblingFocus tree focus
  acyclicFocus : Acyclic (GrammarFocusArc (h := h) focus)
  direct : V → Prop
  rootDirect : ¬ direct h
  directOrTwo : ∀ p c, TreeChild tree p c → direct c ∨ ∃ d e, TreeChild tree p d ∧ TreeChild tree p e ∧ d ≠ e ∧ focus d = some c ∧ focus e = some c
  directReach : ∀ p c, TreeChild tree p c → ∃ d, TreeChild tree p d ∧ direct d ∧ Reach (GrammarFocusArc (h := h) focus) d c
  escape : V → Prop
  rootEscape : ¬ escape h
  childlessEscape : ∀ x, x ≠ h → (∀ c, ¬ TreeChild tree x c) → escape x
def grammarRelation {h : V} (data : FlatGrammarData V h) (resolved : ResolvedTreeFocus data.tree data.focus) (a b : V) : Prop :=
  (TreeChild data.tree a b ∧ data.direct b) ∨ (a ≠ h ∧ data.escape a ∧ b = resolved.target a)
theorem resolved_tree_focus_unique {h : V} (tree : RootedParentTree V h) (vertices : List V) (complete : ∀ v, v ∈ vertices) (focus : V → Option V) (first second : ResolvedTreeFocus
    tree focus) : first.target = second.target := by sorry
theorem publication_grammar_bijection {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) : ∃ build : FlatGrammarData V h → ValidFlatGraph V h, (∀ data, ∃ resolved :
    ResolvedTreeFocus data.tree data.focus, (build data).val = grammarRelation data resolved) ∧ (∀ first second, build first = build second → first = second) ∧ ∀ graph, ∃ data,
    build data = graph := by sorry
/-! The unique longest-path layers need no arbitrary depth implementation. -/
theorem publication_longest_path_layers (vertices : FiniteListing V) {E : V → V → Prop} (acyclic : Acyclic E) {root : V} (flow : Flow E root) : ∃ rank : V → Nat, rank root = 0 ∧ (∀
    a b, E a b → rank a < rank b) ∧ (∀ v, v ≠ root → ∃ u, E u v ∧ rank v = rank u + 1) ∧ (∀ v, (∀ xs, Path E root xs v → xs.length ≤ rank v) ∧ ∃ xs, Path E root xs v ∧ xs.length =
    rank v) ∧ ∀ other : V → Nat, (∀ v xs, Path E root xs v → xs.length ≤ other v) → (∀ v, ∃ xs, Path E root xs v ∧ xs.length = other v) → other = rank := by sorry
def NoConeSingletonPredecessor (E : V → V → Prop) (cones : V → Prop) : Prop := ∀ i, cones i → ∀ v, ¬ (E i v ∧ ∀ u, E u v → u = i)
def ConeAvoidCoverage (E : V → V → Prop) (root : V) (cones : V → Prop) : Prop := Flow E root ∧ ∀ i, cones i → ∀ v, v ≠ i → Reach (deleteVertex E i) root v
theorem dag_cone_coverage_iff {E : V → V → Prop} {root : V} {cones : V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices) (acyclic : Acyclic E) : ConeAvoidCoverage E root
    cones ↔ Flow E root ∧ NoConeSingletonPredecessor E cones := by sorry
theorem top_block_return_base {E : V → V → Prop} {h t : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (original : T1T2Collapse E h) (different : t ≠ h)
    : ∃ b : {v // DeletedSCC E h t v}, (∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b.val) ∧ T1T2Collapse (returnRelation E (DeletedSCC E h t) b) (some b) ∧
    T1T2Collapse (returnRelation E (DeletedSCC E h t) b) none ∧ (∀ q, DeletedSCC (returnRelation E (DeletedSCC E h t) b) (some b) none q ↔ q = none) ∧ (∀ a q, DeletedSCC
    (returnRelation E (DeletedSCC E h t) b) (some b) (some a) q ↔ ∃ d, q = some d ∧ DeletedSCC (inducedRelation E (DeletedSCC E h t)) b a d) := by sorry

/-! Two protected marks: full fan structure, canonicality and exact count. -/
def AtLeastTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q
def ExactlyOnePredecessor (E : V → V → Prop) (v : V) : Prop :=
  ∃ p, E p v ∧ ∀ q, E q v → q = p
structure TwoRootTerminal (E : V → V → Prop) (a b : V) : Prop where
  distinct : a ≠ b
  loopless : Loopless E
  strong : Strong E
  atFirst : T1T2Collapse E a
  atSecond : T1T2Collapse E b
  ordinary : ∀ v, v ≠ a → v ≠ b → AtLeastTwoPredecessors E v
def ExactlyTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q ∧ ∀ r, E r v → r = p ∨ r = q
/-- Ordinary enumeration, with every label present exactly once. -/
noncomputable def optionVertexListing (vertices : FiniteListing V) : FiniteListing (Option V) :=
  ⟨none :: vertices.elements.map some, by sorry, by sorry⟩
theorem publication_option_listing_elements (vertices : FiniteListing V) : (optionVertexListing vertices).elements = none :: vertices.elements.map some := by sorry
abbrev RootComplement (a : V) := {v : V // v ≠ a}
noncomputable def splitRootForward (a v : V) : Option (RootComplement a) := by
  classical
  exact if different : v ≠ a then some ⟨v, different⟩ else none
def splitRootBackward (a : V) : Option (RootComplement a) → V | none => a | some v => v.val
noncomputable def splitRootLabels (a : V) : LabelIso V (Option (RootComplement a)) :=
  ⟨splitRootForward a, splitRootBackward a, by sorry, by sorry⟩
theorem publication_split_forward (a v : V) : (splitRootLabels a).forward v = splitRootForward a v := by sorry
theorem publication_split_backward (a : V) (v : Option (RootComplement a)) : (splitRootLabels a).backward v = splitRootBackward a v := by sorry
def rootComplementRelation (E : V → V → Prop) (a : V) (p q : RootComplement a) : Prop :=
  E p.val q.val
def wordRelation : List V → V → V → V → Prop
  | [], _, _, _ => False
  | a :: rest, target, u, v =>
    (u = a ∧ v = rest.headD target) ∨ wordRelation rest target u v
def hubRelation (E : V → V → Prop) (shoot drain : V → Prop) :
    Option V → Option V → Prop
  | none, none => False
  | none, some b => shoot b
  | some a, none => drain a
  | some a, some b => E a b
def fanRelation (xs : List V) (z : V) : Option V → Option V → Prop :=
  hubRelation (wordRelation xs z) (fun _ => True) (fun v => v = z)
def FlatTerminalFan (vertices : FiniteListing V) (E : V → V → Prop) (a b : V) : Prop :=
  ∃ (away : b ≠ a), ∃ z xs,
    Path (rootComplementRelation E a) ⟨b, away⟩ xs z ∧
    (xs ++ [z]).Perm (subtypeListing vertices (fun v => v ≠ a)).elements ∧
    ∀ p q, E p q ↔ fanRelation xs z ((splitRootLabels a).forward p) ((splitRootLabels a).forward q)
structure NestedTerminalFan (vertices : FiniteListing V) (E : V → V → Prop) (a b : V) where
  loopless : Loopless E
  anchor : V
  anchorAway : anchor ≠ a
  entry : {v // DeletedSCC E a anchor v}
  second : DeletedSCC E a anchor b
  entryDistinct : entry.val ≠ b
  commonEntry : ∀ p q, ¬ DeletedSCC E a anchor p → DeletedSCC E a anchor q → E p q → q = entry.val
  inner : TwoRootTerminal (inducedRelation E (DeletedSCC E a anchor)) entry ⟨b, second⟩
  onlyBlock : ∀ w, w ≠ a → (∃ v, DeletedSCC E a w v ∧ v ≠ w) →
    DeletedSCC E a w = DeletedSCC E a anchor
  exit : {v // DeletedSCC E a anchor v}
  hasExit : ∃ w, ¬ DeletedSCC E a anchor w ∧ E exit.val w
  onlyExit : ∀ v : {v // DeletedSCC E a anchor v},
    (∃ w, ¬ DeletedSCC E a anchor w ∧ E v.val w) → v = exit
  allowedExit : exit = entry ∨ inducedRelation E (DeletedSCC E a anchor) exit entry
  outer : FlatTerminalFan
    (optionVertexListing (subtypeListing vertices (fun v => ¬ DeletedSCC E a anchor v)))
    (blockRelation E (DeletedSCC E a anchor))
    (some ⟨a, fun inside => inside.1 rfl⟩) none
theorem two_root_terminal_structural_certificate (vertices : FiniteListing V) {E : V → V → Prop} {a b : V} (terminal : TwoRootTerminal E a b) : ExactlyOnePredecessor E a ∧
    ExactlyOnePredecessor E b ∧ (∀ v, v ≠ a → v ≠ b → ExactlyTwoPredecessors E v) ∧ (∀ root, T1T2Collapse E root) ∧ (FlatTerminalFan vertices E a b ∨ Nonempty (NestedTerminalFan
    vertices E a b)) := by sorry
theorem nested_terminal_block_canonical (vertices : FiniteListing V) {E : V → V → Prop} {a b : V} (first second : NestedTerminalFan vertices E a b) : DeletedSCC E a first.anchor =
    DeletedSCC E a second.anchor := by sorry
theorem nested_terminal_entry_canonical (vertices : FiniteListing V) {E : V → V → Prop} {a b : V} (strong : Strong E) (first second : NestedTerminalFan vertices E a b) :
    first.entry.val = second.entry.val := by sorry
theorem nested_terminal_exit_canonical (vertices : FiniteListing V) {E : V → V → Prop} {a b : V} (first second : NestedTerminalFan vertices E a b) : first.exit.val =
    second.exit.val := by sorry
theorem two_root_terminal_flat_order_canonical (vertices : FiniteListing V) {E : V → V → Prop} {a b : V} (terminal : TwoRootTerminal E a b) (flat : Acyclic (deleteVertex E a)) {z w
    : RootComplement a} {xs ys : List (RootComplement a)} (first : Path (rootComplementRelation E a) ⟨b, Ne.symm terminal.distinct⟩ xs z) (second : Path (rootComplementRelation E
    a) ⟨b, Ne.symm terminal.distinct⟩ ys w) (firstOrder : (xs ++ [z]).Perm (subtypeListing vertices (fun v => v ≠ a)).elements) (secondOrder : (ys ++ [w]).Perm (subtypeListing
    vertices (fun v => v ≠ a)).elements) : z = w ∧ xs = ys := by sorry
theorem publication_terminal_count (vertices : FiniteListing V) {a b : V} (different : b ≠ a) : finiteCardinality (graph_family_finite vertices (fun E => TwoRootTerminal E a b)) =
    Factorial (vertices.elements.length - 2) * 3 ^ (vertices.elements.length - 2) := by sorry
theorem publication_hub_none (E : V → V → Prop) (shoot drain : V → Prop) : ¬ hubRelation E shoot drain none none := by sorry
theorem publication_hub_shoot (E : V → V → Prop) (shoot drain : V → Prop) (v : V) : hubRelation E shoot drain none (some v) ↔ shoot v := by sorry
theorem publication_hub_drain (E : V → V → Prop) (shoot drain : V → Prop) (v : V) : hubRelation E shoot drain (some v) none ↔ drain v := by sorry
theorem publication_hub_old (E : V → V → Prop) (shoot drain : V → Prop) (a b : V) : hubRelation E shoot drain (some a) (some b) ↔ E a b := by sorry
theorem publication_flat_terminal_fan_spec (vertices : FiniteListing V) (E : V → V → Prop) (a b : V) : FlatTerminalFan vertices E a b ↔ ∃ (away : b ≠ a), ∃ z xs, Path
    (rootComplementRelation E a) ⟨b, away⟩ xs z ∧ (xs ++ [z]).Perm (subtypeListing vertices (fun v => v ≠ a)).elements ∧ ∀ p q, E p q ↔ fanRelation xs z ((splitRootLabels
    a).forward p) ((splitRootLabels a).forward q) := by sorry

/-! Focus determinism, complete cone structure, block locality and K4 minors. -/
def ConeFocus (E : V → V → Prop) (h x e : V) : Prop :=
  x ≠ h ∧ ¬ DominatorCone E h x e ∧
    (∃ a, DominatorCone E h x a ∧ E a e) ∧
      ∀ a d, DominatorCone E h x a → ¬ DominatorCone E h x d → E a d → d = e
def StrictDominates (E : V → V → Prop) (h a b : V) : Prop :=
  Dominates E h a b ∧ a ≠ b
structure DominatorParents (E : V → V → Prop) (h : V) where
  parent : V → V
  root : parent h = h
  strict : ∀ v, v ≠ h → StrictDominates E h (parent v) v
  nearest : ∀ v, v ≠ h → ∀ a, a ≠ v → Dominates E h a v → Dominates E h a (parent v)
def DominatorChild {E : V → V → Prop} {h : V} (parents : DominatorParents E h) (p c : V) : Prop :=
  c ≠ h ∧ parents.parent c = p
def UndirectedSupport (E : V → V → Prop) (a b : V) : Prop :=
  a ≠ b ∧ (E a b ∨ E b a)
def RobustSupport (E : V → V → Prop) (B : V → Prop) : Prop :=
  (∃ v, B v) ∧ Strong (inducedRelation (UndirectedSupport E) B) ∧
    ∀ x, B x → Strong (inducedRelation (UndirectedSupport E) (fun v => B v ∧ v ≠ x))
def MaximalBiconnectedBlock (E : V → V → Prop) (B : V → Prop) : Prop :=
  RobustSupport E B ∧ ∀ S, RobustSupport E S →
    (∀ v, B v → S v) → ∀ v, S v → B v
inductive K4Label where
  | zero | one | two | three
  deriving DecidableEq
structure K4MinorModel (H : V → V → Prop) where
  branch : K4Label → V → Prop
  nonempty : ∀ i, ∃ v, branch i v
  connected : ∀ i a b, branch i a → branch i b → Reach (inside H (branch i)) a b
  disjoint : ∀ i j, i ≠ j → ∀ v, branch i v → branch j v → False
  adjacent : ∀ i j, i ≠ j → ∃ a b, branch i a ∧ branch j b ∧ H a b
def NoK4Minor (H : V → V → Prop) : Prop := ¬ Nonempty (K4MinorModel H)
theorem cone_focus_unique {E : V → V → Prop} {h x e f : V} (first : ConeFocus E h x e) (second : ConeFocus E h x f) : e = f := by sorry
theorem flat_focus_header_iff {E : V → V → Prop} {h x : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x
    ≠ h) : T1T2Collapse E x ↔ ∃ e, ConeFocus E h x e ∧ (e = h ∨ T1T2Collapse E e) := by sorry
theorem flat_focus_orbit_iff {E : V → V → Prop} {h x : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (flat : Acyclic (deleteVertex E h)) : T1T2Collapse
    E x ↔ Reach (ConeFocus E h) x h := by sorry
theorem dominator_cones_laminar {E : V → V → Prop} {h x z v : V} (flow : Flow E h) (left : DominatorCone E h x v) (right : DominatorCone E h z v) : (∀ w, DominatorCone E h x w →
    DominatorCone E h z w) ∨ (∀ w, DominatorCone E h z w → DominatorCone E h x w) := by sorry
theorem flat_cone_no_shot_root {E : V → V → Prop} {h x a : V} (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h) (member : DominatorCone E h x a) : ¬ E a x
    := by sorry
theorem nested_cone_focus_target {E : V → V → Prop} {h x z a d e : V} (nested : ∀ w, DominatorCone E h x w → DominatorCone E h z w) (focus : ConeFocus E h z e) (source :
    DominatorCone E h x a) (outside : ¬ DominatorCone E h z d) (edge : E a d) : d = e := by sorry
theorem return_vertex_not_focus {E : V → V → Prop} {h r x : V} (rootSurvives : h ≠ r) (oldStrong : Strong (inducedRelation E (fun v => v ≠ r))) : ¬ ConeFocus E h x r := by sorry
theorem return_shot_in_valid_cone {E : V → V → Prop} {h r x a : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (rootSurvives : h ≠ r) (oldStrong : Strong (inducedRelation E (fun v => v ≠ r))) (different : x ≠ h) (valid : T1T2Collapse E x) (member : DominatorCone E h x a) (edge : E a r)
    : DominatorCone E h x r := by sorry
theorem return_shooting_child_unique {E : V → V → Prop} {h r p c d a b : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (flat : Acyclic (deleteVertex E
    h)) (rootSurvives : h ≠ r) (oldStrong : Strong (inducedRelation E (fun v => v ≠ r))) (parents : DominatorParents E h) (first : DominatorChild parents p c) (second :
    DominatorChild parents p d) (firstValid : T1T2Collapse E c) (secondValid : T1T2Collapse E d) (firstMember : DominatorCone E h c a) (secondMember : DominatorCone E h d b)
    (firstShot : E a r) (secondShot : E b r) : c = d := by sorry
theorem return_shooting_cones_comparable {E : V → V → Prop} {h r c d a b : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (flat : Acyclic (deleteVertex E
    h)) (rootSurvives : h ≠ r) (oldStrong : Strong (inducedRelation E (fun v => v ≠ r))) (firstNe : c ≠ h) (secondNe : d ≠ h) (firstValid : T1T2Collapse E c) (secondValid :
    T1T2Collapse E d) (firstMember : DominatorCone E h c a) (secondMember : DominatorCone E h d b) (firstShot : E a r) (secondShot : E b r) : Dominates E h c d ∨ Dominates E h d c
    := by sorry
theorem flat_escape_target_scc {E : V → V → Prop} {h x a d : V} (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h) (inside : DominatorCone E h x a)
    (outside : ¬ DominatorCone E h x d) (edge : E a d) : DeletedSCC E x h d := by sorry
theorem everywhere_biconnected_blocks_iff {E : V → V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) : (∀ r, T1T2Collapse E r) ↔ ∀ B,
    MaximalBiconnectedBlock E B → ∀ r, T1T2Collapse (inducedRelation E B) r := by sorry
theorem everywhere_strong_no_k4_minor {E : V → V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) :
    NoK4Minor (UndirectedSupport E) := by sorry
theorem everywhere_induced_support_no_k4_minor {E : V → V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root)
    (S : V → Prop) : NoK4Minor (UndirectedSupport (inducedRelation E S)) := by sorry
theorem publication_dominator_parents_exist {E : V → V → Prop} {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E h) : Nonempty (DominatorParents E h) := by
    sorry

/-! The two protected-root mass family and explicit fixed-root block kernels. -/
open Classical
variable {W : Type w}
def TwoHeaderStrongGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // Loopless E ∧ Strong E ∧ T1T2Collapse E a ∧ T1T2Collapse E b}
abbrev TwoRootTerminalGraph (V : Type u) (a b : V) := {E : V → V → Prop // TwoRootTerminal E a b}
theorem publication_two_header_population_finite (vertices : FiniteListing V) (a b : V) : Nonempty (FiniteListing (TwoHeaderStrongGraph V a b)) := by sorry
theorem publication_terminal_population_finite (vertices : FiniteListing V) (a b : V) : Nonempty (FiniteListing (TwoRootTerminalGraph V a b)) := by sorry
noncomputable def twoHeaderStrongGraphListing (vertices : FiniteListing V) (a b : V) : FiniteListing (TwoHeaderStrongGraph V a b) :=
  Classical.choice (publication_two_header_population_finite vertices a b)
noncomputable def twoRootTerminalGraphListing (vertices : FiniteListing V) (a b : V) : FiniteListing (TwoRootTerminalGraph V a b) :=
  Classical.choice (publication_terminal_population_finite vertices a b)
theorem publication_two_header_enumeration (vertices : FiniteListing V) (a b : V) : (twoHeaderStrongGraphListing vertices a b).elements.Nodup ∧ ∀ graph, graph ∈
    (twoHeaderStrongGraphListing vertices a b).elements := by sorry
theorem publication_terminal_enumeration (vertices : FiniteListing V) (a b : V) : (twoRootTerminalGraphListing vertices a b).elements.Nodup ∧ ∀ graph, graph ∈
    (twoRootTerminalGraphListing vertices a b).elements := by sorry
noncomputable def twoHeaderGraphMass (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) : Nat :=
  ((twoHeaderStrongGraphListing vertices a b).elements.map (fun graph => graphMassWeight vertices capacity graph.val)).sum
noncomputable def twoRootTerminalMass (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) : Nat :=
  ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph => graphMassWeight vertices capacity graph.val)).sum
noncomputable def fixedRootUnsignedMassFactor (vertices : FiniteListing V) (mass : V → Nat)
    (allowed : V → Prop) (root : V) : Nat :=
  if vertices.elements.length = 1 then 1 else
    (2 ^ mass root - 1) *
      (((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum ^
        (vertices.elements.length - 2)) *
      2 ^ (retainedBlockTotalMass vertices mass allowed - mass root)
noncomputable def fixedRootSignedMassFactor (vertices : FiniteListing V) (mass : V → Nat)
    (allowed : V → Prop) (root : V) : Int :=
  if allowed root then
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      (fixedRootUnsignedMassFactor vertices mass allowed root : Int) else 0
noncomputable def fixedRootMassKernel (vertices : FiniteListing V) (mass : V → Nat) (root : V) (t : Nat) : Int :=
  ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
    if retainedBlockTotalMass vertices mass allowed = t then
      fixedRootSignedMassFactor vertices mass allowed root else 0)).sum
noncomputable def publicationProtectedCoefficient (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) (a b : V) (assigned : Quotient partition → Nat) : Int :=
  ((quotientListing vertices partition).elements.map (fun block =>
    if block = Quotient.mk partition a then fixedRootMassKernel (partitionBlockListing vertices partition (Quotient.mk partition a)) (fun v => mass v.val) ⟨a, rfl⟩ (assigned block)
    else if block = Quotient.mk partition b then fixedRootMassKernel (partitionBlockListing vertices partition (Quotient.mk partition b)) (fun v => mass v.val) ⟨b, rfl⟩ (assigned block)
    else blockMassKernel (partitionBlockListing vertices partition block) (fun v => mass v.val) (assigned block))).prod
abbrev SeparatedUnrootedPartition (V : Type u) (a b : V) := {partition : Setoid V // Quotient.mk partition a ≠ Quotient.mk partition b}
noncomputable def separatedPartitionListing (vertices : FiniteListing V) (a b : V) : FiniteListing (SeparatedUnrootedPartition V a b) := subtypeListing (unrootedPartitionListing vertices) _
theorem publication_two_header_mass_recurrence (vertices : FiniteListing V) (mass : V → Nat) (a b : V) (different : a ≠ b) : (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1)
    a b : Int) = (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + ((separatedPartitionListing vertices a b).elements.map (fun partition => partitionSieveSign
    vertices partition.val * ((partitionMassVectorListing vertices partition.val mass).elements.map (fun vector => publicationProtectedCoefficient vertices partition.val mass a b
    (fun block => (vector block).val) * (twoHeaderGraphMass (quotientListing vertices partition.val) (fun block => 2 ^ (vector block).val - 1) (Quotient.mk partition.val a)
    (Quotient.mk partition.val b) : Int))).sum)).sum := by sorry
theorem two_header_unit_graph_count (vertices : FiniteListing V) (a b : V) : twoHeaderGraphMass vertices (fun _ => 2 ^ (1 : Nat) - 1) a b = RootSubsetNumber vertices (fun v => v =
    a ∨ v = b) := by sorry
theorem two_header_mass_relabel {a b : V} {c d : W} (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W) (first : labels.forward a = c) (second :
    labels.forward b = d) (leftWeight : V → Nat) (rightWeight : W → Nat) (weights : ∀ v, leftWeight v = rightWeight (labels.forward v)) : twoHeaderGraphMass source leftWeight a b =
    twoHeaderGraphMass target rightWeight c d := by sorry
theorem two_header_mass_swap (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) : twoHeaderGraphMass vertices capacity a b = twoHeaderGraphMass vertices capacity b a := by
    sorry

/-! Unique-entry-edge graphs: exact rooted and unrooted ordinary series. -/
def ElectionOriginalUniqueEntryEdge {V : Type} (E : V→V→Prop) : Prop :=
  Strong E ∧ ∀ root t,t≠root→∃ edge : V×V,
    (¬DeletedSCC E root t edge.fst ∧ DeletedSCC E root t edge.snd ∧ E edge.fst edge.snd) ∧
      ∀ other : V×V,(¬DeletedSCC E root t other.fst ∧ DeletedSCC E root t other.snd ∧ E other.fst other.snd)→other=edge
def RatPrefixSum (n : Nat) (weight : Nat → Rat) : Rat :=
  ((List.finRange n).map (fun i => weight i.val)).sum
def rationalDivisorTrace (coefficient : Nat → Int) (content : RationalSeries) (n : Nat) : Rat :=
  ((List.finRange n).map (fun i => if n % (i.val + 1) = 0 then
    mkRat (coefficient (i.val + 1)) (i.val + 1) * content (n / (i.val + 1)) else 0)).sum
def rationalEulerLogTrace (content : RationalSeries) : RationalSeries := rationalDivisorTrace (fun _ => 1) content
def rationalEulerSeries (content : RationalSeries) : RationalSeries := rationalSeriesExp (rationalEulerLogTrace content)
def rationalUnitQuotient (denominator numerator : RationalSeries) : RationalSeries
  | 0 => numerator 0
  | n + 1 => numerator (n + 1) - ((List.finRange (n + 1)).map (fun i =>
      denominator (i.val + 1) * rationalUnitQuotient denominator numerator (n - i.val))).sum
termination_by n => n
decreasing_by sorry
def rationalSeriesLog (content : RationalSeries) : RationalSeries
  | 0 => 0
  | n + 1 => content (n + 1) - mkRat 1 (n + 1) *
      ((List.finRange n).map (fun i =>
        (i.val + 1 : Nat) * rationalSeriesLog content (i.val + 1) * content (n - i.val))).sum
termination_by n => n
decreasing_by sorry
def electionAVBlockPhi (n : Nat) : Nat :=
  ((List.range n).map (fun index=>if Nat.gcd (index+1) n=1 then 1 else 0)).sum
def electionUEEAdamsSeries (period : Nat) (content : RationalSeries) : RationalSeries:=
  fun degree=>if period∣degree then content (degree/period) else 0
def electionUEERootedOneMinusShift (rooted : RationalSeries) : RationalSeries
  | 0=>1
  | n+1=> -rooted n
def electionUEERootedWordFactor (rooted : RationalSeries) : RationalSeries :=
  rationalUnitQuotient (electionUEERootedOneMinusShift rooted) rationalSeriesOne
def electionUEERootedBranchOperator (rooted : RationalSeries) : RationalSeries :=
  rationalSeriesProduct (rationalSeriesShift rooted) (electionUEERootedWordFactor rooted)
def electionUEEOriginalDisplayedUnrootedTransform (rooted : RationalSeries) : RationalSeries:=
  let child:=rationalSeriesShift rooted
  fun degree=>RatPrefixSum degree (fun index=>(electionAVBlockPhi (index+1) : Rat)*mkRat 1 (index+1)*
    rationalSeriesLog (rationalUnitQuotient
      (fun mass=>rationalSeriesOne mass-electionUEEAdamsSeries (index+1) child mass) rationalSeriesOne) degree)-
    rationalSeriesProduct child (rationalSeriesProduct child
      (rationalUnitQuotient (fun mass=>rationalSeriesOne mass-child mass) rationalSeriesOne)) degree
/-! Ordinary cardinality is zero on infinite types; every graph population below is finite. -/
noncomputable def publicationCard (A : Type u) : Nat := by
  classical
  exact if finite : Nonempty (FiniteListing A) then finiteCardinality finite else 0
theorem publication_card_from_listing {A : Type u} (listing : FiniteListing A) : publicationCard A = finiteCardinality ⟨listing⟩ := by sorry
def publicationUEEUnrootedSetoid (V : Type) : Setoid {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E} where
  r := fun first second => Nonempty (GraphIso first.val second.val)
  iseqv := by sorry
theorem publication_uee_unrooted_isomorphism (V : Type) (first second : {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E}) : (publicationUEEUnrootedSetoid V).r
    first second ↔ Nonempty (GraphIso first.val second.val) := by sorry
def publicationUEERootedOperator (rooted : RationalSeries) : RationalSeries := rationalEulerSeries (electionUEERootedBranchOperator rooted)
theorem publication_uee_series : ∃ rooted unrooted : RationalSeries, (∀ n, rooted n = (publicationCard (Quotient (rootedFamilySetoid (Sum.inl () : Sum Unit (Fin n)) (fun E =>
    Loopless E ∧ ElectionOriginalUniqueEntryEdge E))) : Rat)) ∧ (∀ n, unrooted n = (publicationCard {graph : Quotient (publicationUEEUnrootedSetoid (Fin n)) // Nonempty (Fin n)} :
    Rat)) ∧ rooted = publicationUEERootedOperator rooted ∧ unrooted = electionUEEOriginalDisplayedUnrootedTransform rooted ∧ ∀ a b : RationalSeries, a =
    publicationUEERootedOperator a → b = electionUEEOriginalDisplayedUnrootedTransform a → a = rooted ∧ b = unrooted := by sorry
theorem publication_unit_quotient_zero (denominator numerator : RationalSeries) : rationalUnitQuotient denominator numerator 0 = numerator 0 := by sorry
theorem publication_unit_quotient_succ (denominator numerator : RationalSeries) (n : Nat) : rationalUnitQuotient denominator numerator (n+1) = numerator (n+1) - ((List.finRange
    (n+1)).map (fun i => denominator (i.val+1) * rationalUnitQuotient denominator numerator (n-i.val))).sum := by sorry
theorem publication_log_zero (content : RationalSeries) : rationalSeriesLog content 0 = 0 := by sorry
theorem publication_log_succ (content : RationalSeries) (n : Nat) : rationalSeriesLog content (n+1) = content (n+1) - mkRat 1 (n+1) * ((List.finRange n).map (fun i => (i.val+1 :
    Nat) * rationalSeriesLog content (i.val+1) * content (n-i.val))).sum := by sorry
theorem publication_euler_value (content : RationalSeries) : rationalEulerSeries content = rationalSeriesExp (rationalEulerLogTrace content) := by sorry
theorem publication_uee_one_minus_zero (rooted : RationalSeries) : electionUEERootedOneMinusShift rooted 0 = 1 := by sorry
theorem publication_uee_one_minus_succ (rooted : RationalSeries) (n : Nat) : electionUEERootedOneMinusShift rooted (n+1) = -rooted n := by sorry

/-! Degree-refined coverage lifts and addition along physical exit chains. -/
section PublicationRefinedLifts
universe q
variable {R : Type u} {T : Type w} {C : Type u} {F : Type w} {M : Type q} {I : Type q} {A : Type w} {S : Type w}
open Classical
def predicateCandidates {A : Type u} : List A → List (A → Prop)
  | [] => [fun _ => False]
  | a :: xs => (predicateCandidates xs).map (fun P v => v = a ∨ P v) ++ (predicateCandidates xs).map (fun P v => v ≠ a ∧ P v)
def sumListing {A : Type u} {B : Type w} (first : FiniteListing A) (second : FiniteListing B) : FiniteListing (Sum A B) where
  elements := first.elements.map Sum.inl ++ second.elements.map Sum.inr
  nodup := by sorry
  complete := by sorry
noncomputable def optionListing {A : Type u} (listing : FiniteListing A) : FiniteListing (Option A) := optionVertexListing listing
def listSigma {A : Type u} {B : A → Type w} (xs : List A) (values : ∀ a, List (B a)) : List (Sigma B) := xs.flatMap (fun a => (values a).map (fun b => ⟨a,b⟩))
def sigmaListing {A : Type u} {B : A → Type w} (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)) : FiniteListing (Sigma B) where
  elements := listSigma first.elements (fun a => (second a).elements)
  nodup := by sorry
  complete := by sorry
abbrev DegreePolynomial (R : Type u) := List ((R → Nat) × Int)
noncomputable def degreePolynomialCoefficient (polynomial : DegreePolynomial R)
    (degree : R → Nat) : Int :=
  (polynomial.map (fun term => if term.fst = degree then term.snd else 0)).sum
def degreePolynomialScale (scalar : Int) (polynomial : DegreePolynomial R) : DegreePolynomial R :=
  polynomial.map (fun term => (term.fst, scalar * term.snd))
def degreePolynomialSum (polynomials : List (DegreePolynomial R)) : DegreePolynomial R :=
  polynomials.flatMap id
def degreeFamilyPolynomial (labels : List A) (degree : A → R → Nat) : DegreePolynomial R :=
  labels.map (fun a => (degree a, 1))
def degreeMonomialProduct (first second : (R → Nat) × Int) : (R → Nat) × Int :=
  (fun r => first.fst r + second.fst r, first.snd * second.snd)
def degreePolynomialMultiply (first second : DegreePolynomial R) : DegreePolynomial R :=
  second.flatMap (fun term => first.map (fun other => degreeMonomialProduct other term))
def degreePolynomialOne (R : Type u) : DegreePolynomial R := [(fun _ => 0, 1)]
def degreePolynomialProduct : List (DegreePolynomial R) → DegreePolynomial R
  | [] => degreePolynomialOne R
  | polynomial :: polynomials => degreePolynomialMultiply polynomial (degreePolynomialProduct polynomials)
def degreePolynomialPower (polynomial : DegreePolynomial R) : Nat → DegreePolynomial R
  | 0 => degreePolynomialOne R
  | n + 1 => degreePolynomialMultiply polynomial (degreePolynomialPower polynomial n)
def degreePolynomialSubtractOne (polynomial : DegreePolynomial R) : DegreePolynomial R :=
  polynomial ++ degreePolynomialScale (-1) (degreePolynomialOne R)
def degreePolynomialMapProfile (transform : (R → Nat) → S → Nat)
    (polynomial : DegreePolynomial R) : DegreePolynomial S :=
  polynomial.map (fun term => (transform term.fst, term.snd))
noncomputable def degreeSourceLinearFactor (r : R) : DegreePolynomial R :=
  [(fun _ => 0, 1), (fun other => if other = r then 1 else 0, 1)]
noncomputable def sourceLinearDegreePolynomial (rows : FiniteListing R) : DegreePolynomial R :=
  degreePolynomialProduct (rows.elements.map degreeSourceLinearFactor)
noncomputable def allowedSourceDegreeExtend (selected : R → Prop)
    (profile : {r // selected r} → Nat) : R → Nat :=
  fun r => if member : selected r then profile ⟨r, member⟩ else 0
noncomputable def targetColumnChoiceDegree (rows : FiniteListing R) (t : T) (chosen : R → Prop) : T → Nat :=
  fun other => if other = t then selectionSize rows.elements chosen else 0
abbrev RequiredColumnChoice (R : Type u) (needed : Prop) :=
  {chosen : R → Prop // needed → ∃ r, chosen r}
noncomputable def requiredColumnChoiceListing (rows : FiniteListing R) (needed : Prop) :
    FiniteListing (RequiredColumnChoice R needed) :=
  subtypeListing (predicateListing rows.elements rows.complete) _
noncomputable def requiredTargetColumnPolynomial (rows : FiniteListing R) (t : T) (needed : Prop) :
    DegreePolynomial T :=
  degreeFamilyPolynomial (requiredColumnChoiceListing rows needed).elements
    (fun chosen => targetColumnChoiceDegree rows t chosen.val)
abbrev ExitLiftEdges (R : Type u) (T : Type w) (required : T → Prop) :=
  {edges : T → R → Prop // (∀ r, ∃ t, edges t r) ∧ (∀ t, required t → ∃ r, edges t r)}
noncomputable def refinedExitLiftPolynomial (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) : DegreePolynomial T :=
  degreePolynomialSum ((predicateCandidates rows.elements).map (fun selected =>
    degreePolynomialScale (AlternatingSign (rows.elements.length - selectionSize rows.elements selected))
      (degreePolynomialProduct (targets.elements.map
        (fun t => requiredTargetColumnPolynomial (subtypeListing rows selected) t (required t))))))
def exitLiftAddBase (base : T → Nat) (increments : T → Nat) : T → Nat :=
  fun t => base t + increments t
noncomputable def bipartiteOutDegree (targets : FiniteListing T) (edges : R → T → Prop) (r : R) : Nat :=
  selectionSize targets.elements (edges r)
def RequiredColumns (R : Type u) (T : Type w) (required : T → Prop) :=
  {edges : R → T → Prop // ∀ t, required t → ∃ r, edges r t}
def RowHit {required : T → Prop} (edges : RequiredColumns R T required) (r : R) : Prop :=
  ∃ t, edges.val r t
def MandatoryTarget : Sum F M → Prop
  | .inl _ => False
  | .inr _ => True
def AllHit {C : Type w} (labels : List C) (hit : C → Prop) : Prop := ∀ c, c ∈ labels → hit c
noncomputable def displayedRefinedLiftPolynomial (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) : DegreePolynomial R :=
  degreePolynomialSum ((predicateCandidates rows.elements).map (fun selected =>
    degreePolynomialScale (AlternatingSign (rows.elements.length - selectionSize rows.elements selected))
      (degreePolynomialMapProfile (allowedSourceDegreeExtend selected) (degreePolynomialMultiply
        (degreePolynomialPower (sourceLinearDegreePolynomial (subtypeListing rows selected)) free.elements.length)
        (degreePolynomialPower (degreePolynomialSubtractOne
          (sourceLinearDegreePolynomial (subtypeListing rows selected))) mandatory.elements.length)))))
structure LevelAssemblyData (C : Type u) (F : Type w) where
  focus : C → Option C
  freeEdges : F → Sum C F → Prop
  direct : Sum C F → Prop
def levelFocusRelation (data : LevelAssemblyData C F) (a b : C) : Prop :=
  data.focus a = some b
def levelFreeRelation (data : LevelAssemblyData C F) (a b : F) : Prop :=
  data.freeEdges a (.inr b)
def levelInternalRelation (data : LevelAssemblyData C F) :
    Sum C F → Sum C F → Prop
  | .inl a, .inl b => levelFocusRelation data a b
  | .inl _, .inr _ => False
  | .inr a, b => data.freeEdges a b
def levelFedRelation (data : LevelAssemblyData C F) :
    Option (Sum C F) → Option (Sum C F) → Prop
  | none, some b => data.direct b
  | some a, some b => levelInternalRelation data a b
  | _, none => False
def LevelConeNode : Option (Sum C F) → Prop
  | some (.inl _) => True
  | _ => False
def LevelAssemblySpec (data : LevelAssemblyData C F) (allowed : C → Prop)
    (ret : Option F) : Prop :=
  Acyclic (levelFocusRelation data) ∧
  Acyclic (levelFreeRelation data) ∧
  (∀ r, ret = some r → ∀ v, ¬ data.freeEdges r v) ∧
  (∀ c, ¬ allowed c → ∃ a, data.focus a = some c) ∧
  ConeAvoidCoverage (levelFedRelation data) none LevelConeNode
abbrev LevelAssembly (C : Type u) (F : Type w) (allowed : C → Prop) (ret : Option F) :=
  {data : LevelAssemblyData C F // LevelAssemblySpec data allowed ret}
def bitValue : Bool → Nat
  | false => 0
  | true => 1
def LevelPhysicalNode (ret : Option F) : Sum C F → Prop
  | .inl _ => True
  | .inr f => ret ≠ some f
noncomputable def levelPhysicalNodeListing (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) : FiniteListing {v : Sum C F // LevelPhysicalNode ret v} :=
  subtypeListing (sumListing cones frees) (LevelPhysicalNode ret)
def levelCompletedRelation (data : LevelAssemblyData C F) (escape : F → Bool) :
    Option (Sum C F) → Option (Sum C F) → Prop
  | none, some b => data.direct b
  | some (.inl c), none => data.focus c = none
  | some (.inr f), none => escape f = true
  | some a, some b => levelInternalRelation data a b
  | none, none => False
def levelFreePhysicalEdges (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) :
    F → Option {v : Sum C F // LevelPhysicalNode ret v} → Prop
  | f, none => escape f = true
  | f, some v => data.freeEdges f v.val
noncomputable def levelNonReturnDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (f : F) : Nat :=
  selectionSize (levelPhysicalNodeListing cones frees ret).elements (fun v => data.freeEdges f v.val)
noncomputable def levelReturnShot (data : LevelAssemblyData C F) (ret : Option F) (f : F) : Bool :=
  match ret with
  | none => false
  | some r => decide (data.freeEdges f (.inr r))
noncomputable def levelFreeBaseDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (f : F) : Nat :=
  bipartiteOutDegree (optionListing (levelPhysicalNodeListing cones frees ret))
    (levelFreePhysicalEdges data escape ret) f
noncomputable def levelFreeRefinedKey (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (f : F) : Nat × Bool :=
  (levelFreeBaseDegree cones frees data escape ret f, levelReturnShot data ret f)
def LevelFreeEscapeRule (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (escape : F → Bool) : Prop :=
  ∀ f, levelNonReturnDegree cones frees data ret f = 0 → escape f = true
variable {Targets : I → Type u}
def levelExitResolvedEdges (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F)
    (external : F → ∀ i, Targets i → Prop) :
    F → Sum (Option {v : Sum C F // LevelPhysicalNode ret v}) (Sigma Targets) → Prop
  | f, .inl v => levelFreePhysicalEdges data escape ret f v
  | f, .inr target => external f target.fst target.snd
noncomputable def levelExitResolvedDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : FiniteListing I) (targets : ∀ i, FiniteListing (Targets i))
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F)
    (external : F → ∀ i, Targets i → Prop) (f : F) : Nat :=
  bipartiteOutDegree
    (sumListing (optionListing (levelPhysicalNodeListing cones frees ret)) (sigmaListing layers targets))
    (levelExitResolvedEdges data escape ret external) f
structure LevelExitChain (F : Type w) (depth : Nat) (targets : Fin depth → Type u) where
  edges : F → ∀ i, targets i → Prop
  minimum : F → Option (Fin depth)
  empty : ∀ f, minimum f = none → ∀ i t, ¬ edges f i t
  settled : ∀ f i, minimum f = some i → ∃ t, edges f i t
  earlier : ∀ f j, minimum f = some j → ∀ i, i.val < j.val → ∀ t, ¬ edges f i t
theorem publication_refined_lift_coefficients (rows : FiniteListing R) (targets : FiniteListing T) (required : T → Prop) (degree : T → Nat) : degreePolynomialCoefficient
    (refinedExitLiftPolynomial rows targets required) degree = (publicationCard {edges : ExitLiftEdges R T required // bipartiteOutDegree rows edges.val = degree} : Int) := by
    sorry
theorem publication_refined_lift_add_base (rows : FiniteListing R) (targets : FiniteListing T) (required : T → Prop) (base degree : T → Nat) : degreePolynomialCoefficient
    (degreePolynomialMapProfile (exitLiftAddBase base) (refinedExitLiftPolynomial rows targets required)) degree = (publicationCard {edges : ExitLiftEdges R T required //
    exitLiftAddBase base (bipartiteOutDegree rows edges.val) = degree} : Int) := by sorry
theorem publication_displayed_source_lift (rows : FiniteListing R) (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) : degreePolynomialCoefficient
    (displayedRefinedLiftPolynomial rows free mandatory) degree = (publicationCard {graph : {edges : RequiredColumns R (Sum F M) MandatoryTarget // AllHit rows.elements (RowHit
    edges)} // ∀ r, bipartiteOutDegree (sumListing free mandatory) graph.val.val r = degree r} : Int) := by sorry
theorem publication_level_exit_resolved_degree_with_escape (cones : FiniteListing C) (frees : FiniteListing F) (layers : FiniteListing I) (targets : ∀ i, FiniteListing (Targets i))
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (external : F → ∀ i, Targets i → Prop) (f : F) : levelExitResolvedDegree cones frees layers targets data
    escape ret external f = levelNonReturnDegree cones frees data ret f + bitValue (escape f) + (layers.elements.map (fun i => bipartiteOutDegree (targets i) (fun s t => external s
    i t) f)).sum := by sorry
theorem publication_level_exit_degree_accumulation (beforeLayers afterLayers : List I) (targets : ∀ i, FiniteListing (Targets i)) (external : F → ∀ i, Targets i → Prop) (base : F →
    Nat) (f : F) : base f + ((beforeLayers ++ afterLayers).map (fun i => bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum = (base f + (beforeLayers.map (fun i =>
    bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum) + (afterLayers.map (fun i => bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum := by sorry
theorem publication_exit_chain_minimum_degree {depth : Nat} {targets : Fin depth → Type u} (listing : ∀ i, FiniteListing (targets i)) (chain : LevelExitChain F depth targets) (f :
    F) (i : Fin depth) : chain.minimum f = some i ↔ 0 < bipartiteOutDegree (listing i) (fun s t => chain.edges s i t) f ∧ ∀ j, j.val < i.val → bipartiteOutDegree (listing j) (fun s
    t => chain.edges s j t) f = 0 := by sorry
end PublicationRefinedLifts

/-! Simultaneous marked validity, on actual SCC quotients at every depth. -/
structure MarkedStrongState where
  carrier : Type u
  vertices : FiniteListing carrier
  relation : carrier → carrier → Prop
  header : carrier
  marks : carrier → Prop
  strong : Strong relation
  headerValid : T1T2Collapse relation header
def MarkedStrongState.AllMarksValid (state : MarkedStrongState.{u}) : Prop :=
  ∀ x, state.marks x → T1T2Collapse state.relation x
structure MarkedPeelBlock (state : MarkedStrongState.{u}) where
  region : state.carrier → Prop
  entry : {v // region v}
  outsideHeader : ¬ region state.header
  commonEntry : ∀ a d, ¬ region a → region d → state.relation a d → d = entry.val
  strong : ∀ a d, region a → region d → Reach (inside state.relation region) a d
  escape : ∀ a d, region a → ¬ region d → state.relation a d →
    ∀ xs, Path state.relation d xs entry.val → state.header ∈ xs ++ [entry.val]
theorem publication_peel_return_strong (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) : Strong (returnRelation state.relation block.region block.entry) := by sorry
noncomputable def MarkedPeelBlock.returnState (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) : MarkedStrongState.{u} where
  carrier := Option {v // block.region v}
  vertices := optionListing (subtypeListing state.vertices block.region)
  relation := returnRelation state.relation block.region block.entry
  header := some block.entry
  marks := fun q => match q with | none => False | some x => state.marks x.val ∧ x ≠ block.entry
  strong := by sorry
  headerValid := by sorry
def MarkedLevelVertex (state : MarkedStrongState.{u}) := Component (deleteVertex state.relation state.header)
def markedLevelLabel (state : MarkedStrongState.{u}) : state.carrier → MarkedLevelVertex state :=
  componentOf (deleteVertex state.relation state.header)
def markedLevelRelation (state : MarkedStrongState.{u}) := quotientRelation state.relation (markedLevelLabel state)
theorem marked_level_entry_exists (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : ∃ b, markedLevelLabel state b = q ∧ (∀ a d, ¬ (markedLevelLabel state a = q) →
    markedLevelLabel state d = q → state.relation a d → d = b) ∧ HUreducible (inside state.relation (fun a => markedLevelLabel state a = q)) b := by sorry
noncomputable def markedLevelEntry (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : state.carrier :=
  Classical.choose (marked_level_entry_exists state q)
noncomputable def markedLevelChildBlock (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) : MarkedPeelBlock state where
  region := fun a => markedLevelLabel state a = q
  entry := ⟨markedLevelEntry state q, by sorry⟩
  outsideHeader := by sorry
  commonEntry := by sorry
  strong := by sorry
  escape := by sorry
def MarkedLevelRoots (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Prop :=
  ∃ x, state.marks x ∧ markedLevelLabel state x = q
def MarkedLevelFatChild (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Prop :=
  (∃ a b, markedLevelLabel state a = q ∧ markedLevelLabel state b = q ∧ a ≠ b) ∧
    ∃ x, state.marks x ∧ markedLevelLabel state x = q
inductive MarkedLevelTreeConditions : MarkedStrongState.{u} → Prop where
  | node (state : MarkedStrongState.{u})
      (level : ∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q)
      (children : ∀ q, ∀ different : q ≠ markedLevelLabel state state.header,
        MarkedLevelFatChild state q →
          MarkedLevelTreeConditions ((markedLevelChildBlock state q different).returnState state)) :
      MarkedLevelTreeConditions state
structure MarkedReturnContext (state : MarkedStrongState.{u}) where
  fresh : state.carrier
  different : fresh ≠ state.header
  unmarked : ¬ state.marks fresh
  deletedSink : ∀ q, ¬ deleteVertex state.relation state.header fresh q
theorem publication_return_state_fields (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) : (block.returnState state).carrier = Option {v // block.region v} ∧ HEq
    (block.returnState state).vertices (optionListing (subtypeListing state.vertices block.region)) ∧ HEq (block.returnState state).relation (returnRelation state.relation
    block.region block.entry) ∧ HEq (block.returnState state).header (some block.entry) ∧ HEq (block.returnState state).marks ((fun q => q.elim False (fun x => state.marks x.val ∧
    x ≠ block.entry)) : Option {v // block.region v} → Prop) := by sorry
theorem publication_level_child_fields (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) (different : q ≠ markedLevelLabel state state.header) : (markedLevelChildBlock
    state q different).region = (fun a => markedLevelLabel state a = q) ∧ (markedLevelChildBlock state q different).entry.val = markedLevelEntry state q := by sorry
theorem publication_marked_level_entry_spec (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : markedLevelLabel state (markedLevelEntry state q) = q ∧ (∀ a d, ¬
    (markedLevelLabel state a = q) → markedLevelLabel state d = q → state.relation a d → d = markedLevelEntry state q) ∧ HUreducible (inside state.relation (fun a =>
    markedLevelLabel state a = q)) (markedLevelEntry state q) := by sorry
theorem publication_marked_level_root_fiber (state : MarkedStrongState.{u}) (a : state.carrier) : markedLevelLabel state a = markedLevelLabel state state.header ↔ a = state.header
    := by sorry
theorem publication_marked_level_joint_conjunction (state : MarkedStrongState.{u}) : state.AllMarksValid ↔ (∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state)
    q) ∧ ∀ q, ∀ different : q ≠ markedLevelLabel state state.header, MarkedLevelFatChild state q → ((markedLevelChildBlock state q different).returnState state).AllMarksValid := by
    sorry
theorem publication_marked_level_return_child_rank_lt (state : MarkedStrongState.{u}) (context : MarkedReturnContext state) (q : MarkedLevelVertex state) (different : q ≠
    markedLevelLabel state state.header) (fat : MarkedLevelFatChild state q) : ((markedLevelChildBlock state q different).returnState state).vertices.elements.length - 1 <
    state.vertices.elements.length - 1 := by sorry
theorem publication_marked_level_tree_conjunction_iff (state : MarkedStrongState.{u}) : state.AllMarksValid ↔ MarkedLevelTreeConditions state := by sorry

/-! Source/sink, unique-source, marked-sink and combined DAG tables. -/
def unitListing : FiniteListing Unit := ⟨[()], by sorry, by sorry⟩
abbrev DAGraph (V : Type u) := {E : V → V → Prop // Acyclic E}
abbrev FixedSingleSourceDAG (V : Type u) := {graph : DAGraph (Sum Unit V) // ∀ v, Source graph.val v ↔ v = .inl ()}
abbrev FixedSourceMarkedSinkDAG (V : Type u) (r : V) := {graph : FixedSingleSourceDAG V // Sink graph.val.val (.inr r)}
noncomputable def graphInDegree (vertices : FiniteListing V) (E : V → V → Prop) (r : V) : Nat :=
  selectionSize vertices.elements (fun a => E a r)
def OnlyOutputNeighbor (E : V → V → Prop) (r a : V) : Prop :=
  E a r ∧ ∀ b, E a b → b = r
noncomputable def graphMonopolyCount (vertices : FiniteListing V) (E : V → V → Prop) (r : V) : Nat :=
  selectionSize vertices.elements (OnlyOutputNeighbor E r)
noncomputable def markedSingleSourceKey (vertices : FiniteListing V) (r : V)
    (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) (graph : FixedSourceMarkedSinkDAG V r) : Prop :=
  selectionSize (sumListing unitListing vertices).elements (fun v => graph.val.val.val (.inl ()) v) = d ∧
    selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val.val) = l ∧
    graphInDegree vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r = e ∧
    decide (graph.val.val.val (.inl ()) (.inr r)) = s ∧
    graphMonopolyCount vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r = o ∧
    decide (OnlyOutputNeighbor graph.val.val.val (.inr r) (.inl ())) = q
def refinedShootingKernel (p m r : Nat) : Int :=
  IntPrefixSum (m + 1) (fun v => AlternatingSign (m - v) * (Binomial m v : Int) *
    (((2 ^ (v + r) - 1) ^ p : Nat) : Int))
def sourceCoverDegreeKernel (n m d : Nat) : Nat :=
  if m ≤ d then Binomial (n - m) (d - m) else 0
def markedSourceCoverKernel (n m e d : Nat) (s q : Bool) : Nat :=
  if q = (s && decide (d = 1)) ∧ (e = 0 → s = true) ∧
      bitValue s + (m - (if e = 0 then 1 else 0)) ≤ d then
    Binomial ((n - 1) - (m - (if e = 0 then 1 else 0)))
      ((d - bitValue s) - (m - (if e = 0 then 1 else 0))) else 0
def markedShootingKernel (p m r d o : Nat) : Int :=
  (Binomial p d : Int) * (Binomial d o : Int) * refinedShootingKernel (p - o) m r
def dagSourceSinkTable : Nat → Nat → Nat → Int
  | 0, k, l => if k = 0 ∧ l = 0 then 1 else 0
  | n + 1, k, l => if k = 0 ∨ n + 1 < k ∨ n + 1 < l then 0 else
      (Binomial (n + 1) k : Int) * IntPrefixSum (k + 1) (fun i =>
        IntPrefixSum (n + 1 - k + 1) (fun m => IntPrefixSum (n + 1 - k + 1) (fun s =>
          dagSourceSinkTable (n + 1 - k) m s * ((Binomial k i : Int) *
            refinedShootingKernel (k - i) m (n + 1 - k - m) * (if i + s = l then (1 : Int) else 0)))))
termination_by n => n
decreasing_by sorry
def singleSourceSinkTable : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | 1, d, l => if d = 0 ∧ l = 1 then 1 else 0
  | n + 2, d, l => IntPrefixSum (n + 2) (fun m =>
      dagSourceSinkTable (n + 1) m l * (sourceCoverDegreeKernel (n + 1) m d : Int))
def markedDAGSourceSinkTable : Nat → Nat → Nat → Nat → Nat → Int
  | 0, _, _, _, _ => 0
  | n + 1, k, l, d, o =>
      if k = 0 ∨ l = 0 ∨ n + 1 < k ∨ n + 1 < l ∨ n + 1 < d ∨ n + 1 < o ∨ d < o then 0 else
      if d = 0 then dagSourceSinkTable n (k - 1) (l - 1) else
      if n + 1 ≤ k then 0 else
      (Binomial n k : Int) *
        IntPrefixSum (n + 1 - k + 1) (fun m => IntPrefixSum (n + 1 - k + 1) (fun s =>
          IntPrefixSum (n + 1 - k + 1) (fun e => IntPrefixSum (n + 1 - k + 1) (fun v =>
            markedDAGSourceSinkTable (n + 1 - k) m s e v *
              IntPrefixSum (k + 1) (fun i => (Binomial k i : Int) *
                IntPrefixSum (k + 1) (fun h => IntPrefixSum (k + 1) (fun j =>
                  (if e = 0 → 0 < h then markedShootingKernel (k - i) (m - (if e = 0 then 1 else 0))
                    ((n + 1 - k - 1) - (m - (if e = 0 then 1 else 0))) h j else 0) *
                      (if i + s = l ∧ h + e = d ∧ j + v = o then (1 : Int) else 0))))))))
termination_by n => n
decreasing_by sorry
def markedSingleSourceTable : Nat → Nat → Nat → Nat → Bool → Nat → Bool → Int
  | 0, _, _, _, _, _, _ => 0
  | 1, _, _, _, _, _, _ => 0
  | n + 2, d, l, e, s, o, q => IntPrefixSum (n + 2) (fun m =>
      markedDAGSourceSinkTable (n + 1) m l e o * (markedSourceCoverKernel (n + 1) m e d s q : Int))
theorem publication_dag_table (n k l : Nat) : dagSourceSinkTable n k l = (publicationCard {graph : DAGraph (Fin n) // selectionSize (finListing n).elements (Source graph.val) = k ∧
    selectionSize (finListing n).elements (Sink graph.val) = l} : Int) := by sorry
theorem publication_unique_source_table (n d l : Nat) : singleSourceSinkTable (n+1) d l = (publicationCard {graph : FixedSingleSourceDAG (Fin n) // selectionSize (sumListing
    unitListing (finListing n)).elements (fun v => graph.val.val (.inl ()) v) = d ∧ selectionSize (sumListing unitListing (finListing n)).elements (Sink graph.val.val) = l} : Int)
    := by sorry
theorem publication_marked_sink_table (n k l d o : Nat) : markedDAGSourceSinkTable (n+1) k l d o = (publicationCard {graph : {graph : DAGraph (Option (Fin n)) // Sink graph.val
    none} // selectionSize (optionListing (finListing n)).elements (Source graph.val.val) = k ∧ selectionSize (optionListing (finListing n)).elements (Sink graph.val.val) = l ∧
    graphInDegree (optionListing (finListing n)) graph.val.val none = d ∧ graphMonopolyCount (optionListing (finListing n)) graph.val.val none = o} : Int) := by sorry
theorem publication_combined_source_sink_table (n d l e : Nat) (s : Bool) (o : Nat) (q : Bool) : markedSingleSourceTable (n+2) d l e s o q = (publicationCard {graph :
    FixedSourceMarkedSinkDAG (Option (Fin n)) none // markedSingleSourceKey (optionListing (finListing n)) none d l e s o q graph} : Int) := by sorry
theorem publication_dag_table_boundary (k l : Nat) : dagSourceSinkTable 0 k l = if k=0 ∧ l=0 then 1 else 0 := by sorry
theorem publication_unique_source_empty (d l : Nat) : singleSourceSinkTable 0 d l = 0 := by sorry
theorem publication_marked_sink_empty (k l d o : Nat) : markedDAGSourceSinkTable 0 k l d o = 0 := by sorry
theorem publication_combined_small (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) : markedSingleSourceTable 0 d l e s o q = 0 ∧ markedSingleSourceTable 1 d l e s o q = 0 := by sorry

/-! Rooted-tree shape compression, including all refined assembly keys. -/
section PublicationFocusOrbits
variable {W : Type w} {C : Type u} {F : Type w}
open Classical
def RootedFocusForest (V : Type u) :=
  {focus : V → Option V // Acyclic (fun a b => focus a = some b)}
def ForestArc (forest : RootedFocusForest V) (a b : V) : Prop :=
  forest.val a = some b
def transportedFocus (iso : LabelIso V W) (forest : RootedFocusForest V) (w : W) : Option W :=
  Option.map iso.forward (forest.val (iso.backward w))
def transportForest (iso : LabelIso V W) (forest : RootedFocusForest V) : RootedFocusForest W := ⟨transportedFocus iso forest, by sorry⟩
def FocusIsUp (forest : RootedFocusForest V) (v : V) : Prop := forest.val v = none
def FocusHasChild (forest : RootedFocusForest V) (v : V) : Prop :=
  ∃ c, ForestArc forest c v
noncomputable def focusChartTag (forest : RootedFocusForest V) (v : V) : Bool × Bool :=
  (decide (FocusIsUp forest v), decide (FocusHasChild forest v))
def focusGraftParent (forest : RootedFocusForest V) : Sum Unit V → Sum Unit V
  | .inl _ => .inl ()
  | .inr v => match forest.val v with
    | none => .inl ()
    | some p => .inr p
def FocusGraftArc (forest : RootedFocusForest V) (a b : Sum Unit V) : Prop :=
  b ≠ Sum.inl () ∧ a = focusGraftParent forest b
def focusTreeGraft (vertices : FiniteListing V) (forest : RootedFocusForest V) : RootedParentTree (Sum Unit V) (Sum.inl ()) where
  parent := focusGraftParent forest
  root := by sorry
  acyclic := by sorry
  flow := by sorry
def deletedTreeFocusValue (tree : RootedParentTree (Sum Unit V) (Sum.inl ())) (v : V) : Option V :=
  match tree.parent (Sum.inr v) with
  | .inl _ => none
  | .inr p => some p
def deletedTreeFocus (tree : RootedParentTree (Sum Unit V) (Sum.inl ())) : RootedFocusForest V := ⟨deletedTreeFocusValue tree, by sorry⟩
abbrev RootFixingLabelIso (root : V) := {labels : LabelIso V V // labels.forward root = root}
def GraftedTreeParentAutomorphism (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (labels : RootFixingLabelIso (Sum.inl () : Sum Unit V)) : Prop :=
  ∀ node, labels.val.forward ((focusTreeGraft vertices forest).parent node) =
    (focusTreeGraft vertices forest).parent (labels.val.forward node)
abbrev GraftedTreeAutomorphismFamily (vertices : FiniteListing V) (forest : RootedFocusForest V) :=
  {labels : RootFixingLabelIso (Sum.inl () : Sum Unit V) // GraftedTreeParentAutomorphism vertices forest labels}
theorem publication_finite_forestListing (listing : FiniteListing V) : Nonempty (FiniteListing (RootedFocusForest V)) := by sorry
noncomputable def forestListing (listing : FiniteListing V) : FiniteListing (RootedFocusForest V) := Classical.choice (publication_finite_forestListing listing)
theorem publication_complete_forestListing (listing : FiniteListing V) : (forestListing listing).elements.Nodup ∧ ∀ a, a ∈ (forestListing listing).elements := by sorry
theorem publication_finite_graftedTreeAutomorphismListing (vertices : FiniteListing V) (forest : RootedFocusForest V) : Nonempty (FiniteListing (GraftedTreeAutomorphismFamily
    vertices forest)) := by sorry
noncomputable def graftedTreeAutomorphismListing (vertices : FiniteListing V) (forest : RootedFocusForest V) : FiniteListing (GraftedTreeAutomorphismFamily vertices forest) := Classical.choice (publication_finite_graftedTreeAutomorphismListing vertices forest)
theorem publication_complete_graftedTreeAutomorphismListing (vertices : FiniteListing V) (forest : RootedFocusForest V) : (graftedTreeAutomorphismListing vertices
    forest).elements.Nodup ∧ ∀ a, a ∈ (graftedTreeAutomorphismListing vertices forest).elements := by sorry
theorem publication_finite_focusChartClassListing : Nonempty (FiniteListing (Bool × Bool)) := by sorry
noncomputable def focusChartClassListing  : FiniteListing (Bool × Bool) := Classical.choice (publication_finite_focusChartClassListing )
theorem publication_complete_focusChartClassListing : (focusChartClassListing ).elements.Nodup ∧ ∀ a, a ∈ (focusChartClassListing ).elements := by sorry
def TagFiber {A : Type u} {Index : Type w} (tag : A → Index) (i : Index) := {a // tag a = i}
theorem publication_finite_tagFiberListing {A : Type u} {Index : Type w} (listing : FiniteListing A) (tag : A → Index) (i : Index) : Nonempty (FiniteListing (TagFiber tag i)) := by
    sorry
noncomputable def tagFiberListing {A : Type u} {Index : Type w} (listing : FiniteListing A) (tag : A → Index) (i : Index) : FiniteListing (TagFiber tag i) := Classical.choice (publication_finite_tagFiberListing listing tag i)
theorem publication_complete_tagFiberListing {A : Type u} {Index : Type w} (listing : FiniteListing A) (tag : A → Index) (i : Index) : (tagFiberListing listing tag
    i).elements.Nodup ∧ ∀ a, a ∈ (tagFiberListing listing tag i).elements := by sorry
def FocusShapeWithTags (shape : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (forest : RootedFocusForest W) : Prop :=
  (∃ labels : LabelIso V W, transportForest labels shape = forest) ∧
    ∀ w, focusChartTag forest w = targetTag w
abbrev FocusMarkedShapeFamily (shape : RootedFocusForest V) (targetTag : W → Bool × Bool) :=
  {forest : RootedFocusForest W // FocusShapeWithTags shape targetTag forest}
theorem publication_finite_focusMarkedShapeListing (target : FiniteListing W) (shape : RootedFocusForest V) (targetTag : W → Bool × Bool) : Nonempty (FiniteListing
    (FocusMarkedShapeFamily shape targetTag)) := by sorry
noncomputable def focusMarkedShapeListing (target : FiniteListing W) (shape : RootedFocusForest V) (targetTag : W → Bool × Bool) : FiniteListing (FocusMarkedShapeFamily shape targetTag) := Classical.choice (publication_finite_focusMarkedShapeListing target shape targetTag)
theorem publication_complete_focusMarkedShapeListing (target : FiniteListing W) (shape : RootedFocusForest V) (targetTag : W → Bool × Bool) : (focusMarkedShapeListing target shape
    targetTag).elements.Nodup ∧ ∀ a, a ∈ (focusMarkedShapeListing target shape targetTag).elements := by sorry
def focusShapeSetoid (C : Type u) : Setoid (RootedFocusForest C) where
  r first second := ∃ labels : LabelIso C C, transportForest labels first = second
  iseqv := by sorry
abbrev UnlabeledFocusShape (C : Type u) := Quotient (focusShapeSetoid C)
def focusShapeClass (forest : RootedFocusForest C) : UnlabeledFocusShape C := Quotient.mk _ forest
noncomputable def focusOrbitTag (forest : RootedFocusForest C) : UnlabeledFocusShape C × (C → Bool × Bool) :=
  (focusShapeClass forest, focusChartTag forest)
abbrev FiniteTagImage {X : Type u} {A : Type v} (tag : X → A) := {a : A // ∃ x, tag x = a}
theorem publication_finite_finiteTagImageListing {X : Type u} {A : Type v} (source : FiniteListing X) (tag : X → A) : Nonempty (FiniteListing (FiniteTagImage tag)) := by sorry
noncomputable def finiteTagImageListing {X : Type u} {A : Type v} (source : FiniteListing X) (tag : X → A) : FiniteListing (FiniteTagImage tag) := Classical.choice (publication_finite_finiteTagImageListing source tag)
theorem publication_complete_finiteTagImageListing {X : Type u} {A : Type v} (source : FiniteListing X) (tag : X → A) : (finiteTagImageListing source tag).elements.Nodup ∧ ∀ a, a ∈
    (finiteTagImageListing source tag).elements := by sorry
noncomputable def finiteTagImageRepresentative {X : Type u} {A : Type w} (tag : X → A) (image : FiniteTagImage tag) : X := Classical.choose image.property
abbrev FixedFocusLevelAssembly (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :=
  {assembly : LevelAssembly C F allowed ret // assembly.val.focus = forest.val}
abbrev FixedFocusEscapeAssembly (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :=
  {pair : FixedFocusLevelAssembly forest allowed ret × (F → Bool) //
    LevelFreeEscapeRule cones frees pair.1.val.val ret pair.2}
theorem publication_finite_fixedFocusEscapeAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    : Nonempty (FiniteListing (FixedFocusEscapeAssembly cones frees forest allowed ret)) := by sorry
noncomputable def fixedFocusEscapeAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) : FiniteListing (FixedFocusEscapeAssembly cones frees forest allowed ret) := Classical.choice (publication_finite_fixedFocusEscapeAssemblyListing cones frees forest allowed ret)
theorem publication_complete_fixedFocusEscapeAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option
    F) : (fixedFocusEscapeAssemblyListing cones frees forest allowed ret).elements.Nodup ∧ ∀ a, a ∈ (fixedFocusEscapeAssemblyListing cones frees forest allowed ret).elements := by
    sorry
structure LevelAssemblyOrbitKey (C : Type u) where
  up : C → Prop
  directSize : Nat
  returnIndegree : Nat
  returnDirect : Bool

open Classical
noncomputable def levelAssemblyOrbitKey (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : LevelAssemblyOrbitKey C where
  up := fun c => data.focus c = none
  directSize := selectionSize (sumListing cones frees).elements data.direct
  returnIndegree := match ret with
    | none => 0
    | some r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r))
  returnDirect := match ret with
    | none => false
    | some r => decide (data.direct (.inr r))
noncomputable def levelFreeRefinedMultiset (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) : List (Nat × Bool) :=
  frees.elements.map (levelFreeRefinedKey cones frees data escape ret)
noncomputable def fixedFocusLevelRefinedMass (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  ((fixedFocusEscapeAssemblyListing cones frees forest allowed ret).elements.map (fun assembly =>
    weight (levelAssemblyOrbitKey cones frees assembly.val.1.val.val ret,
      levelFreeRefinedMultiset cones frees assembly.val.1.val.val assembly.val.2 ret))).sum
noncomputable def focusShapeLabelMultiplicity (cones : FiniteListing C) (shape : RootedFocusForest C) : Nat :=
  (focusChartClassListing.elements.map (fun i => Factorial
    (tagFiberListing cones (focusChartTag shape) i).elements.length)).prod /
      (graftedTreeAutomorphismListing cones shape).elements.length
def PortalTargetSet (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) :=
  {targeted : V → Prop // (∀ v, portals v → targeted v) ∧
    selectionSize (subtypeListing vertices up).elements (fun v => targeted v.val) = inside ∧
    selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => targeted v.val) = outside}
theorem publication_finite_portalTargetSetListing (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) : Nonempty (FiniteListing (PortalTargetSet vertices up
    portals inside outside)) := by sorry
noncomputable def portalTargetSetListing (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) : FiniteListing (PortalTargetSet vertices up portals inside outside) := Classical.choice (publication_finite_portalTargetSetListing vertices up portals inside outside)
theorem publication_complete_portalTargetSetListing (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) : (portalTargetSetListing vertices up portals inside
    outside).elements.Nodup ∧ ∀ a, a ∈ (portalTargetSetListing vertices up portals inside outside).elements := by sorry
noncomputable def portalTargetTag (up targeted : V → Prop) (v : V) : Bool × Bool :=
  (decide (up v), decide (targeted v))
theorem publication_focus_transport_value (iso : LabelIso V W) (forest : RootedFocusForest V) : (transportForest iso forest).val = transportedFocus iso forest := by sorry
theorem publication_focus_graft_parent (vertices : FiniteListing V) (forest : RootedFocusForest V) : (focusTreeGraft vertices forest).parent = focusGraftParent forest := by sorry
theorem publication_deleted_focus_value (tree : RootedParentTree (Sum Unit V) (Sum.inl ())) : (deletedTreeFocus tree).val = deletedTreeFocusValue tree := by sorry
theorem publication_focus_shape_relation (first second : RootedFocusForest C) : (focusShapeSetoid C).r first second ↔ ∃ labels : LabelIso C C, transportForest labels first = second
    := by sorry
theorem publication_level_orbit_key_fields (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F) (ret : Option F) : (levelAssemblyOrbitKey cones frees
    data ret).up = (fun c => data.focus c = none) ∧ (levelAssemblyOrbitKey cones frees data ret).directSize = selectionSize (sumListing cones frees).elements data.direct ∧
    (levelAssemblyOrbitKey cones frees data ret).returnIndegree = ret.elim 0 (fun r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r))) ∧ (levelAssemblyOrbitKey
    cones frees data ret).returnDirect = ret.elim false (fun r => decide (data.direct (.inr r))) := by sorry
theorem publication_portal_population (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) : PortalTargetSet vertices up portals inside outside = {targeted :
    V → Prop // (∀ v, portals v → targeted v) ∧ selectionSize (subtypeListing vertices up).elements (fun v => targeted v.val) = inside ∧ selectionSize (subtypeListing vertices (fun
    v => ¬ up v)).elements (fun v => targeted v.val) = outside} := by sorry
theorem publication_graft_root (forest : RootedFocusForest V) : focusGraftParent forest (.inl ()) = .inl () := by sorry
theorem publication_graft_nonroot (forest : RootedFocusForest V) (v : V) : focusGraftParent forest (.inr v) = (forest.val v).elim (.inl ()) Sum.inr := by sorry
theorem publication_deleted_focus_parent (tree : RootedParentTree (Sum Unit V) (Sum.inl ())) (v : V) : deletedTreeFocusValue tree v = Sum.elim (fun _ : Unit => none) some
    (tree.parent (.inr v)) := by sorry
theorem publication_internal_cones (data : LevelAssemblyData C F) (a b : C) : levelInternalRelation data (.inl a) (.inl b) ↔ data.focus a = some b := by sorry
theorem publication_internal_cone_free (data : LevelAssemblyData C F) (a : C) (b : F) : levelInternalRelation data (.inl a) (.inr b) ↔ False := by sorry
theorem publication_internal_free (data : LevelAssemblyData C F) (a : F) (b : Sum C F) : levelInternalRelation data (.inr a) b ↔ data.freeEdges a b := by sorry
theorem publication_value_LevelFreeEscapeRule (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F) (ret : Option F) (escape : F → Bool) :
    LevelFreeEscapeRule cones frees data ret escape = ( ∀ f, levelNonReturnDegree cones frees data ret f = 0 → escape f = true ) := by sorry
theorem publication_value_levelFreeBaseDegree (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (f : F) :
    levelFreeBaseDegree cones frees data escape ret f = ( bipartiteOutDegree (optionListing (levelPhysicalNodeListing cones frees ret)) (levelFreePhysicalEdges data escape ret) f )
    := by sorry
theorem publication_value_levelFreeRefinedKey (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (f : F) :
    levelFreeRefinedKey cones frees data escape ret f = ( (levelFreeBaseDegree cones frees data escape ret f, levelReturnShot data ret f) ) := by sorry
theorem publication_value_focusShapeLabelMultiplicity (cones : FiniteListing C) (shape : RootedFocusForest C) : focusShapeLabelMultiplicity cones shape = (
    (focusChartClassListing.elements.map (fun i => Factorial (tagFiberListing cones (focusChartTag shape) i).elements.length)).prod / (graftedTreeAutomorphismListing cones
    shape).elements.length ) := by sorry
theorem publication_value_fixedFocusLevelRefinedMass (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : fixedFocusLevelRefinedMass cones frees forest allowed ret weight = ( ((fixedFocusEscapeAssemblyListing cones
    frees forest allowed ret).elements.map (fun assembly => weight (levelAssemblyOrbitKey cones frees assembly.val.1.val.val ret, levelFreeRefinedMultiset cones frees
    assembly.val.1.val.val assembly.val.2 ret))).sum ) := by sorry
theorem publication_value_levelFreeRefinedMultiset (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) :
    levelFreeRefinedMultiset cones frees data escape ret = ( frees.elements.map (levelFreeRefinedKey cones frees data escape ret) ) := by sorry
theorem publication_value_focusOrbitTag (forest : RootedFocusForest C) : focusOrbitTag forest = ( (focusShapeClass forest, focusChartTag forest) ) := by sorry
theorem deleted_grafted_focus_inverse (vertices : FiniteListing V) (forest : RootedFocusForest V) : deletedTreeFocus (focusTreeGraft vertices forest) = forest := by sorry
theorem grafted_deleted_tree_inverse (vertices : FiniteListing V) (tree : RootedParentTree (Sum Unit V) (Sum.inl ())) : focusTreeGraft vertices (deletedTreeFocus tree) = tree := by
    sorry
theorem focus_marked_shape_rooted_tree_formula {W : Type u} (source : FiniteListing V) (target : FiniteListing W) (shape : RootedFocusForest V) (targetTag : W → Bool × Bool) (same
    : ∀ i, (tagFiberListing source (focusChartTag shape) i).elements.length = (tagFiberListing target targetTag i).elements.length) : (focusMarkedShapeListing target shape
    targetTag).elements.length = (focusChartClassListing.elements.map (fun i => Factorial (tagFiberListing source (focusChartTag shape) i).elements.length)).prod /
    (graftedTreeAutomorphismListing source shape).elements.length := by sorry
theorem admissible_focus_refined_mass_relabel (cones : FiniteListing C) (frees : FiniteListing F) (labels : LabelIso C C) (first second : RootedFocusForest C) (carried :
    transportForest labels first = second) (allowed : C → Prop) (ret : Option F) (sourcePortals : ∀ c, ¬ allowed c → FocusHasChild first c) (targetPortals : ∀ c, ¬ allowed c →
    FocusHasChild second c) (sameUp : ∀ c, FocusIsUp first c ↔ FocusIsUp second c) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : fixedFocusLevelRefinedMass cones
    frees first allowed ret weight = fixedFocusLevelRefinedMass cones frees second allowed ret weight := by sorry
theorem complete_focus_refined_orbit_compression (cones : FiniteListing C) (frees : FiniteListing F) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List
    (Nat × Bool) → Nat) : ((forestListing cones).elements.map (fun forest => fixedFocusLevelRefinedMass cones frees forest allowed ret weight)).sum = ((finiteTagImageListing
    (forestListing cones) (@focusOrbitTag C)).elements.map (fun image => focusShapeLabelMultiplicity cones (finiteTagImageRepresentative (@focusOrbitTag C) image) *
    fixedFocusLevelRefinedMass cones frees (finiteTagImageRepresentative (@focusOrbitTag C) image) allowed ret weight)).sum := by sorry
theorem focus_marked_shape_refined_weighted_factorial (cones : FiniteListing C) (frees : FiniteListing F) (shape : RootedFocusForest C) (tag : C → Bool × Bool) (same : ∀ i,
    (tagFiberListing cones (focusChartTag shape) i).elements.length = (tagFiberListing cones tag i).elements.length) (base : FocusMarkedShapeFamily shape tag) (allowed : C → Prop)
    (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : ((focusMarkedShapeListing cones shape tag).elements.map (fun forest =>
    fixedFocusLevelRefinedMass cones frees forest.val allowed ret weight)).sum = focusShapeLabelMultiplicity cones shape * fixedFocusLevelRefinedMass cones frees base.val allowed
    ret weight := by sorry
theorem portal_target_set_count_by_sizes (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) : finiteCardinality ⟨portalTargetSetListing vertices up portals
    inside outside⟩ = (if selectionSize (subtypeListing vertices up).elements (fun v => portals v.val) ≤ inside then Binomial (selectionSize vertices.elements up - selectionSize
    (subtypeListing vertices up).elements (fun v => portals v.val)) (inside - selectionSize (subtypeListing vertices up).elements (fun v => portals v.val)) else 0) * (if
    selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => portals v.val) ≤ outside then Binomial (vertices.elements.length - selectionSize vertices.elements
    up - selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => portals v.val)) (outside - selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements
    (fun v => portals v.val)) else 0) := by sorry
theorem portal_target_set_count_underflow (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) (impossible : ¬ selectionSize (subtypeListing vertices
    up).elements (fun v => portals v.val) ≤ inside ∨ ¬ selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => portals v.val) ≤ outside) : finiteCardinality
    ⟨portalTargetSetListing vertices up portals inside outside⟩ = 0 := by sorry
theorem portal_target_set_count_overflow (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) (impossible : (subtypeListing vertices up).elements.length <
    inside ∨ (subtypeListing vertices (fun v => ¬ up v)).elements.length < outside) : finiteCardinality ⟨portalTargetSetListing vertices up portals inside outside⟩ = 0 := by sorry
theorem portal_filtered_focus_refined_weighted_count (cones : FiniteListing C) (frees : FiniteListing F) (up allowed : C → Prop) (inside outside : Nat) (base : PortalTargetSet
    cones up (fun c => ¬ allowed c) inside outside) (shape : RootedFocusForest C) (tags : ∀ c, focusChartTag shape c = portalTargetTag up base.val c) (ret : Option F) (weight :
    LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : ((portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside).elements.map (fun targeted =>
    ((focusMarkedShapeListing cones shape (portalTargetTag up targeted.val)).elements.map (fun forest => fixedFocusLevelRefinedMass cones frees forest.val allowed ret
    weight)).sum)).sum = finiteCardinality ⟨portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside⟩ * focusShapeLabelMultiplicity cones shape *
    fixedFocusLevelRefinedMass cones frees shape allowed ret weight := by sorry
end PublicationFocusOrbits

/-! Exact layer-regime cancellation on graph-defined prefix populations. -/
section PublicationLayerSieve
universe q
variable {C : Type u} {F : Type w} {Index : Type q}
open Classical
structure LayerIncomingBits (F : Type w) where
  direct : Bool
  freeSources : F → Prop
structure LayerIncomingProfile (C : Type u) (F : Type w) where
  forced : C → Prop
  previousCones : C → Prop
  previousFrees : F → Prop
  eligibleFrees : F → Prop
  first : Bool
def layerIncomingNeighborhood (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    Option (Sum C F) → Prop
  | none => bits.direct = true
  | some (.inl c) => profile.forced c
  | some (.inr f) => bits.freeSources f
def LayerForcedPrevious (profile : LayerIncomingProfile C F) : Prop :=
  ∃ c, profile.forced c ∧ profile.previousCones c
def LayerChosenPrevious (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∃ f, bits.freeSources f ∧ profile.previousFrees f
def LayerSingletonForced (profile : LayerIncomingProfile C F) : Prop :=
  ∃ c, profile.forced c ∧ ∀ a, profile.forced a → a = c
def LayerOnlyConeIncoming (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∃ c, layerIncomingNeighborhood profile bits (some (.inl c)) ∧
    ∀ source, layerIncomingNeighborhood profile bits source → source = some (.inl c)
def LayerOnlyRootIncoming (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  bits.direct = true ∧ (∀ c, ¬ profile.forced c) ∧ ∀ f, ¬ bits.freeSources f
def LayerColumnEligible (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∀ f, bits.freeSources f → profile.eligibleFrees f
def LayerColumnGood (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  if profile.first then LayerOnlyRootIncoming profile bits else
    (LayerForcedPrevious profile ∨ LayerChosenPrevious profile bits) ∧ ¬ LayerOnlyConeIncoming profile bits
inductive LayerIncomingRegime where
  | first
  | unconstrained (direct : Bool)
  | pinned (direct : Bool)
  | singleton
  deriving DecidableEq
theorem publication_finite_layerIncomingRegimeListing : Nonempty (FiniteListing (LayerIncomingRegime)) := by sorry
noncomputable def layerIncomingRegimeListing  : FiniteListing (LayerIncomingRegime) := Classical.choice (publication_finite_layerIncomingRegimeListing )
theorem publication_complete_layerIncomingRegimeListing : (layerIncomingRegimeListing ).elements.Nodup ∧ ∀ a, a ∈ (layerIncomingRegimeListing ).elements := by sorry
def layerIncomingRegimeSign : LayerIncomingRegime → Int
  | .first => 1
  | .unconstrained _ => 1
  | .pinned _ => -1
  | .singleton => -1
def LayerIncomingRegimeEnabled (profile : LayerIncomingProfile C F) : LayerIncomingRegime → Prop
  | .first => profile.first = true
  | .unconstrained _ => profile.first = false
  | .pinned _ => profile.first = false ∧ ¬ LayerForcedPrevious profile
  | .singleton => profile.first = false ∧ LayerForcedPrevious profile ∧ LayerSingletonForced profile
def LayerIncomingRegimeMatches (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    LayerIncomingRegime → Prop
  | .first => LayerOnlyRootIncoming profile bits
  | .unconstrained direct => bits.direct = direct
  | .pinned direct => bits.direct = direct ∧ ∀ f, profile.previousFrees f → ¬ bits.freeSources f
  | .singleton => bits.direct = false ∧ ∀ f, ¬ bits.freeSources f
noncomputable def layerIncomingRegimeWeight (profile : LayerIncomingProfile C F)
    (bits : LayerIncomingBits F) (regime : LayerIncomingRegime) : Int :=
  if LayerIncomingRegimeEnabled profile regime ∧ LayerIncomingRegimeMatches profile bits regime
  then layerIncomingRegimeSign regime else 0
abbrev LayerEligibleColumn (profile : LayerIncomingProfile C F) :=
  {bits : LayerIncomingBits F // LayerColumnEligible profile bits}
abbrev LayerIncomingConfiguration (profiles : Index → LayerIncomingProfile C F) :=
  ∀ v, LayerEligibleColumn (profiles v)
def LayerConfigurationGood (profiles : Index → LayerIncomingProfile C F)
    (config : LayerIncomingConfiguration profiles) : Prop := ∀ v, LayerColumnGood (profiles v) (config v).val
def LayerRegimeConfigurationCompatible (profiles : Index → LayerIncomingProfile C F)
    (regimes : Index → LayerIncomingRegime) (config : LayerIncomingConfiguration profiles) : Prop :=
  ∀ v, LayerIncomingRegimeEnabled (profiles v) (regimes v) ∧
    LayerIncomingRegimeMatches (profiles v) (config v).val (regimes v)
def layerRegimeAssignmentSign (vertices : FiniteListing Index) (regimes : Index → LayerIncomingRegime) : Int :=
  (vertices.elements.map (fun v => layerIncomingRegimeSign (regimes v))).prod
def LayerRegimeAssignmentEnabled (profiles : Index → LayerIncomingProfile C F)
    (regimes : Index → LayerIncomingRegime) : Prop :=
  ∀ v, LayerIncomingRegimeEnabled (profiles v) (regimes v)
theorem publication_finite_layerEnabledRegimeAssignmentListing (vertices : FiniteListing Index) (profiles : Index → LayerIncomingProfile C F) : Nonempty (FiniteListing ({regimes :
    Index → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes})) := by sorry
noncomputable def layerEnabledRegimeAssignmentListing (vertices : FiniteListing Index) (profiles : Index → LayerIncomingProfile C F) : FiniteListing ({regimes : Index → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes}) := Classical.choice (publication_finite_layerEnabledRegimeAssignmentListing vertices profiles)
theorem publication_complete_layerEnabledRegimeAssignmentListing (vertices : FiniteListing Index) (profiles : Index → LayerIncomingProfile C F) :
    (layerEnabledRegimeAssignmentListing vertices profiles).elements.Nodup ∧ ∀ a, a ∈ (layerEnabledRegimeAssignmentListing vertices profiles).elements := by sorry
theorem publication_finite_layerRegimeConfigurationListing (vertices : FiniteListing Index) (frees : FiniteListing F) (profiles : Index → LayerIncomingProfile C F) (regimes : Index
    → LayerIncomingRegime) : Nonempty (FiniteListing ({config : LayerIncomingConfiguration profiles // LayerRegimeConfigurationCompatible profiles regimes config})) := by sorry
noncomputable def layerRegimeConfigurationListing (vertices : FiniteListing Index) (frees : FiniteListing F) (profiles : Index → LayerIncomingProfile C F) (regimes : Index → LayerIncomingRegime) : FiniteListing ({config : LayerIncomingConfiguration profiles // LayerRegimeConfigurationCompatible profiles regimes config}) := Classical.choice (publication_finite_layerRegimeConfigurationListing vertices frees profiles regimes)
theorem publication_complete_layerRegimeConfigurationListing (vertices : FiniteListing Index) (frees : FiniteListing F) (profiles : Index → LayerIncomingProfile C F) (regimes :
    Index → LayerIncomingRegime) : (layerRegimeConfigurationListing vertices frees profiles regimes).elements.Nodup ∧ ∀ a, a ∈ (layerRegimeConfigurationListing vertices frees
    profiles regimes).elements := by sorry
theorem publication_finite_layerGoodConfigurationListing (vertices : FiniteListing Index) (frees : FiniteListing F) (profiles : Index → LayerIncomingProfile C F) : Nonempty
    (FiniteListing ({config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config})) := by sorry
noncomputable def layerGoodConfigurationListing (vertices : FiniteListing Index) (frees : FiniteListing F) (profiles : Index → LayerIncomingProfile C F) : FiniteListing ({config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config}) := Classical.choice (publication_finite_layerGoodConfigurationListing vertices frees profiles)
theorem publication_complete_layerGoodConfigurationListing (vertices : FiniteListing Index) (frees : FiniteListing F) (profiles : Index → LayerIncomingProfile C F) :
    (layerGoodConfigurationListing vertices frees profiles).elements.Nodup ∧ ∀ a, a ∈ (layerGoodConfigurationListing vertices frees profiles).elements := by sorry
structure LayerOptionalEdges (F : Type w) (Index : Type q) where
  freeEdges : F → Index → Prop
  direct : Index → Bool
def LayerOptionalEdgesEligible (profiles : Index → LayerIncomingProfile C F)
    (data : LayerOptionalEdges F Index) : Prop :=
  ∀ f v, data.freeEdges f v → (profiles v).eligibleFrees f
abbrev LayerEligibleOptionalEdges (profiles : Index → LayerIncomingProfile C F) :=
  {data : LayerOptionalEdges F Index // LayerOptionalEdgesEligible profiles data}
def layerIncomingOptionalEdgeLabels (profiles : Index → LayerIncomingProfile C F) :
    LabelIso (LayerIncomingConfiguration profiles) (LayerEligibleOptionalEdges profiles) where
  forward := fun config => ⟨⟨fun f v => (config v).val.freeSources f, fun v => (config v).val.direct⟩,
    fun f v edge => (config v).property f edge⟩
  backward := fun data v => ⟨⟨data.val.direct v, fun f => data.val.freeEdges f v⟩,
    fun f edge => data.property f v edge⟩
  left_inverse := fun _ => funext (fun _ => Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext rfl
structure LayerPrefixPlan (C : Type u) (F : Type w) where
  focus : C → Option C
  acyclic : Acyclic (fun a b => focus a = some b)
  position : Sum C F → Nat
  depth : Nat
  bounded : ∀ v, position v ≤ depth
  ret : Option F
  focusEarlier : ∀ a c, focus a = some c → 0 < position (.inl c) →
    0 < position (.inl a) ∧ position (.inl a) < position (.inl c)
abbrev LayerPlacedNode (plan : LayerPrefixPlan C F) := {v : Sum C F // 0 < plan.position v}
theorem publication_finite_layerPlacedNodeListing (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) : Nonempty (FiniteListing (LayerPlacedNode plan))
    := by sorry
noncomputable def layerPlacedNodeListing (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) : FiniteListing (LayerPlacedNode plan) := Classical.choice (publication_finite_layerPlacedNodeListing cones frees plan)
theorem publication_complete_layerPlacedNodeListing (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) : (layerPlacedNodeListing cones frees
    plan).elements.Nodup ∧ ∀ a, a ∈ (layerPlacedNodeListing cones frees plan).elements := by sorry
def layerPrefixForced (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan) (c : C) : Prop :=
  match target.val with
  | .inl t => plan.focus c = some t
  | .inr _ => False
noncomputable def layerPrefixProfile (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan) :
    LayerIncomingProfile C F where
  forced := layerPrefixForced plan target
  previousCones := fun c => 0 < plan.position (.inl c) ∧
    plan.position (.inl c) + 1 = plan.position target.val
  previousFrees := fun f => 0 < plan.position (.inr f) ∧
    plan.position (.inr f) + 1 = plan.position target.val
  eligibleFrees := fun f => 0 < plan.position (.inr f) ∧
    plan.position (.inr f) < plan.position target.val ∧ plan.ret ≠ some f
  first := decide (plan.position target.val = 1)
def layerPrefixGraphFromOptional (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) :
    Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop
  | _, none => False
  | none, some target => data.val.direct target = true
  | some source, some target => match source.val with
    | .inl c => layerPrefixForced plan target c
    | .inr f => data.val.freeEdges f target
def LayerPrefixGraphSpec (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) : Prop :=
  (∀ source, ¬ E source none) ∧
    ∀ source target : LayerPlacedNode plan, match source.val with
    | .inl c => E (some source) (some target) ↔ layerPrefixForced plan target c
    | .inr f => E (some source) (some target) → (layerPrefixProfile plan target).eligibleFrees f
abbrev LayerPrefixGraphFamily (plan : LayerPrefixPlan C F) :=
  {E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop // LayerPrefixGraphSpec plan E}
def LayerPrefixOnlyRoot (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∀ source, E source (some target) ↔ source = none
def LayerPrefixHasPrevious (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∃ source : LayerPlacedNode plan,
    plan.position source.val + 1 = plan.position target.val ∧ E (some source) (some target)
def LayerPrefixOnlyCone (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∃ c, ∃ active : 0 < plan.position (.inl c),
    E (some ⟨.inl c, active⟩) (some target) ∧
      ∀ source, E source (some target) → source = some ⟨.inl c, active⟩
def LayerPrefixGraphGood (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) : Prop :=
  ∀ target, if plan.position target.val = 1 then LayerPrefixOnlyRoot plan E target else
    LayerPrefixHasPrevious plan E target ∧ ¬ LayerPrefixOnlyCone plan E target
theorem publication_finite_layerGoodPrefixGraphListing (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) : Nonempty (FiniteListing ({graph :
    LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val})) := by sorry
noncomputable def layerGoodPrefixGraphListing (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) : FiniteListing ({graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val}) := Classical.choice (publication_finite_layerGoodPrefixGraphListing cones frees plan)
theorem publication_complete_layerGoodPrefixGraphListing (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) : (layerGoodPrefixGraphListing cones frees
    plan).elements.Nodup ∧ ∀ a, a ∈ (layerGoodPrefixGraphListing cones frees plan).elements := by sorry
theorem publication_layer_optional_forward (profiles : Index → LayerIncomingProfile C F) (config : LayerIncomingConfiguration profiles) : ((layerIncomingOptionalEdgeLabels
    profiles).forward config).val.freeEdges = (fun f i => (config i).val.freeSources f) ∧ ((layerIncomingOptionalEdgeLabels profiles).forward config).val.direct = (fun i => (config
    i).val.direct) := by sorry
theorem publication_layer_optional_backward (profiles : Index → LayerIncomingProfile C F) (data : LayerEligibleOptionalEdges profiles) (i : Index) :
    ((layerIncomingOptionalEdgeLabels profiles).backward data i).val.direct = data.val.direct i ∧ ((layerIncomingOptionalEdgeLabels profiles).backward data i).val.freeSources =
    (fun f => data.val.freeEdges f i) := by sorry
theorem publication_layer_prefix_profile (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan) : layerPrefixProfile plan target = LayerIncomingProfile.mk (layerPrefixForced
    plan target) (fun c => 0 < plan.position (.inl c) ∧ plan.position (.inl c)+1 = plan.position target.val) (fun f => 0 < plan.position (.inr f) ∧ plan.position (.inr f)+1 =
    plan.position target.val) (fun f => 0 < plan.position (.inr f) ∧ plan.position (.inr f) < plan.position target.val ∧ plan.ret ≠ some f) (decide (plan.position target.val = 1))
    := by sorry
theorem publication_prefix_forced_cone (plan : LayerPrefixPlan C F) (c a : C) (active : 0 < plan.position (.inl c)) : layerPrefixForced plan ⟨.inl c,active⟩ a ↔ plan.focus a = some
    c := by sorry
theorem publication_prefix_forced_free (plan : LayerPrefixPlan C F) (f : F) (a : C) (active : 0 < plan.position (.inr f)) : layerPrefixForced plan ⟨.inr f,active⟩ a ↔ False := by
    sorry
theorem publication_prefix_graph_no_root (plan : LayerPrefixPlan C F) (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) (source : Option (LayerPlacedNode plan)) :
    layerPrefixGraphFromOptional plan data source none ↔ False := by sorry
theorem publication_prefix_graph_root (plan : LayerPrefixPlan C F) (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) (target : LayerPlacedNode plan) :
    layerPrefixGraphFromOptional plan data none (some target) ↔ data.val.direct target = true := by sorry
theorem publication_prefix_graph_cone (plan : LayerPrefixPlan C F) (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) (c : C) (active : 0 < plan.position (.inl c))
    (target : LayerPlacedNode plan) : layerPrefixGraphFromOptional plan data (some ⟨.inl c,active⟩) (some target) ↔ layerPrefixForced plan target c := by sorry
theorem publication_prefix_graph_free (plan : LayerPrefixPlan C F) (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) (f : F) (active : 0 < plan.position (.inr f))
    (target : LayerPlacedNode plan) : layerPrefixGraphFromOptional plan data (some ⟨.inr f,active⟩) (some target) ↔ data.val.freeEdges f target := by sorry
theorem publication_prefix_graph_spec (plan : LayerPrefixPlan C F) (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) : LayerPrefixGraphSpec plan E ↔ (∀
    source, ¬ E source none) ∧ (∀ c (active : 0 < plan.position (.inl c)) target, E (some ⟨.inl c,active⟩) (some target) ↔ layerPrefixForced plan target c) ∧ (∀ f (active : 0 <
    plan.position (.inr f)) target, E (some ⟨.inr f,active⟩) (some target) → (layerPrefixProfile plan target).eligibleFrees f) := by sorry
theorem layer_only_cone_incoming_iff (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : LayerOnlyConeIncoming profile bits ↔ LayerSingletonForced profile ∧
    bits.direct = false ∧ ∀ f, ¬ bits.freeSources f := by sorry
theorem layer_incoming_regime_indicator (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : (layerIncomingRegimeListing.elements.map (layerIncomingRegimeWeight
    profile bits)).sum = if LayerColumnGood profile bits then (1 : Int) else 0 := by sorry
theorem layer_enabled_regime_weighted_sieve (vertices : FiniteListing Index) (frees : FiniteListing F) (profiles : Index → LayerIncomingProfile C F) (weight :
    LayerIncomingConfiguration profiles → Int) : ((layerEnabledRegimeAssignmentListing vertices profiles).elements.map (fun regimes => layerRegimeAssignmentSign vertices
    regimes.val * ((layerRegimeConfigurationListing vertices frees profiles regimes.val).elements.map (fun config => weight config.val)).sum)).sum = ((layerGoodConfigurationListing
    vertices frees profiles).elements.map (fun config => weight config.val)).sum := by sorry
theorem layer_prefix_enabled_regime_weighted_sieve (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (weight : (Option (LayerPlacedNode plan) →
    Option (LayerPlacedNode plan) → Prop) → Int) : ((layerEnabledRegimeAssignmentListing (layerPlacedNodeListing cones frees plan) (layerPrefixProfile plan)).elements.map (fun
    regimes => layerRegimeAssignmentSign (layerPlacedNodeListing cones frees plan) regimes.val * ((layerRegimeConfigurationListing (layerPlacedNodeListing cones frees plan) frees
    (layerPrefixProfile plan) regimes.val).elements.map (fun config => weight (layerPrefixGraphFromOptional plan ((layerIncomingOptionalEdgeLabels (layerPrefixProfile
    plan)).forward config.val)))).sum)).sum = ((layerGoodPrefixGraphListing cones frees plan).elements.map (fun graph => weight graph.val.val)).sum := by sorry
end PublicationLayerSieve

/-! Actual SCC orbit transfer and literal iterated return automorphisms. -/
section PublicationOrbitStructure
variable {W : Type w}
def GraphIso.labels {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) : LabelIso V W where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
def PermutationStep (permutation : LabelIso V V) (a b : V) : Prop :=
  b = permutation.forward a ∨ a = permutation.forward b
def SamePermutationOrbit (permutation : LabelIso V V) (a b : V) : Prop :=
  Reach (PermutationStep permutation) a b
def permutationOrbitSetoid (permutation : LabelIso V V) : Setoid V where
  r := SamePermutationOrbit permutation
  iseqv := by sorry
def PermutationOrbit (permutation : LabelIso V V) := Quotient (permutationOrbitSetoid permutation)
def permutationOrbitOf (permutation : LabelIso V V) (v : V) : PermutationOrbit permutation :=
  Quotient.mk (permutationOrbitSetoid permutation) v
def PermutationOrbitRelation (E : V → V → Prop) (permutation : LabelIso V V)
    (C D : PermutationOrbit permutation) : Prop :=
  ∃ a b, permutationOrbitOf permutation a = C ∧ permutationOrbitOf permutation b = D ∧ E a b
def publicationIterate (f : V → V) : Nat → V → V
  | 0, x => x
  | n+1, x => f (publicationIterate f n x)
def publicationCanonicalRegionOwners (E : V → V → Prop) (root : V) (owner : V → V) : Prop :=
  owner root = root ∧
  (∀ v, componentOf E (owner v) = componentOf E v) ∧
  (∀ a b, owner a = owner b ↔ SameSCC E a b) ∧
  ∀ a b, E a b → componentOf E a ≠ componentOf E b → b = owner b
theorem publication_region_orbit_structure {root : V} (vertices : FiniteListing V) (graph : SimpleCoreFamily (RootedReducible root)) : ∃ owner : V → V,
    publicationCanonicalRegionOwners graph.val root owner ∧ ∀ iso : GraphIso graph.val graph.val, iso.forward root = root → (∀ v, iso.forward (owner v) = owner (iso.forward v)) ∧ ∃
    action : GraphIso (Condensation graph.val) (Condensation graph.val), (∀ v, action.forward (componentOf graph.val v) = componentOf graph.val (iso.forward v)) ∧ (∀ a b,
    componentOf graph.val a ≠ componentOf graph.val b → SamePermutationOrbit action.labels (componentOf graph.val a) (componentOf graph.val b) → ¬ graph.val a b) ∧ (Acyclic
    (PermutationOrbitRelation (Condensation graph.val) action.labels) ↔ Acyclic (Condensation graph.val)) ∧ (∀ region, Reach (PermutationOrbitRelation (Condensation graph.val)
    action.labels) (permutationOrbitOf action.labels (componentOf graph.val root)) (permutationOrbitOf action.labels region) ↔ Reach (Condensation graph.val) (componentOf graph.val
    root) region) ∧ ∀ n t, SameSCC graph.val t (publicationIterate iso.forward n t) → (∀ x, SameSCC graph.val t x → SameSCC graph.val t (publicationIterate iso.forward n x)) ∧ (∀ x
    y, SameSCC graph.val t x → SameSCC graph.val t y → (graph.val x y ↔ graph.val (publicationIterate iso.forward n x) (publicationIterate iso.forward n y))) ∧ (∀ y, SameSCC
    graph.val t y → ∃ x, SameSCC graph.val t x ∧ publicationIterate iso.forward n x = y) ∧ publicationIterate iso.forward n (owner t) = owner t := by sorry
theorem publication_permutation_orbit_relation (permutation : LabelIso V V) (a b : V) : (permutationOrbitSetoid permutation).r a b ↔ SamePermutationOrbit permutation a b := by
    sorry
theorem publication_iteration_zero (f : V → V) (x : V) : publicationIterate f 0 x = x := by sorry
theorem publication_iteration_succ (f : V → V) (n : Nat) (x : V) : publicationIterate f (n+1) x = f (publicationIterate f n x) := by sorry
end PublicationOrbitStructure
/-! The phase exponent counts partitions of actual vertices, not phase codes.
The anchor removes rotation of region positions, not an extra graph object. -/
section PublicationOrbitCounts
variable {W : Type w} {I : Type u}
def LabelIso.power (permutation : LabelIso V V) : Nat → LabelIso V V := by sorry
theorem publication_label_power_zero (permutation : LabelIso V V) (v : V) : (permutation.power 0).forward v = v := by sorry
theorem publication_label_power_succ (permutation : LabelIso V V) (n : Nat) (v : V) : (permutation.power (n+1)).forward v = permutation.forward ((permutation.power n).forward v) :=
    by sorry
abbrev CyclicAtlasVertex (sizes : I → Nat) := Sigma (fun i => Fin (sizes i))
def cyclicPermutation (size : Nat) (positive : 0 < size) : LabelIso (Fin size) (Fin size) := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  exact {
    forward := fun v => v + 1
    backward := fun v => v - 1
    left_inverse := by sorry
    right_inverse := by sorry }

theorem cyclic_permutation_value (size : Nat) (positive : 0 < size) (v : Fin size) : ((cyclicPermutation size positive).forward v).val = (v.val + 1) % size := by sorry
def cyclicAtlasPermutation (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex sizes) where
  forward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).forward v.snd⟩
  backward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).backward v.snd⟩
  left_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).left_inverse j)
  right_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).right_inverse j)
def cyclicAtlasOrigin (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (i : I) : CyclicAtlasVertex sizes :=
  ⟨i, ⟨0, positive i⟩⟩
structure PermutationCycleAtlas {I : Type u} {W : Type w} (permutation : LabelIso W W) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) where
  labels : LabelIso W (CyclicAtlasVertex sizes)
  commutes : ∀ v, labels.forward (permutation.forward v) =
    (cyclicAtlasPermutation sizes positive).forward (labels.forward v)
theorem publication_atlas_forward (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (v : CyclicAtlasVertex sizes) : (cyclicAtlasPermutation sizes positive).forward v = ⟨v.fst,
    (cyclicPermutation (sizes v.fst) (positive v.fst)).forward v.snd⟩ := by sorry
def orbitCycleSizes {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) : Fin (slots + 1) → Nat :=
  fun i => (length + 1) * (sizes i + 1)
theorem orbit_cycle_sizes_positive {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) (i : Fin (slots + 1)) : 0 < orbitCycleSizes length sizes i := by sorry
abbrev OrbitCycleVertex {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (orbitCycleSizes length sizes)
def orbitCycleOrigin {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) (i : Fin (slots + 1)) :
    OrbitCycleVertex length sizes :=
  cyclicAtlasOrigin (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes) i
abbrev ReturnCycleVertex {slots : Nat} (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (fun i => sizes i + 1)
def returnCyclePermutation {slots : Nat} (sizes : Fin (slots + 1) → Nat) :
    LabelIso (ReturnCycleVertex sizes) (ReturnCycleVertex sizes) :=
  cyclicAtlasPermutation (fun i => sizes i + 1) (fun i => Nat.zero_lt_succ (sizes i))
def PointedRegion (V : Type u) := Sigma (fun h : V => StrongRootedGraph V h)
noncomputable def transportPointedRegion (labels : LabelIso V W) (target : FiniteListing W)
    (region : PointedRegion V) : PointedRegion W := by sorry
theorem publication_pointed_transport (labels : LabelIso V W) (target : FiniteListing W) (region : PointedRegion V) : (transportPointedRegion labels target region).fst =
    labels.forward region.fst ∧ (∀ a b, (transportPointedRegion labels target region).snd.val a b ↔ region.snd.val (labels.backward a) (labels.backward b)) := by sorry
abbrev OrbitRegionAssignment (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  {position : V → Fin (length + 1) //
    (∀ v, position (permutation.forward v) = position v + 1) ∧ position anchor = 0}
abbrev OrbitAssignedRegion {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (k : Fin (length + 1)) :=
  {v : V // assignment.val v = k}
def orbitAssignedStep {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (k : Fin (length+1)) :
    LabelIso (OrbitAssignedRegion assignment k) (OrbitAssignedRegion assignment (k+1)) := by sorry
theorem publication_assigned_step {permutation : LabelIso V V} {length : Nat} {anchor : V} (assignment : OrbitRegionAssignment permutation length anchor) (k : Fin (length+1)) (v :
    OrbitAssignedRegion assignment k) : ((orbitAssignedStep assignment k).forward v).val = permutation.forward v.val := by sorry
theorem publication_finite_orbitAssignedRegionListing (vertices : FiniteListing V) {permutation : LabelIso V V} {length : Nat} {anchor : V} (assignment : OrbitRegionAssignment
    permutation length anchor) (k : Fin (length+1)) : Nonempty (FiniteListing (OrbitAssignedRegion assignment k)) := by sorry
noncomputable def orbitAssignedRegionListing (vertices : FiniteListing V) {permutation : LabelIso V V} {length : Nat} {anchor : V} (assignment : OrbitRegionAssignment permutation length anchor) (k : Fin (length+1)) : FiniteListing (OrbitAssignedRegion assignment k) := Classical.choice (publication_finite_orbitAssignedRegionListing vertices assignment k)
theorem publication_complete_orbitAssignedRegionListing (vertices : FiniteListing V) {permutation : LabelIso V V} {length : Nat} {anchor : V} (assignment : OrbitRegionAssignment
    permutation length anchor) (k : Fin (length+1)) : (orbitAssignedRegionListing vertices assignment k).elements.Nodup ∧ ∀ a, a ∈ (orbitAssignedRegionListing vertices assignment
    k).elements := by sorry
abbrev EquivariantOrbitRegionFamily (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) :=
  {regions : (k : Fin (length + 1)) → PointedRegion (OrbitAssignedRegion assignment k) //
    ∀ k, transportPointedRegion (orbitAssignedStep assignment k)
      (orbitAssignedRegionListing vertices assignment (k + 1)) (regions k) = regions (k + 1)}
abbrev SingleOrbitPartition (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  {partition : Setoid V //
    (∀ a b, partition.r a b ↔ partition.r (permutation.forward a) (permutation.forward b)) ∧
    (∀ v, ∃ k : Fin (length + 1), partition.r ((permutation.power k.val).forward anchor) v) ∧
    (∀ k j : Fin (length + 1), partition.r ((permutation.power k.val).forward anchor)
      ((permutation.power j.val).forward anchor) → k = j) ∧
    partition.r ((permutation.power (length + 1)).forward anchor) anchor}
noncomputable def singleOrbitPartitionAssignment {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) : OrbitRegionAssignment permutation length anchor := by sorry
theorem publication_partition_assignment {permutation : LabelIso V V} {length : Nat} {anchor : V} (partition : SingleOrbitPartition permutation length anchor) (v : V) :
    partition.val.r ((permutation.power ((singleOrbitPartitionAssignment partition).val v).val).forward anchor) v := by sorry
def UnlabeledOrbitRegionConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  Sigma (fun partition : SingleOrbitPartition permutation length anchor =>
    EquivariantOrbitRegionFamily vertices (singleOrbitPartitionAssignment partition))
theorem publication_orbit_configuration_type (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (anchor : V) : UnlabeledOrbitRegionConfiguration vertices
    permutation length anchor = Sigma (fun partition : SingleOrbitPartition permutation length anchor => EquivariantOrbitRegionFamily vertices (singleOrbitPartitionAssignment
    partition)) := by sorry
def PermutationInvariant (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b ↔ E (permutation.forward a) (permutation.forward b)
def EquivariantStrongRootedGraph (permutation : LabelIso V V) (h : V) :=
  {graph : StrongRootedGraph V h // PermutationInvariant permutation graph.val}
def PermutationFixedPoint (permutation : LabelIso V V) := {v : V // permutation.forward v = v}
def PointedEquivariantRegion (permutation : LabelIso V V) :=
  Sigma (fun h : PermutationFixedPoint permutation => EquivariantStrongRootedGraph permutation h.val)
theorem publication_finite_equivariantStrongRootedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V) (h : V) : Nonempty (FiniteListing
    (EquivariantStrongRootedGraph permutation h)) := by sorry
noncomputable def equivariantStrongRootedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V) (h : V) : FiniteListing (EquivariantStrongRootedGraph permutation h) := Classical.choice (publication_finite_equivariantStrongRootedGraphListing vertices permutation h)
theorem publication_complete_equivariantStrongRootedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V) (h : V) : (equivariantStrongRootedGraphListing vertices
    permutation h).elements.Nodup ∧ ∀ a, a ∈ (equivariantStrongRootedGraphListing vertices permutation h).elements := by sorry
theorem publication_finite_pointedEquivariantRegionListing (vertices : FiniteListing V) (permutation : LabelIso V V) : Nonempty (FiniteListing (PointedEquivariantRegion
    permutation)) := by sorry
noncomputable def pointedEquivariantRegionListing (vertices : FiniteListing V) (permutation : LabelIso V V) : FiniteListing (PointedEquivariantRegion permutation) := Classical.choice (publication_finite_pointedEquivariantRegionListing vertices permutation)
theorem publication_complete_pointedEquivariantRegionListing (vertices : FiniteListing V) (permutation : LabelIso V V) : (pointedEquivariantRegionListing vertices
    permutation).elements.Nodup ∧ ∀ a, a ∈ (pointedEquivariantRegionListing vertices permutation).elements := by sorry
theorem publication_finite_returnCycleVertexListing {slots : Nat} (sizes : Fin (slots+1) → Nat) : Nonempty (FiniteListing (ReturnCycleVertex sizes)) := by sorry
noncomputable def returnCycleVertexListing {slots : Nat} (sizes : Fin (slots+1) → Nat) : FiniteListing (ReturnCycleVertex sizes) := Classical.choice (publication_finite_returnCycleVertexListing sizes)
theorem publication_complete_returnCycleVertexListing {slots : Nat} (sizes : Fin (slots+1) → Nat) : (returnCycleVertexListing sizes).elements.Nodup ∧ ∀ a, a ∈
    (returnCycleVertexListing sizes).elements := by sorry
abbrev ReturnFixedCycle {slots : Nat} (sizes : Fin (slots + 1) → Nat) := {i : Fin (slots + 1) // sizes i = 0}
theorem publication_finite_returnFixedCycleListing {slots : Nat} (sizes : Fin (slots+1) → Nat) : Nonempty (FiniteListing (ReturnFixedCycle sizes)) := by sorry
noncomputable def returnFixedCycleListing {slots : Nat} (sizes : Fin (slots+1) → Nat) : FiniteListing (ReturnFixedCycle sizes) := Classical.choice (publication_finite_returnFixedCycleListing sizes)
theorem publication_complete_returnFixedCycleListing {slots : Nat} (sizes : Fin (slots+1) → Nat) : (returnFixedCycleListing sizes).elements.Nodup ∧ ∀ a, a ∈
    (returnFixedCycleListing sizes).elements := by sorry
theorem publication_finite_singleOrbitPartitionListing {slots : Nat} (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat) (atlas : PermutationCycleAtlas
    permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : Nonempty (FiniteListing (SingleOrbitPartition permutation length (atlas.labels.backward
    (orbitCycleOrigin length sizes 0)))) := by sorry
noncomputable def singleOrbitPartitionListing {slots : Nat} (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat) (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : FiniteListing (SingleOrbitPartition permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))) := Classical.choice (publication_finite_singleOrbitPartitionListing permutation length sizes atlas)
theorem publication_complete_singleOrbitPartitionListing {slots : Nat} (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat) (atlas : PermutationCycleAtlas
    permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : (singleOrbitPartitionListing permutation length sizes atlas).elements.Nodup ∧ ∀ a, a ∈
    (singleOrbitPartitionListing permutation length sizes atlas).elements := by sorry
theorem publication_finite_unlabeledOrbitRegionConfigurationListing {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) →
    Nat) (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : Nonempty (FiniteListing
    (UnlabeledOrbitRegionConfiguration vertices permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0)))) := by sorry
noncomputable def unlabeledOrbitRegionConfigurationListing {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat) (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : FiniteListing (UnlabeledOrbitRegionConfiguration vertices permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))) := Classical.choice (publication_finite_unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas)
theorem publication_complete_unlabeledOrbitRegionConfigurationListing {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1)
    → Nat) (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : (unlabeledOrbitRegionConfigurationListing vertices
    permutation length sizes atlas).elements.Nodup ∧ ∀ a, a ∈ (unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas).elements := by sorry
theorem single_orbit_partition_count {slots : Nat} (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat) (atlas : PermutationCycleAtlas permutation
    (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : finiteCardinality ⟨singleOrbitPartitionListing permutation length sizes atlas⟩ = (length + 1) ^
    slots := by sorry
theorem unlabeled_orbit_region_configuration_count {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat) (atlas :
    PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : finiteCardinality ⟨unlabeledOrbitRegionConfigurationListing
    vertices permutation length sizes atlas⟩ = (length + 1) ^ slots * finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes) (returnCyclePermutation
    sizes)⟩ := by sorry
theorem unlabeled_orbit_region_fixed_header_count {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat) (atlas :
    PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) (h : ReturnCycleVertex sizes) (fixed : (returnCyclePermutation
    sizes).forward h = h) : finiteCardinality ⟨unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas⟩ = (length + 1) ^ slots * (returnFixedCycleListing
    sizes).elements.length * finiteCardinality ⟨equivariantStrongRootedGraphListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes) h⟩ := by sorry
theorem return_cycle_fixed_iff {slots : Nat} (sizes : Fin (slots + 1) → Nat) (v : ReturnCycleVertex sizes) : (returnCyclePermutation sizes).forward v = v ↔ sizes v.fst = 0 := by
    sorry
theorem publication_orbit_region_no_fixed_header {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat) (atlas :
    PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) (noSingleton : ∀ i, sizes i ≠ 0) : finiteCardinality
    ⟨unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas⟩ = 0 := by sorry
def ExactPermutationPeriod (permutation : LabelIso V V) (v : V) (period : Nat) : Prop :=
  0 < period ∧ (permutation.power period).forward v = v ∧
    ∀ n, 0 < n → n < period → (permutation.power n).forward v ≠ v
theorem publication_exact_period (permutation : LabelIso V V) (v : V) (period : Nat) : ExactPermutationPeriod permutation v period ↔ 0 < period ∧ (permutation.power period).forward
    v = v ∧ ∀ n, 0 < n → n < period → (permutation.power n).forward v ≠ v := by sorry
theorem publication_return_cycle_permutation {slots : Nat} (sizes : Fin (slots+1) → Nat) : returnCyclePermutation sizes = cyclicAtlasPermutation (fun i => sizes i+1) (fun i =>
    Nat.zero_lt_succ (sizes i)) := by sorry
def orbitAssignedReturn {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) :
    LabelIso (OrbitAssignedRegion assignment 0) (OrbitAssignedRegion assignment 0) := by sorry
theorem publication_assigned_return {permutation : LabelIso V V} {length : Nat} {anchor : V} (assignment : OrbitRegionAssignment permutation length anchor) (v : OrbitAssignedRegion
    assignment 0) : ((orbitAssignedReturn assignment).forward v).val = (permutation.power (length+1)).forward v.val := by sorry
theorem orbit_return_period_lift {permutation : LabelIso V V} {length : Nat} {anchor : V} (assignment : OrbitRegionAssignment permutation length anchor) (v : OrbitAssignedRegion
    assignment 0) (period : Nat) (exactReturn : ExactPermutationPeriod (orbitAssignedReturn assignment) v period) : ExactPermutationPeriod permutation v.val ((length + 1) * period)
    := by sorry
theorem publication_orbit_return_cycle_profiles {permutation : LabelIso V V} {length : Nat} {anchor : V} (vertices : FiniteListing V) (assignment : OrbitRegionAssignment
    permutation length anchor) {sizes : I → Nat} {positive : ∀ i, 0 < sizes i} (indices : FiniteListing I) (atlas : PermutationCycleAtlas (orbitAssignedReturn assignment) sizes
    positive) : ∃ labels : LabelIso (PermutationOrbit permutation) I, (∀ v : OrbitAssignedRegion assignment 0, labels.forward (permutationOrbitOf permutation v.val) =
    (atlas.labels.forward v).fst ∧ ExactPermutationPeriod permutation v.val ((length+1)*sizes (labels.forward (permutationOrbitOf permutation v.val)))) ∧ publicationCard
    (PermutationOrbit permutation) = indices.elements.length := by sorry
end PublicationOrbitCounts

/-! Full sparse power-sum arithmetic: sums, products, exponential,
Adams, SET and substitution, then the actual eight-equation producer. -/
section PublicationVallCycleIndex
variable {I : Type u}
open Classical
abbrev ElectionRationalCycleTable := List (List Nat × Rat)
def electionRationalCycleInsert (added : List Nat × Rat) : ElectionRationalCycleTable → ElectionRationalCycleTable
  | [] => [added]
  | entry::rest => if entry.fst=added.fst then (entry.fst,entry.snd+added.snd)::rest
    else entry::electionRationalCycleInsert added rest
def electionRationalCycleAccumulate (entries initial : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  entries.foldl (fun current entry => electionRationalCycleInsert entry current) initial
def electionRationalCycleClean (bound : Nat) (table : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  table.filter (fun entry => decide (entry.snd ≠ 0 ∧ entry.fst.sum ≤ bound))
def electionRationalCycleAdd (bound : Nat) (tables : List ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound (electionRationalCycleAccumulate (tables.flatMap id) [])
def electionPowerSumAdamsKey (period : Nat) (word : List Nat) : List Nat :=
  word.map (fun length => length*period)
def electionRationalCycleAdams (bound : Nat) (table : ElectionRationalCycleTable)
    (period : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound
    ((table.filter (fun entry => decide (entry.fst.sum*period ≤ bound))).map
      (fun entry => (electionPowerSumAdamsKey period entry.fst,entry.snd)))
def electionRationalCycleOne : ElectionRationalCycleTable := [([],1)]
def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))
def electionRationalCycleMulTerms (bound : Nat) (first second : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  first.flatMap (fun p => (second.filter (fun q => decide (p.fst.sum+q.fst.sum ≤ bound))).map
    (fun q => (sortedMassList (p.fst++q.fst),p.snd*q.snd)))
def electionRationalCycleMul (bound : Nat) (first second : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound (electionRationalCycleAccumulate (electionRationalCycleMulTerms bound first second) [])
def electionRationalCyclePrefixRun (bound : Nat) (factor : Nat → ElectionRationalCycleTable)
    (initial : ElectionRationalCycleTable) (word : List Nat) : ElectionRationalCycleTable :=
  word.foldl (fun accumulator period => electionRationalCycleMul bound accumulator (factor period)) initial
def electionRationalCyclePrefixProduct (bound : Nat) (content : ElectionRationalCycleTable)
    (word : List Nat) : ElectionRationalCycleTable :=
  electionRationalCyclePrefixRun bound (fun period => electionRationalCycleAdams bound content period)
    electionRationalCycleOne word
def electionRationalCycleComposeTerms (bound : Nat) (outer inner : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  outer.flatMap (fun entry => (electionRationalCyclePrefixProduct bound inner entry.fst).map
    (fun item => (item.fst,entry.snd*item.snd)))
def electionRationalCycleCompose (bound : Nat) (outer inner : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound (electionRationalCycleAccumulate (electionRationalCycleComposeTerms bound outer inner) [])
def electionRationalCycleScale (bound : Nat) (table : ElectionRationalCycleTable) (scalar : Rat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound (table.map (fun entry => (entry.fst,scalar*entry.snd)))
def electionRationalCycleExp0Step (bound : Nat) (content : ElectionRationalCycleTable)
    (stored : ElectionRationalCycleTable × ElectionRationalCycleTable) (index : Nat) :
    ElectionRationalCycleTable × ElectionRationalCycleTable :=
  let power := electionRationalCycleMul bound stored.1 content
  (power,electionRationalCycleAdd bound [stored.2,electionRationalCycleScale bound power (mkRat 1 (Factorial (index+1)))])
def electionRationalCycleExp0State (bound : Nat) (content : ElectionRationalCycleTable) :
    Nat → ElectionRationalCycleTable × ElectionRationalCycleTable
  | 0 => (electionRationalCycleOne,electionRationalCycleOne)
  | steps+1 => electionRationalCycleExp0Step bound content (electionRationalCycleExp0State bound content steps) steps
def electionRationalCycleExp0 (bound : Nat) (content : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  (electionRationalCycleExp0State bound content bound).2
def electionRationalCycleMsetExponentState (bound : Nat) (content : ElectionRationalCycleTable) :
    Nat → ElectionRationalCycleTable
  | 0 => []
  | steps+1 => electionRationalCycleAdd bound
      [electionRationalCycleMsetExponentState bound content steps,
       electionRationalCycleScale bound (electionRationalCycleAdams bound content (steps+1)) (mkRat 1 (steps+1))]
def electionRationalCycleMset (bound : Nat) (content : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleExp0 bound (electionRationalCycleMsetExponentState bound content bound)
def electionRationalCycleX : ElectionRationalCycleTable := [([1],1)]
def electionRationalCycleConeProducer (bound : Nat) (forest : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound electionRationalCycleX (electionRationalCycleAdd bound
    [electionRationalCycleScale bound forest 2,electionRationalCycleScale bound electionRationalCycleOne (-1)])
def electionRationalCycleSignedChild (bound : Nat) (forest tree : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [electionRationalCycleScale bound forest 2,
    electionRationalCycleScale bound electionRationalCycleOne (-1),
    electionRationalCycleScale bound tree (-1)]
def electionRationalCycleTreeStep (bound : Nat) (tree : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  let forest := electionRationalCycleMset bound tree
  let cone := electionRationalCycleConeProducer bound forest
  let child := electionRationalCycleSignedChild bound forest tree
  electionRationalCycleMul bound cone child
def electionRationalCycleTreeIteration (bound : Nat) : Nat → ElectionRationalCycleTable
  | 0 => []
  | steps+1 => electionRationalCycleTreeStep bound (electionRationalCycleTreeIteration bound steps)
def electionRationalCycleFinalForest (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMset bound (electionRationalCycleTreeIteration bound (bound+1))
def electionRationalCycleFinalCone (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleConeProducer bound (electionRationalCycleFinalForest bound)
def electionRationalCycleFinalChild (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleSignedChild bound (electionRationalCycleFinalForest bound)
    (electionRationalCycleTreeIteration bound (bound+1))
def electionRationalCycleMarkedContinuation (bound : Nat) (marked : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound
    (electionRationalCycleMul bound (electionRationalCycleMul bound electionRationalCycleX marked)
      (electionRationalCycleFinalChild bound)) (electionRationalCycleFinalForest bound)
def electionRationalCycleMarkedStep (bound : Nat) (marked : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [electionRationalCycleFinalCone bound,
    electionRationalCycleScale bound (electionRationalCycleMarkedContinuation bound marked) 2]
def electionRationalCycleMarkedIteration (bound : Nat) : Nat → ElectionRationalCycleTable
  | 0 => []
  | steps+1 => electionRationalCycleMarkedStep bound (electionRationalCycleMarkedIteration bound steps)
def electionRationalCycleMarkedProduct (bound : Nat) (marked : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound (electionRationalCycleMul bound marked (electionRationalCycleFinalChild bound))
    (electionRationalCycleFinalForest bound)
def electionRationalCycleFinalMarkedProduct (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMarkedProduct bound (electionRationalCycleMarkedIteration bound (bound+1))
def electionRationalCycleFinalPhi (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [electionRationalCycleFinalForest bound,electionRationalCycleFinalMarkedProduct bound]
def electionRationalCycleSeseStep (bound : Nat) (blocks : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound electionRationalCycleX
    (electionRationalCycleCompose bound (electionRationalCycleFinalPhi bound) blocks)
def electionRationalCycleSeseIteration (bound : Nat) : Nat → ElectionRationalCycleTable
  | 0 => []
  | steps+1 => electionRationalCycleSeseStep bound (electionRationalCycleSeseIteration bound steps)
def electionRationalCycleFinalSese (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleSeseIteration bound (bound+1)
def electionRationalCycleAllValidRootedResult (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleCompose bound (electionRationalCycleFinalForest bound) (electionRationalCycleFinalSese bound)
def electionRationalCycleObservation (table : ElectionRationalCycleTable)
    (observe : List Nat → Rat) : Rat :=
  (table.map (fun entry => entry.snd*observe entry.fst)).sum
def ElectionOriginalVallCycleIndexActualEquations (bound : Nat) : Prop :=
  let T:=electionRationalCycleTreeIteration bound (bound+1)
  let F:=electionRationalCycleFinalForest bound
  let G:=electionRationalCycleFinalCone bound
  let B:=electionRationalCycleFinalChild bound
  let M:=electionRationalCycleMarkedIteration bound (bound+1)
  let Phi:=electionRationalCycleFinalPhi bound
  let C:=electionRationalCycleFinalSese bound
  let D:=electionRationalCycleAllValidRootedResult bound
  ∀ observe : List Nat→Rat,
    electionRationalCycleObservation F observe=electionRationalCycleObservation (electionRationalCycleMset bound T) observe ∧
    electionRationalCycleObservation G observe=electionRationalCycleObservation (electionRationalCycleMul bound electionRationalCycleX
      (electionRationalCycleAdd bound [electionRationalCycleScale bound F 2,electionRationalCycleScale bound electionRationalCycleOne (-1)])) observe ∧
    electionRationalCycleObservation B observe=electionRationalCycleObservation (electionRationalCycleAdd bound
      [electionRationalCycleScale bound F 2,electionRationalCycleScale bound electionRationalCycleOne (-1),electionRationalCycleScale bound T (-1)]) observe ∧
    electionRationalCycleObservation T observe=electionRationalCycleObservation (electionRationalCycleMul bound G B) observe ∧
    electionRationalCycleObservation M observe=electionRationalCycleObservation (electionRationalCycleAdd bound [G,
      electionRationalCycleScale bound (electionRationalCycleMul bound (electionRationalCycleMul bound
        (electionRationalCycleMul bound electionRationalCycleX M) B) F) 2]) observe ∧
    electionRationalCycleObservation Phi observe=electionRationalCycleObservation (electionRationalCycleAdd bound
      [F,electionRationalCycleMul bound (electionRationalCycleMul bound M B) F]) observe ∧
    electionRationalCycleObservation C observe=electionRationalCycleObservation (electionRationalCycleMul bound electionRationalCycleX
      (electionRationalCycleCompose bound Phi C)) observe ∧
    electionRationalCycleObservation D observe=electionRationalCycleObservation (electionRationalCycleCompose bound F C) observe
theorem election_original_vall_cycle_index_ENTIRE_simultaneous_EIGHT_original_source_equations_ALL_cutoffs (bound : Nat) : ElectionOriginalVallCycleIndexActualEquations bound := by
    sorry
structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0
abbrev OrbitVertexFiber (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :=
  {v : V // permutationOrbitOf permutation v = orbit}
theorem publication_finite_orbitVertexFiberListing (vertices : FiniteListing V) (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : Nonempty (FiniteListing
    (OrbitVertexFiber permutation orbit)) := by sorry
noncomputable def orbitVertexFiberListing (vertices : FiniteListing V) (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : FiniteListing (OrbitVertexFiber permutation orbit) := Classical.choice (publication_finite_orbitVertexFiberListing vertices permutation orbit)
theorem publication_complete_orbitVertexFiberListing (vertices : FiniteListing V) (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : (orbitVertexFiberListing
    vertices permutation orbit).elements.Nodup ∧ ∀ a, a ∈ (orbitVertexFiberListing vertices permutation orbit).elements := by sorry
noncomputable def PermutationOrbitLength (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : Nat :=
  finiteCardinality ⟨orbitVertexFiberListing vertices permutation orbit⟩
theorem publication_finite_permutationOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V) : Nonempty (FiniteListing (PermutationOrbit permutation)) := by sorry
noncomputable def permutationOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V) : FiniteListing (PermutationOrbit permutation) := Classical.choice (publication_finite_permutationOrbitListing vertices permutation)
theorem publication_complete_permutationOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V) : (permutationOrbitListing vertices permutation).elements.Nodup ∧ ∀
    a, a ∈ (permutationOrbitListing vertices permutation).elements := by sorry
noncomputable def PermutationOrbitInventory (vertices : FiniteListing V) (permutation : LabelIso V V) : Nat → Nat :=
  fun length => ((permutationOrbitListing vertices permutation).elements.map
    (fun orbit => if PermutationOrbitLength vertices permutation orbit = length then 1 else 0)).sum
def electionRationalCycleGet : ElectionRationalCycleTable → List Nat → Rat
  | [],_ => 0
  | entry::rest,key => if entry.fst=key then entry.snd else electionRationalCycleGet rest key
theorem publication_finite_rootSubsetGraphListing (vertices : FiniteListing V) (selected : V → Prop) : Nonempty (FiniteListing (RootSubsetGraph V selected)) := by sorry
noncomputable def rootSubsetGraphListing (vertices : FiniteListing V) (selected : V → Prop) : FiniteListing (RootSubsetGraph V selected) := Classical.choice (publication_finite_rootSubsetGraphListing vertices selected)
theorem publication_complete_rootSubsetGraphListing (vertices : FiniteListing V) (selected : V → Prop) : (rootSubsetGraphListing vertices selected).elements.Nodup ∧ ∀ a, a ∈
    (rootSubsetGraphListing vertices selected).elements := by sorry
noncomputable def actualAllValidStrongFixedNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  finiteCardinality ⟨subtypeListing (rootSubsetGraphListing vertices (fun _ => True))
    (fun graph => PermutationInvariant permutation graph.val)⟩
def protectedOptionLabels (iso : LabelIso V W) : LabelIso (Option V) (Option W) where
  forward := Option.map iso.forward
  backward := Option.map iso.backward
  left_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.left_inverse v)
  right_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.right_inverse v)
noncomputable def electionRootedAllValidFixedNumber (vertices : FiniteListing V) (permutation : LabelIso V V) : Nat :=
  actualAllValidStrongFixedNumber (optionListing vertices) (protectedOptionLabels permutation)
def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod
def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum
abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))
def numericCycleProfileIndexLength (profile : NumericCycleProfile) : NumericCycleProfileIndex profile → Nat :=
  fun index => index.fst.val
def unrestrictedCycleProfileWord (profile : NumericCycleProfile) : List Nat :=
  ((sigmaListing (finListing (profile.bound + 1))
    (fun length => finListing (profile.multiplicity length.val))).elements.map
      (numericCycleProfileIndexLength profile))
theorem election_original_vall_cycle_index_ENTIRE_normalized_D_ALL_original_physical_rooted_GRAPH_counts {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (bound : Nat) : electionRationalCycleGet
    (electionRationalCycleAllValidRootedResult bound) (unrestrictedCycleProfileWord profile)= if numericCycleProfileWeight profile≤bound then mkRat
    (electionRootedAllValidFixedNumber vertices permutation : Int) (numericCycleCentralizerFactor profile) else 0 := by sorry
def cyclePartitionWeight (size : Nat) (multiplicity : Nat → Nat) : Nat :=
  ((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val)).sum
abbrev CyclePartition (size : Nat) :=
  {multiplicity : Nat → Nat //
    multiplicity 0 = 0 ∧
      (∀ length, size < length → multiplicity length = 0) ∧
        cyclePartitionWeight size multiplicity = size}
def cyclePartitionNumericProfile (size : Nat) (partition : CyclePartition size) : NumericCycleProfile where
  bound := size
  multiplicity := partition.val
  zero := partition.property.1
  outside := partition.property.2.1
abbrev NumericCycleProfileVertex (profile : NumericCycleProfile) :=
  CyclicAtlasVertex (numericCycleProfileIndexLength profile)
theorem numeric_cycle_profile_index_positive (profile : NumericCycleProfile) (index : NumericCycleProfileIndex profile) : 0 < numericCycleProfileIndexLength profile index := by
    sorry
def numericCycleProfilePermutation (profile : NumericCycleProfile) :
    LabelIso (NumericCycleProfileVertex profile) (NumericCycleProfileVertex profile) :=
  cyclicAtlasPermutation (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
theorem publication_finite_numericCycleProfileVertexListing (profile : NumericCycleProfile) : Nonempty (FiniteListing (NumericCycleProfileVertex profile)) := by sorry
noncomputable def numericCycleProfileVertexListing (profile : NumericCycleProfile) : FiniteListing (NumericCycleProfileVertex profile) := Classical.choice (publication_finite_numericCycleProfileVertexListing profile)
theorem publication_complete_numericCycleProfileVertexListing (profile : NumericCycleProfile) : (numericCycleProfileVertexListing profile).elements.Nodup ∧ ∀ a, a ∈
    (numericCycleProfileVertexListing profile).elements := by sorry
noncomputable def electionNumericRootedAllValidFixedNumber (profile : NumericCycleProfile) : Nat :=
  electionRootedAllValidFixedNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
noncomputable def electionOriginalRootedCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionNumericRootedAllValidFixedNumber profile : Int) (numericCycleCentralizerFactor profile)
noncomputable def electionNumericAllValidStrongCount (profile : NumericCycleProfile) : Nat :=
  actualAllValidStrongFixedNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
noncomputable def electionOriginalUnrootedCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionNumericAllValidStrongCount profile : Int) (numericCycleCentralizerFactor profile)
theorem publication_finite_oeisArithmeticCyclePartitionListing (n : Nat) : Nonempty (FiniteListing (CyclePartition n)) := by sorry
noncomputable def oeisArithmeticCyclePartitionListing (n : Nat) : FiniteListing (CyclePartition n) := Classical.choice (publication_finite_oeisArithmeticCyclePartitionListing n)
theorem publication_complete_oeisArithmeticCyclePartitionListing (n : Nat) : (oeisArithmeticCyclePartitionListing n).elements.Nodup ∧ ∀ a, a ∈ (oeisArithmeticCyclePartitionListing
    n).elements := by sorry
theorem election_original_rooted_ENTIRE_fixed_point_burnside_contribution (size : Nat) : ((subtypeListing (oeisArithmeticCyclePartitionListing (size+1)) (fun partition =>
    0<partition.val 1)).elements.map (fun partition => electionOriginalUnrootedCycleCoefficient (cyclePartitionNumericProfile (size+1) partition.val))).sum =
    ((oeisArithmeticCyclePartitionListing size).elements.map (fun partition => electionOriginalRootedCycleCoefficient (cyclePartitionNumericProfile size partition)*mkRat 1
    (partition.val 1+1))).sum := by sorry
theorem publication_cycle_value_PermutationOrbitInventory (vertices : FiniteListing V) (permutation : LabelIso V V) : PermutationOrbitInventory vertices permutation = ( fun length
    => ((permutationOrbitListing vertices permutation).elements.map (fun orbit => if PermutationOrbitLength vertices permutation orbit = length then 1 else 0)).sum ) := by sorry
theorem publication_cycle_value_electionNumericAllValidStrongCount (profile : NumericCycleProfile) : electionNumericAllValidStrongCount profile = ( actualAllValidStrongFixedNumber
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) ) := by sorry
theorem publication_cycle_value_electionNumericRootedAllValidFixedNumber (profile : NumericCycleProfile) : electionNumericRootedAllValidFixedNumber profile = (
    electionRootedAllValidFixedNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) ) := by sorry
theorem publication_cycle_value_electionOriginalRootedCycleCoefficient (profile : NumericCycleProfile) : electionOriginalRootedCycleCoefficient profile = ( mkRat
    (electionNumericRootedAllValidFixedNumber profile : Int) (numericCycleCentralizerFactor profile) ) := by sorry
theorem publication_cycle_value_electionOriginalUnrootedCycleCoefficient (profile : NumericCycleProfile) : electionOriginalUnrootedCycleCoefficient profile = ( mkRat
    (electionNumericAllValidStrongCount profile : Int) (numericCycleCentralizerFactor profile) ) := by sorry
theorem publication_cycle_value_electionRootedAllValidFixedNumber (vertices : FiniteListing V) (permutation : LabelIso V V) : electionRootedAllValidFixedNumber vertices permutation
    = ( actualAllValidStrongFixedNumber (optionListing vertices) (protectedOptionLabels permutation) ) := by sorry
theorem publication_cycle_value_numericCycleProfilePermutation (profile : NumericCycleProfile) : numericCycleProfilePermutation profile = ( cyclicAtlasPermutation
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) ) := by sorry
theorem publication_cycle_electionRationalCycleExp0State_zero (bound : Nat) (content : ElectionRationalCycleTable) : electionRationalCycleExp0State bound content 0 =
    ((electionRationalCycleOne,electionRationalCycleOne)) := by sorry
theorem publication_cycle_electionRationalCycleExp0State_succ (bound : Nat) (content : ElectionRationalCycleTable) (steps : Nat) : electionRationalCycleExp0State bound content
    (steps+1) = (electionRationalCycleExp0Step bound content (electionRationalCycleExp0State bound content steps) steps) := by sorry
theorem publication_cycle_electionRationalCycleTreeIteration_zero (bound : Nat) : electionRationalCycleTreeIteration bound 0 = ([]) := by sorry
theorem publication_cycle_electionRationalCycleTreeIteration_succ (bound : Nat) (steps : Nat) : electionRationalCycleTreeIteration bound (steps+1) = (electionRationalCycleTreeStep
    bound (electionRationalCycleTreeIteration bound steps)) := by sorry
theorem publication_cycle_electionRationalCycleMarkedIteration_zero (bound : Nat) : electionRationalCycleMarkedIteration bound 0 = ([]) := by sorry
theorem publication_cycle_electionRationalCycleMarkedIteration_succ (bound : Nat) (steps : Nat) : electionRationalCycleMarkedIteration bound (steps+1) =
    (electionRationalCycleMarkedStep bound (electionRationalCycleMarkedIteration bound steps)) := by sorry
theorem publication_cycle_electionRationalCycleMsetExponentState_zero (bound : Nat) (content : ElectionRationalCycleTable) : electionRationalCycleMsetExponentState bound content 0
    = ([]) := by sorry
theorem publication_cycle_electionRationalCycleMsetExponentState_succ (bound : Nat) (content : ElectionRationalCycleTable) (steps : Nat) : electionRationalCycleMsetExponentState
    bound content (steps+1) = (electionRationalCycleAdd bound [electionRationalCycleMsetExponentState bound content steps, electionRationalCycleScale bound
    (electionRationalCycleAdams bound content (steps+1)) (mkRat 1 (steps+1))]) := by sorry
theorem publication_cycle_electionRationalCycleSeseIteration_zero (bound : Nat) : electionRationalCycleSeseIteration bound 0 = ([]) := by sorry
theorem publication_cycle_electionRationalCycleSeseIteration_succ (bound : Nat) (steps : Nat) : electionRationalCycleSeseIteration bound (steps+1) = (electionRationalCycleSeseStep
    bound (electionRationalCycleSeseIteration bound steps)) := by sorry
end PublicationVallCycleIndex

/-! Six-stage equivariant system: literal graph populations, finite
arithmetic inventory convolutions, guarded transitions, exact rank and evaluator. -/
section PublicationEquivariantSystem
set_option autoImplicit false
universe p z q c d
open Classical
section
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}
def LabelIso.sum (first : LabelIso A A) (second : LabelIso B B) : LabelIso (Sum A B) (Sum A B) where
  forward := Sum.map first.forward second.forward
  backward := Sum.map first.backward second.backward
  left_inverse := by intro v; cases v <;> simp only [Sum.map_inl, Sum.map_inr, first.left_inverse, second.left_inverse]
  right_inverse := by intro v; cases v <;> simp only [Sum.map_inl, Sum.map_inr, first.right_inverse, second.right_inverse]
end
section

inductive NumericTableRequest where
  | block (profile output : NumericCycleProfile)
  | acyclic (profile output : NumericCycleProfile)
  | reachable (pools profile output : NumericCycleProfile)
  | markedAcyclic (unmarked marked output : NumericCycleProfile)
  | markedReachable (unmarked marked output : NumericCycleProfile)
  | fixedHeader (profile : NumericCycleProfile)
end
section

def emptyInventoryCoefficientCell (output : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight output = 0 then 1 else 0
end
section

def ArithmeticPartitionVector : Nat → Type
  | 0 => Unit
  | bound + 1 => ArithmeticPartitionVector bound × Nat
end
section

def arithmeticPartitionVectorInventory : (bound : Nat) → ArithmeticPartitionVector bound → Nat → Nat
  | 0, _, _ => 0
  | bound + 1, vector, length =>
    if length = bound + 1 then vector.snd else arithmeticPartitionVectorInventory bound vector.fst length
end
section

theorem arithmetic_partition_vector_inventory_above (bound : Nat) (vector : ArithmeticPartitionVector bound) (length : Nat) (above : bound < length) :
    arithmeticPartitionVectorInventory bound vector length = 0 := by sorry
end
section

theorem arithmetic_partition_vector_inventory_zero (bound : Nat) (vector : ArithmeticPartitionVector bound) : arithmeticPartitionVectorInventory bound vector 0 = 0 := by sorry
end
section

def arithmeticPartitionNumericProfile (bound : Nat) (vector : ArithmeticPartitionVector bound) : NumericCycleProfile where
  bound := bound
  multiplicity := arithmeticPartitionVectorInventory bound vector
  zero := arithmetic_partition_vector_inventory_zero bound vector
  outside := arithmetic_partition_vector_inventory_above bound vector
end
section

def arithmeticPartitionVectors : (bound : Nat) → Nat → List (ArithmeticPartitionVector bound)
  | 0, weight => if weight = 0 then [()] else []
  | bound + 1, weight =>
    (List.range (weight + 1)).flatMap (fun count =>
      if count * (bound + 1) ≤ weight then
        (arithmeticPartitionVectors bound (weight - count * (bound + 1))).map (fun smaller => (smaller, count))
      else [])
end
section

def arithmeticNumericInventoryProfiles (bound : Nat) : List NumericCycleProfile :=
  (List.range (bound + 1)).flatMap (fun size =>
    (arithmeticPartitionVectors size size).map (arithmeticPartitionNumericProfile size))
end
section

def arithmeticProfileInventorySum (bound : Nat) (weight : NumericCycleProfile → Int) : Int :=
  ((arithmeticNumericInventoryProfiles bound).map weight).sum
end
section
variable {A : Type u} {V : Type u} {W : Type w}
def OrbitInventoryEdgeKernel (leftBound rightBound : Nat) (leftInventory rightInventory : Nat → Nat) : Nat :=
  NatPrefixSum (leftBound + 1) (fun length => NatPrefixSum (rightBound + 1) (fun other =>
    leftInventory length * (rightInventory other * Nat.gcd length other)))
end
section
variable {V : Type u}
def nonemptySourceSign (k : Nat) : Int := if k = 0 then 0 else AlternatingSign (k + 1)
end
section

def numericCycleInventoryEqual (first second : NumericCycleProfile) : Bool :=
  decide (∀ length : Fin (max first.bound second.bound + 1),
    first.multiplicity length.val = second.multiplicity length.val)
end
section

def numericCycleProfileSum (first second : NumericCycleProfile) : NumericCycleProfile where
  bound := max first.bound second.bound
  multiplicity := fun length => first.multiplicity length + second.multiplicity length
  zero := by rw [first.zero, second.zero]
  outside := by
    intro length beyond
    have firstBeyond : first.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) beyond
    have secondBeyond : second.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) beyond
    rw [first.outside length firstBeyond, second.outside length secondBeyond]
end
section

def sourceInventoryCoefficientCell (selected remainder output left right : NumericCycleProfile) : Int :=
  if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
    nonemptySourceSign (NatPrefixSum (numericCycleProfileWeight selected + 1) left.multiplicity) *
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
        selected.multiplicity right.multiplicity : Nat)
  else 0
end
section

def sourceInventoryConvolutionCell
    (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight selected) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
      (blocks selected left : Int) * (acyclic remainder right : Int) *
        sourceInventoryCoefficientCell selected remainder output left right))
end
section

def guardedSourceInventoryConvolutionCell
    (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight selected = 0 then 0 else
    sourceInventoryConvolutionCell blocks acyclic selected remainder output
end
section

abbrev NumericCycleSelectionVector (profile : NumericCycleProfile) :=
  ∀ length : Fin (profile.bound + 1), Fin (profile.multiplicity length.val + 1)
end
section

def numericCycleSelectionMultiplicity (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) : Nat :=
  if within : length ≤ profile.bound then (selected ⟨length, Nat.lt_succ_of_le within⟩).val else 0
end
section

def numericCycleRemainderProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity length := profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length
  zero := by rw [profile.zero]; exact Nat.zero_sub _
  outside length above := by rw [profile.outside length above]; exact Nat.zero_sub _
end
section

theorem numeric_cycle_selection_multiplicity_outside (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) (length : Nat) (above : profile.bound <
    length) : numericCycleSelectionMultiplicity profile selected length = 0 := by sorry
end
section

theorem numeric_cycle_selection_multiplicity_zero (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : numericCycleSelectionMultiplicity profile
    selected 0 = 0 := by sorry
end
section

def numericCycleSelectedProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := numericCycleSelectionMultiplicity profile selected
  zero := numeric_cycle_selection_multiplicity_zero profile selected
  outside := numeric_cycle_selection_multiplicity_outside profile selected
end
section

def numericCycleSelectionBinomial (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : Int :=
  ((finListing (profile.bound + 1)).elements.map (fun length =>
    (Binomial (profile.multiplicity length.val) (selected length).val : Int))).prod
end
section

def boundedDigitVectors : (width : Nat) → (bounds : Nat → Nat) →
    List (∀ index : Fin width, Fin (bounds index.val + 1))
  | 0, _ => [fun index => Fin.elim0 index]
  | width + 1, bounds =>
    (List.finRange (bounds 0 + 1)).flatMap (fun first =>
      (boundedDigitVectors width (fun index => bounds (index + 1))).map
        (fun rest => Fin.cases (motive := fun index : Fin (width + 1) => Fin (bounds index.val + 1)) first rest))
end
section

theorem bounded_digit_vectors_complete (width : Nat) (bounds : Nat → Nat) (vector : ∀ index : Fin width, Fin (bounds index.val + 1)) : vector ∈ boundedDigitVectors width bounds :=
    by sorry
end
section

theorem bounded_digit_vectors_nodup (width : Nat) (bounds : Nat → Nat) : (boundedDigitVectors width bounds).Nodup := by sorry
end
section

def boundedDigitVectorListing (width : Nat) (bounds : Nat → Nat) :
    FiniteListing (∀ index : Fin width, Fin (bounds index.val + 1)) where
  elements := boundedDigitVectors width bounds
  nodup := bounded_digit_vectors_nodup width bounds
  complete := bounded_digit_vectors_complete width bounds
end
section

def numericCycleVectorArithmeticListing (profile : NumericCycleProfile) :
    FiniteListing (NumericCycleSelectionVector profile) :=
  boundedDigitVectorListing (profile.bound + 1) profile.multiplicity
end
section

def acyclicProfileTransitionCell (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (profile output : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight profile = 0 then emptyInventoryCoefficientCell output else
    Int.toNat (((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
      numericCycleSelectionBinomial profile vector * guardedSourceInventoryConvolutionCell blocks acyclic
        (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output)).sum)
end
section

def numericCycleAnchorFromList (profile : NumericCycleProfile) :
    List (Fin (profile.bound + 1)) → Option (NumericCycleProfileIndex profile)
  | [] => none
  | length :: rest =>
    if positive : 0 < profile.multiplicity length.val then
      some ⟨length, ⟨0, positive⟩⟩
    else numericCycleAnchorFromList profile rest
end
section

def numericFirstCycleAnchor (profile : NumericCycleProfile) : Option (NumericCycleProfileIndex profile) :=
  numericCycleAnchorFromList profile (List.finRange (profile.bound + 1))
end
section
variable {I : Type u}
def numericCycleAnchorSelection (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) : NumericCycleSelectionVector profile :=
  fun index => if same : length = index.val then
    ⟨1, by
      have counts := congrArg profile.multiplicity same
      rw [← counts]
      omega⟩
  else ⟨0, Nat.zero_lt_succ _⟩
end
section
variable {I : Type u}
def numericCycleAnchorRemainder (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) : NumericCycleProfile :=
  numericCycleRemainderProfile profile (numericCycleAnchorSelection profile length present)
end
section

theorem numeric_anchor_index_cycle_present (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile) : 0 < profile.multiplicity anchor.fst.val := by sorry
end
section

def numericAnchorIndexRemainder (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) : NumericCycleProfile :=
  numericCycleAnchorRemainder profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor)
end
section

def numericAnchoredRemainderProfile (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) : NumericCycleProfile :=
  numericCycleRemainderProfile (numericCycleAnchorRemainder profile length present) selected
end
section

def numericAnchoredSelectedProfile (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) : NumericCycleProfile :=
  numericCycleProfileSum (numericCycleSelectedProfile profile (numericCycleAnchorSelection profile length present))
    (numericCycleSelectedProfile (numericCycleAnchorRemainder profile length present) selected)
end
section
variable {V : Type u}
def removeOrbitInventory (inventory : Nat → Nat) (length : Nat) : Nat → Nat :=
  fun i => if length = i then inventory i - 1 else inventory i
end
section

def numericInventoryRemoveCycle (profile : NumericCycleProfile) (length : Nat) (positive : 0 < length) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity length
  zero := by
    have different : length ≠ 0 := by omega
    simp [removeOrbitInventory, different, profile.zero]
  outside := by
    intro target beyond
    simp [removeOrbitInventory, profile.outside target beyond]
end
section
variable {I : Type u}
def NumericCycleProfileDivisible (profile : NumericCycleProfile) (period : Nat) : Prop :=
  ∀ length : Fin (profile.bound + 1), 0 < profile.multiplicity length.val → period ∣ length.val
end
section
variable {V : Type}
def numericCycleProfileCycleCount (profile : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight profile + 1) profile.multiplicity
end
section
variable {V : Type u} {I : Type w}
def numericCycleProfileQuotient (profile : NumericCycleProfile) (period : Nat)
    (periodPositive : 0 < period) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := fun length => profile.multiplicity (period * length)
  zero := by simp only [Nat.mul_zero, profile.zero]
  outside length above := by
    have lower := Nat.mul_le_mul_right length (Nat.succ_le_of_lt periodPositive)
    simp only [Nat.one_mul] at lower
    exact profile.outside (period * length) (Nat.lt_of_lt_of_le above lower)
end
section
variable {V : Type u}
def numericCycleProfileRemoveUnit (profile : NumericCycleProfile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity 1
  zero := by simp [removeOrbitInventory, profile.zero]
  outside length above := by
    have zero := profile.outside length above
    simp [removeOrbitInventory, zero]
end
section
variable {V : Type u} {I : Type w}
def singleOrbitContentCell (fixedHeaderValue : NumericCycleProfile → Nat)
    (profile : NumericCycleProfile) (length : Nat) : Nat :=
  let _ : Decidable (NumericCycleProfileDivisible profile (length + 1)) :=
    inferInstanceAs (Decidable (∀ index : Fin (profile.bound + 1),
      0 < profile.multiplicity index.val → length + 1 ∣ index.val))
  if profile.multiplicity (length + 1) = 0 then 0 else
    if NumericCycleProfileDivisible profile (length + 1) then
      (length + 1) ^ (numericCycleProfileCycleCount profile - 1) *
        (profile.multiplicity (length + 1) *
          fixedHeaderValue (numericCycleProfileRemoveUnit
            (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))))
    else 0
end
section

def profileAnchorPeriodContentCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) (period : Nat) : Nat :=
  if 0 < output.multiplicity (period + 1) then
    singleOrbitContentCell headers selected period *
      blocks remainder (numericInventoryRemoveCycle output (period + 1) (Nat.zero_lt_succ period))
  else 0
end
section

def profileAnchorContentCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight selected)
    (profileAnchorPeriodContentCell headers blocks selected remainder output)
end
section

def profileAnchoredBlockContentCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile) (output : NumericCycleProfile) : Nat :=
  Int.toNat (((numericCycleVectorArithmeticListing (numericAnchorIndexRemainder profile anchor)).elements.map (fun vector =>
    numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) vector *
      (profileAnchorContentCell headers blocks
        (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
        (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
        output : Int))).sum)
end
section

def blockProfileTransitionCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (profile output : NumericCycleProfile) : Nat :=
  match numericFirstCycleAnchor profile with
  | none => emptyInventoryCoefficientCell output
  | some anchor => profileAnchoredBlockContentCell headers blocks profile anchor output
end
section

def markedReturnCoreProfileCell (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (unmarked marked : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
    (reachable unmarked marked)
end
section

def fixedHeaderProfileTransitionCell
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (profile : NumericCycleProfile) : Nat :=
  Int.toNat (((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
    numericCycleSelectionBinomial profile vector *
      ((2 ^ numericCycleProfileCycleCount (numericCycleRemainderProfile profile vector) : Nat) *
        markedReturnCoreProfileCell reachable (numericCycleRemainderProfile profile vector)
          (numericCycleSelectedProfile profile vector)))).sum)
end
section

def markedSinkInventoryCoefficientCell (unmarked marked output left right : NumericCycleProfile) : Int :=
  if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
    AlternatingSign (NatPrefixSum (numericCycleProfileWeight marked + 1) left.multiplicity) *
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight unmarked) (numericCycleProfileWeight marked)
        unmarked.multiplicity left.multiplicity : Nat)
  else 0
end
section

def markedSinkInventoryConvolutionCell
    (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (unmarked marked output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight marked) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight unmarked) (fun right =>
      (blocks marked left : Int) * (acyclic unmarked right : Int) *
        markedSinkInventoryCoefficientCell unmarked marked output left right))
end
section

def markedAcyclicProfileTransitionCell (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (unmarked marked output : NumericCycleProfile) : Int :=
  markedSinkInventoryConvolutionCell blocks acyclic unmarked marked output
end
section

def markedReachedInventoryCoefficientCell
    (leftUnmarked leftMarked rightUnmarked rightMarked output left right : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0 then 0 else
    if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight rightUnmarked)
        (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked)
        rightUnmarked.multiplicity left.multiplicity : Nat)
    else 0
end
section

def markedReachedInventoryConvolutionCell
    (reachable acyclic : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (leftUnmarked leftMarked rightUnmarked rightMarked output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked) (fun right =>
      reachable leftUnmarked leftMarked left * acyclic rightUnmarked rightMarked right *
        markedReachedInventoryCoefficientCell leftUnmarked leftMarked rightUnmarked rightMarked output left right))
end
section

def guardedMarkedReachedInventoryConvolutionCell
    (reachable acyclic : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (leftUnmarked leftMarked rightUnmarked rightMarked output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0 then 0 else
    markedReachedInventoryConvolutionCell reachable acyclic leftUnmarked leftMarked rightUnmarked rightMarked output
end
section

def poolInventoryKernelCell (pools vertices output : NumericCycleProfile) : Int :=
  (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight pools) (numericCycleProfileWeight vertices)
    pools.multiplicity output.multiplicity : Nat)
end
section
variable {V : Type u}
def singletonOrbitInventory (length : Nat) : Nat → Nat := fun i => if length = i then 1 else 0
end
section

def unitPoolNumericProfile : NumericCycleProfile where
  bound := 1
  multiplicity := singletonOrbitInventory 1
  zero := rfl
  outside := by
    intro length beyond
    have different : 1 ≠ length := by omega
    simp [singletonOrbitInventory, different]
end
section

def markedReachableProfileTransitionCell
    (acyclic reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (unmarked marked output : NumericCycleProfile) : Int :=
  acyclic unmarked marked output * poolInventoryKernelCell unitPoolNumericProfile (numericCycleProfileSum unmarked marked) output -
    ((numericCycleVectorArithmeticListing unmarked).elements.map (fun unmarkedVector =>
      numericCycleSelectionBinomial unmarked unmarkedVector *
        ((numericCycleVectorArithmeticListing marked).elements.map (fun markedVector =>
          numericCycleSelectionBinomial marked markedVector * guardedMarkedReachedInventoryConvolutionCell reachable acyclic
            (numericCycleSelectedProfile unmarked unmarkedVector) (numericCycleSelectedProfile marked markedVector)
            (numericCycleRemainderProfile unmarked unmarkedVector) (numericCycleRemainderProfile marked markedVector) output)).sum)).sum
end
section

def reachedInventoryCoefficientCell (selected remainder output left right : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight remainder) (numericCycleProfileWeight selected)
        remainder.multiplicity left.multiplicity : Nat)
    else 0
end
section

def reachedInventoryConvolutionCell
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight selected) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
      (reachable pools selected left : Int) * (acyclic remainder right : Int) *
        reachedInventoryCoefficientCell selected remainder output left right))
end
section

def guardedReachedInventoryConvolutionCell
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    reachedInventoryConvolutionCell reachable acyclic pools selected remainder output
end
section

def reachableProfileTransitionCell (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools profile output : NumericCycleProfile) : Nat :=
  Int.toNat ((acyclic profile output : Int) * poolInventoryKernelCell pools profile output -
    ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
      numericCycleSelectionBinomial profile vector * guardedReachedInventoryConvolutionCell reachable acyclic
        pools (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output)).sum)
end
section

def numericTableStep (lookup : NumericTableRequest → Int) : NumericTableRequest → Int
  | .block profile output =>
    blockProfileTransitionCell (fun child => (lookup (.fixedHeader child)).toNat)
      (fun child inventory => (lookup (.block child inventory)).toNat) profile output
  | .acyclic profile output =>
    acyclicProfileTransitionCell (fun child inventory => (lookup (.block child inventory)).toNat)
      (fun child inventory => (lookup (.acyclic child inventory)).toNat) profile output
  | .reachable pools profile output =>
    reachableProfileTransitionCell (fun child inventory => (lookup (.acyclic child inventory)).toNat)
      (fun pool child inventory => (lookup (.reachable pool child inventory)).toNat) pools profile output
  | .markedAcyclic unmarked marked output =>
    markedAcyclicProfileTransitionCell (fun child inventory => (lookup (.block child inventory)).toNat)
      (fun child inventory => (lookup (.acyclic child inventory)).toNat) unmarked marked output
  | .markedReachable unmarked marked output =>
    markedReachableProfileTransitionCell
      (fun childUnmarked childMarked inventory => lookup (.markedAcyclic childUnmarked childMarked inventory))
      (fun childUnmarked childMarked inventory => lookup (.markedReachable childUnmarked childMarked inventory))
      unmarked marked output
  | .fixedHeader profile =>
    fixedHeaderProfileTransitionCell
      (fun childUnmarked childMarked inventory => lookup (.markedReachable childUnmarked childMarked inventory)) profile
end
section

def numericTableEvaluateFuel : Nat → NumericTableRequest → Int
  | 0, _ => 0
  | fuel + 1, request => numericTableStep (numericTableEvaluateFuel fuel) request
end
section

def numericTableRequestStage : NumericTableRequest → Nat
  | .block _ _ => 0
  | .acyclic _ _ => 1
  | .reachable _ _ _ => 2
  | .markedAcyclic _ _ _ => 3
  | .markedReachable _ _ _ => 4
  | .fixedHeader _ => 5
end
section

def numericTableRequestWeight : NumericTableRequest → Nat
  | .block profile _ => numericCycleProfileWeight profile
  | .acyclic profile _ => numericCycleProfileWeight profile
  | .reachable _ profile _ => numericCycleProfileWeight profile
  | .markedAcyclic unmarked marked _ => numericCycleProfileWeight unmarked + numericCycleProfileWeight marked
  | .markedReachable unmarked marked _ => numericCycleProfileWeight unmarked + numericCycleProfileWeight marked
  | .fixedHeader profile => numericCycleProfileWeight profile
end
section

def numericTableRequestRank (request : NumericTableRequest) : Nat :=
  numericTableRequestWeight request * 6 + numericTableRequestStage request
end
section

def numericTableEvaluate (request : NumericTableRequest) : Int :=
  numericTableEvaluateFuel (numericTableRequestRank request + 1) request
end
section
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}
def ProperHeaderEdges {V : Type u} {C : Type v} (owner : V → C) (edges : V → C → Prop) : Prop :=
  ∀ tail head, edges tail head → owner tail ≠ head
end
section
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}
def headerCondensation {V : Type u} {C : Type v} {D : Type z} (owner : V → C)
    (edges : V → D → Prop) (i : C) (j : D) : Prop := ∃ tail, owner tail = i ∧ edges tail j
end
section
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}
abbrev AcyclicHeaderGraph {V : Type u} {C : Type v} (owner : V → C) :=
  {edges : V → C → Prop // ProperHeaderEdges owner edges ∧ Acyclic (headerCondensation owner edges)}
end
section
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}
abbrev EquivariantAcyclicHeaderGraph (owner : B → J)
    (tailPermutation : LabelIso B B) (headPermutation : LabelIso J J) :=
  {graph : AcyclicHeaderGraph owner // ∀ b j, graph.val b j ↔ graph.val (tailPermutation.forward b) (headPermutation.forward j)}
end
section
variable {I : Type u}
abbrev EquivariantSection (permutation : LabelIso I I) (fiber : I → Type w)
    (step : ∀ i, fiber i → fiber (permutation.forward i)) :=
  {data : ∀ i, fiber i // ∀ i, step i (data i) = data (permutation.forward i)}
end
section
variable {V : Type u}
abbrev EquivariantSetPartition (permutation : LabelIso V V) :=
  {partition : Setoid V // ∀ a b,
    partition.r a b ↔ partition.r (permutation.forward a) (permutation.forward b)}
end
section
variable {V : Type u}
theorem equivariant_partition_backward_iff {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (a b : V) : partition.val.r (permutation.backward a)
    (permutation.backward b) ↔ partition.val.r a b := by sorry
end
section
variable {V : Type u}
def equivariantPartitionBlockPermutation {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :
    LabelIso (Quotient partition.val) (Quotient partition.val) where
  forward := Quotient.lift (fun v => Quotient.mk partition.val (permutation.forward v))
    (fun a b same => Quotient.sound ((partition.property a b).mp same))
  backward := Quotient.lift (fun v => Quotient.mk partition.val (permutation.backward v))
    (fun a b same => Quotient.sound ((equivariant_partition_backward_iff partition a b).mpr same))
  left_inverse := by
    intro block
    induction block using Quotient.inductionOn with
    | h v => exact congrArg (Quotient.mk partition.val) (permutation.left_inverse v)
  right_inverse := by
    intro block
    induction block using Quotient.inductionOn with
    | h v => exact congrArg (Quotient.mk partition.val) (permutation.right_inverse v)
end
section
variable {V : Type u}
def equivariantPartitionFiberStep {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (block : Quotient partition.val) :
    LabelIso (PartitionBlock partition.val block)
      (PartitionBlock partition.val ((equivariantPartitionBlockPermutation partition).forward block)) where
  forward v := ⟨permutation.forward v.val,
    congrArg (equivariantPartitionBlockPermutation partition).forward v.property⟩
  backward v := ⟨permutation.backward v.val, by
    have same := congrArg (equivariantPartitionBlockPermutation partition).backward v.property
    exact same.trans ((equivariantPartitionBlockPermutation partition).left_inverse block)⟩
  left_inverse v := Subtype.ext (permutation.left_inverse v.val)
  right_inverse v := Subtype.ext (permutation.right_inverse v.val)
end
section
variable {V : Type u}
noncomputable def equivariantPartitionRegionStep (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (block : Quotient partition.val) :
    PointedRegion (PartitionBlock partition.val block) →
      PointedRegion (PartitionBlock partition.val ((equivariantPartitionBlockPermutation partition).forward block)) :=
  transportPointedRegion (equivariantPartitionFiberStep partition block)
    (partitionBlockListing vertices partition.val ((equivariantPartitionBlockPermutation partition).forward block))
end
section
variable {V : Type u}
abbrev EquivariantPartitionRegionFamily (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  EquivariantSection (equivariantPartitionBlockPermutation partition)
    (fun block => PointedRegion (PartitionBlock partition.val block))
    (equivariantPartitionRegionStep vertices partition)
end
section
variable {V : Type u} {A : Type w}
abbrev EquivariantAcyclicDecoratedPartition (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation =>
    EquivariantPartitionRegionFamily vertices partition ×
      EquivariantAcyclicHeaderGraph (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition))
end
section
variable {A : Type u} {B : Type w} {V : Type u}
noncomputable def PartitionBlockOrbitInventory (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nat → Nat :=
  PermutationOrbitInventory (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
end
section
variable {V : Type u} {A : Type w}
abbrev EquivariantAcyclicInventoryConfiguration (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :=
  {data : EquivariantAcyclicDecoratedPartition vertices permutation // PartitionBlockOrbitInventory vertices data.fst = inventory}
end
section
variable {V : Type u} {A : Type w}
theorem publication_finite_equivariantAcyclicInventoryConfigurationListing (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) : Nonempty
    (FiniteListing ((EquivariantAcyclicInventoryConfiguration vertices permutation inventory))) := by sorry
noncomputable def equivariantAcyclicInventoryConfigurationListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : FiniteListing ((EquivariantAcyclicInventoryConfiguration vertices permutation inventory)) := Classical.choice (publication_finite_equivariantAcyclicInventoryConfigurationListing vertices permutation inventory)
theorem publication_complete_equivariantAcyclicInventoryConfigurationListing (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    (equivariantAcyclicInventoryConfigurationListing vertices permutation inventory).elements.Nodup ∧ ∀ a, a ∈ (equivariantAcyclicInventoryConfigurationListing vertices permutation
    inventory).elements := by sorry
end
section
variable {V : Type u} {A : Type w}
noncomputable def EquivariantAcyclicInventoryNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantAcyclicInventoryConfigurationListing vertices permutation inventory⟩
end
section
variable {V : Type} {X : Type u}
noncomputable def numericEquivariantAcyclicTable (profile : NumericCycleProfile) (inventory : Nat → Nat) : Nat :=
  EquivariantAcyclicInventoryNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory
end
section
variable {V : Type u}
abbrev EquivariantDecoratedPartition (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation => EquivariantPartitionRegionFamily vertices partition)
end
section
variable {V : Type u}
abbrev EquivariantDecoratedInventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :=
  {data : EquivariantDecoratedPartition vertices permutation //
    PartitionBlockOrbitInventory vertices data.fst = inventory}
end
section
variable {V : Type u}
theorem publication_finite_equivariantDecoratedInventoryListing (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) : Nonempty (FiniteListing
    ((EquivariantDecoratedInventory vertices permutation inventory))) := by sorry
noncomputable def equivariantDecoratedInventoryListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : FiniteListing ((EquivariantDecoratedInventory vertices permutation inventory)) := Classical.choice (publication_finite_equivariantDecoratedInventoryListing vertices permutation inventory)
theorem publication_complete_equivariantDecoratedInventoryListing (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    (equivariantDecoratedInventoryListing vertices permutation inventory).elements.Nodup ∧ ∀ a, a ∈ (equivariantDecoratedInventoryListing vertices permutation inventory).elements
    := by sorry
end
section
variable {V : Type u}
noncomputable def EquivariantDecoratedInventoryNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantDecoratedInventoryListing vertices permutation inventory⟩
end
section
variable {V : Type} {X : Type u}
noncomputable def numericEquivariantBlockTable (profile : NumericCycleProfile) (inventory : Nat → Nat) : Nat :=
  EquivariantDecoratedInventoryNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory
end
section
variable {V : Type u}
abbrev InvariantPredicate (permutation : LabelIso V V) :=
  {P : V → Prop // ∀ v, P v ↔ P (permutation.forward v)}
end
section
variable {V : Type u}
def PartitionSaturated (partition : Setoid V) (selected : V → Prop) : Prop :=
  ∀ a b, partition.r a b → (selected a ↔ selected b)
end
section
variable {V : Type u}
abbrev EquivariantSaturatedMarkedSinkPartition (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :=
  {partition : EquivariantSetPartition permutation // PartitionSaturated partition.val selected.val}
end
section
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}
def MarkedHeaderSinks {V : Type u} {C : Type v} (owner : V → C)
    (edges : V → C → Prop) (marked : C → Prop) : Prop :=
  ∀ head, marked head → Sink (headerCondensation owner edges) head
end
section
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}
abbrev MarkedSinkHeaderGraph {V : Type u} {C : Type v} (owner : V → C) (marked : C → Prop) :=
  {graph : AcyclicHeaderGraph owner // MarkedHeaderSinks owner graph.val marked}
end
section
variable {V : Type u} {W : Type w} {I : Type v} {J : Type z}
abbrev EquivariantMarkedSinkHeaderGraph (owner : V → I) (required : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) :=
  {graph : MarkedSinkHeaderGraph owner required // ∀ v i,
    graph.val.val v i ↔ graph.val.val (tailPermutation.forward v) (headPermutation.forward i)}
end
section
variable {V : Type u}
def equivariantPartitionBlockSelection {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    InvariantPredicate (equivariantPartitionBlockPermutation partition) :=
  ⟨Quotient.lift selected.val (fun a b same => propext (saturated a b same)), by
    intro block
    induction block using Quotient.inductionOn with
    | h v => exact selected.property v⟩
end
section
variable {V : Type u}
abbrev EquivariantSaturatedSinkHeaderGraph {permutation : LabelIso V V}
    {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) :=
  EquivariantMarkedSinkHeaderGraph (Quotient.mk partition.val.val)
    (equivariantPartitionBlockSelection partition.val selected partition.property).val
    permutation (equivariantPartitionBlockPermutation partition.val)
end
section
variable {V : Type u}
abbrev EquivariantFixedMarkedSinkInventoryConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :=
  Sigma (fun partition : {p : EquivariantSaturatedMarkedSinkPartition permutation selected //
      PartitionBlockOrbitInventory vertices p.val = inventory} =>
    EquivariantPartitionRegionFamily vertices partition.val.val ×
      EquivariantSaturatedSinkHeaderGraph partition.val)
end
section
variable {V : Type u}
theorem publication_finite_equivariantFixedMarkedSinkInventoryConfigurationListing (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate
    permutation) (inventory : Nat → Nat) : Nonempty (FiniteListing ((EquivariantFixedMarkedSinkInventoryConfiguration vertices permutation selected inventory))) := by sorry
noncomputable def equivariantFixedMarkedSinkInventoryConfigurationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : FiniteListing ((EquivariantFixedMarkedSinkInventoryConfiguration vertices permutation selected inventory)) := Classical.choice (publication_finite_equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory)
theorem publication_complete_equivariantFixedMarkedSinkInventoryConfigurationListing (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate
    permutation) (inventory : Nat → Nat) : (equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory).elements.Nodup ∧ ∀ a, a ∈
    (equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory).elements := by sorry
end
section
variable {V : Type u}
theorem publication_finite_equivariantPartitionBlockOrbitListing (vertices : FiniteListing V) {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    Nonempty (FiniteListing ((PermutationOrbit (equivariantPartitionBlockPermutation partition)))) := by sorry
noncomputable def equivariantPartitionBlockOrbitListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : FiniteListing ((PermutationOrbit (equivariantPartitionBlockPermutation partition))) := Classical.choice (publication_finite_equivariantPartitionBlockOrbitListing vertices partition)
theorem publication_complete_equivariantPartitionBlockOrbitListing (vertices : FiniteListing V) {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    (equivariantPartitionBlockOrbitListing vertices partition).elements.Nodup ∧ ∀ a, a ∈ (equivariantPartitionBlockOrbitListing vertices partition).elements := by sorry
end
section
variable {V : Type u}
theorem invariant_predicate_constant_on_orbit {permutation : LabelIso V V} (predicate : InvariantPredicate permutation) {a b : V} (same : SamePermutationOrbit permutation a b) :
    predicate.val a ↔ predicate.val b := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem permutation_orbit_forward (permutation : LabelIso V V) (a : V) : permutationOrbitOf permutation (permutation.forward a) = permutationOrbitOf permutation a := by sorry
end
section
variable {V : Type u}
def invariantPredicateOrbitLabels (permutation : LabelIso V V) :
    LabelIso (InvariantPredicate permutation) (PermutationOrbit permutation → Prop) where
  forward := fun predicate => Quotient.lift predicate.val
    (fun _ _ same => propext (invariant_predicate_constant_on_orbit predicate same))
  backward := fun predicate => ⟨fun v => predicate (permutationOrbitOf permutation v),
    fun v => Iff.of_eq (congrArg predicate (permutation_orbit_forward permutation v).symm)⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := by
    intro predicate
    funext orbit
    induction orbit using Quotient.inductionOn with
    | h v => rfl
end
section
variable {V : Type u}
noncomputable def equivariantSaturatedSinkPartitionSign (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) : Int :=
  AlternatingSign (selectionSize (equivariantPartitionBlockOrbitListing vertices partition.val).elements
    ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition.val)).forward
      (equivariantPartitionBlockSelection partition.val selected partition.property)))
end
section
variable {V : Type u}
noncomputable def EquivariantFixedMarkedSinkInventoryNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  ((equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory).elements.map
    (fun configuration => equivariantSaturatedSinkPartitionSign vertices configuration.fst.val)).sum
end
section

abbrev NumericMarkedProfileVertex (unmarked marked : NumericCycleProfile) :=
  Sum (NumericCycleProfileVertex marked) (NumericCycleProfileVertex unmarked)
end
section

def numericMarkedProfilePermutation (unmarked marked : NumericCycleProfile) :
    LabelIso (NumericMarkedProfileVertex unmarked marked) (NumericMarkedProfileVertex unmarked marked) :=
  (numericCycleProfilePermutation marked).sum (numericCycleProfilePermutation unmarked)
end
section

def numericMarkedProfileMarks (unmarked marked : NumericCycleProfile) :
    InvariantPredicate (numericMarkedProfilePermutation unmarked marked) :=
  ⟨(fun vertex => match vertex with | .inl _ => True | .inr _ => False), by
    intro vertex
    cases vertex <;> exact Iff.rfl⟩
end
section

theorem publication_finite_numericMarkedProfileVertexListing (unmarked marked : NumericCycleProfile) : Nonempty (FiniteListing ((NumericMarkedProfileVertex unmarked marked))) := by
    sorry
noncomputable def numericMarkedProfileVertexListing (unmarked marked : NumericCycleProfile) : FiniteListing ((NumericMarkedProfileVertex unmarked marked)) := Classical.choice (publication_finite_numericMarkedProfileVertexListing unmarked marked)
theorem publication_complete_numericMarkedProfileVertexListing (unmarked marked : NumericCycleProfile) : (numericMarkedProfileVertexListing unmarked marked).elements.Nodup ∧ ∀ a, a
    ∈ (numericMarkedProfileVertexListing unmarked marked).elements := by sorry
end
section
variable {V : Type}
noncomputable def numericEquivariantMarkedAcyclicTable (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) : Int :=
  EquivariantFixedMarkedSinkInventoryNumber (numericMarkedProfileVertexListing unmarked marked)
    (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked) inventory
end
section
variable {V : Type u} {C : Type v}
abbrev PoolHeaderGraph (P : Type p) (owner : V → C) := AcyclicHeaderGraph owner × (P → C → Prop)
end
section
variable {V : Type u} {I : Type w} {P : Type p} {C : Type c} {D : Type d}
def PoolHeaderPermutationInvariant (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) (graph : PoolHeaderGraph P owner) : Prop :=
  (∀ tail head, graph.fst.val tail head ↔ graph.fst.val (tailPermutation.forward tail) (headPermutation.forward head)) ∧
  (∀ pool head, graph.snd pool head ↔ graph.snd (poolPermutation.forward pool) (headPermutation.forward head))
end
section
variable {V : Type u} {I : Type w} {P : Type p} {C : Type c} {D : Type d}
abbrev EquivariantPoolHeaderGraph (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  {graph : PoolHeaderGraph P owner // PoolHeaderPermutationInvariant owner tailPermutation headPermutation poolPermutation graph}
end
section
variable {V : Type u} {I : Type v} {P : Type p}
abbrev EquivariantMarkedPoolHeaderGraph (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  {graph : EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation //
    MarkedHeaderSinks owner graph.val.fst.val marked}
end
section
variable {P : Type u} {A : Type w} {B : Type v}
def PoolReached {C : Type w} (edges : C → C → Prop) (feeds : P → C → Prop) (head : C) : Prop :=
  ∃ pool start, feeds pool start ∧ Reach edges start head
end
section
variable {V : Type u} {C : Type v}
def PoolHeaderReached {P : Type p} {owner : V → C} (graph : PoolHeaderGraph P owner) (head : C) : Prop :=
  PoolReached (headerCondensation owner graph.fst.val) graph.snd head
end
section
variable {V : Type u} {I : Type v} {P : Type p}
abbrev EquivariantReachableMarkedPoolHeaderGraph (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  {graph : EquivariantMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation //
    ∀ head, PoolHeaderReached graph.val.val head}
end
section
variable {V : Type u} {P : Type p}
abbrev EquivariantSaturatedReachableMarkedPoolGraph {permutation : LabelIso V V}
    {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) (poolPermutation : LabelIso P P) :=
  EquivariantReachableMarkedPoolHeaderGraph (Quotient.mk partition.val.val)
    (equivariantPartitionBlockSelection partition.val selected partition.property).val
    permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation
end
section
variable {V : Type u}
abbrev EquivariantSignedMarkedInventoryConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w) (inventory : Nat → Nat) :=
  Sigma (fun partition : {p : EquivariantSaturatedMarkedSinkPartition permutation selected //
      PartitionBlockOrbitInventory vertices p.val = inventory} =>
    EquivariantPartitionRegionFamily vertices partition.val.val × headers partition.val)
end
section
variable {V : Type u}
theorem publication_finite_equivariantSignedMarkedInventoryConfigurationListing (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate
    permutation) (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w) (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory :
    Nat → Nat) : Nonempty (FiniteListing ((EquivariantSignedMarkedInventoryConfiguration vertices permutation selected headers inventory))) := by sorry
noncomputable def equivariantSignedMarkedInventoryConfigurationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat) : FiniteListing ((EquivariantSignedMarkedInventoryConfiguration vertices permutation selected headers inventory)) := Classical.choice (publication_finite_equivariantSignedMarkedInventoryConfigurationListing vertices permutation selected headers headerListings inventory)
theorem publication_complete_equivariantSignedMarkedInventoryConfigurationListing (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate
    permutation) (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w) (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory :
    Nat → Nat) : (equivariantSignedMarkedInventoryConfigurationListing vertices permutation selected headers headerListings inventory).elements.Nodup ∧ ∀ a, a ∈
    (equivariantSignedMarkedInventoryConfigurationListing vertices permutation selected headers headerListings inventory).elements := by sorry
end
section
variable {V : Type u}
noncomputable def EquivariantSignedMarkedInventoryNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat) : Int :=
  ((equivariantSignedMarkedInventoryConfigurationListing vertices permutation selected headers headerListings inventory).elements.map
    (fun configuration => equivariantSaturatedSinkPartitionSign vertices configuration.fst.val)).sum
end
section
variable {V : Type u} {P : Type p}
theorem publication_finite_equivariantSaturatedReachableMarkedPoolGraphListing (pools : FiniteListing P) (poolPermutation : LabelIso P P) (vertices : FiniteListing V) {permutation
    : LabelIso V V} {selected : InvariantPredicate permutation} (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) : Nonempty (FiniteListing
    ((EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation))) := by sorry
noncomputable def equivariantSaturatedReachableMarkedPoolGraphListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) : FiniteListing ((EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation)) := Classical.choice (publication_finite_equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices partition)
theorem publication_complete_equivariantSaturatedReachableMarkedPoolGraphListing (pools : FiniteListing P) (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation} (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) :
    (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices partition).elements.Nodup ∧ ∀ a, a ∈ (equivariantSaturatedReachableMarkedPoolGraphListing
    pools poolPermutation vertices partition).elements := by sorry
end
section
variable {V : Type u} {P : Type p}
noncomputable def EquivariantMarkedReachableInventoryNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  EquivariantSignedMarkedInventoryNumber vertices permutation selected
    (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices) inventory
end
section
variable {V : Type u}
def sourceRootPoolPermutation : LabelIso Unit Unit :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩
end
section
variable {V : Type}
noncomputable def numericEquivariantMarkedReachableTable (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) : Int :=
  EquivariantMarkedReachableInventoryNumber unitListing sourceRootPoolPermutation
    (numericMarkedProfileVertexListing unmarked marked) (numericMarkedProfilePermutation unmarked marked)
    (numericMarkedProfileMarks unmarked marked) inventory
end
section
variable {V : Type u}
abbrev EquivariantHeaderInventoryConfiguration (vertices : FiniteListing V) (permutation : LabelIso V V)
    (headers : EquivariantSetPartition permutation → Type w) (inventory : Nat → Nat) :=
  {data : Sigma (fun partition : EquivariantSetPartition permutation =>
    EquivariantPartitionRegionFamily vertices partition × headers partition) //
    PartitionBlockOrbitInventory vertices data.fst = inventory}
end
section
variable {V : Type u} {I : Type w} {P : Type p} {C : Type c} {D : Type d}
abbrev EquivariantReachablePoolHeaderGraph (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  {graph : EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation // ∀ head, PoolHeaderReached graph.val head}
end
section
variable {V : Type u} {P : Type p}
abbrev EquivariantReachableInventoryConfiguration (vertices : FiniteListing V) (permutation : LabelIso V V)
    (poolPermutation : LabelIso P P) (inventory : Nat → Nat) :=
  EquivariantHeaderInventoryConfiguration vertices permutation
    (fun partition => EquivariantReachablePoolHeaderGraph (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) poolPermutation) inventory
end
section
variable {V : Type u} {P : Type p}
theorem publication_finite_equivariantReachableInventoryConfigurationListing (pools : FiniteListing P) (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation :
    LabelIso V V) (inventory : Nat → Nat) : Nonempty (FiniteListing ((EquivariantReachableInventoryConfiguration vertices permutation poolPermutation inventory))) := by sorry
noncomputable def equivariantReachableInventoryConfigurationListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : FiniteListing ((EquivariantReachableInventoryConfiguration vertices permutation poolPermutation inventory)) := Classical.choice (publication_finite_equivariantReachableInventoryConfigurationListing pools poolPermutation vertices permutation inventory)
theorem publication_complete_equivariantReachableInventoryConfigurationListing (pools : FiniteListing P) (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation
    : LabelIso V V) (inventory : Nat → Nat) : (equivariantReachableInventoryConfigurationListing pools poolPermutation vertices permutation inventory).elements.Nodup ∧ ∀ a, a ∈
    (equivariantReachableInventoryConfigurationListing pools poolPermutation vertices permutation inventory).elements := by sorry
end
section
variable {V : Type u} {P : Type p}
noncomputable def EquivariantReachableInventoryNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantReachableInventoryConfigurationListing pools poolPermutation vertices permutation inventory⟩
end
section
variable {V : Type} {X : Type u}
noncomputable def numericEquivariantReachableTable (pools profile : NumericCycleProfile) (inventory : Nat → Nat) : Nat :=
  EquivariantReachableInventoryNumber (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory
end
section
variable {V : Type u}
noncomputable def ActualFixedHeaderRegionNumber (vertices : FiniteListing V) (permutation : LabelIso V V) : Nat :=
  finiteCardinality ⟨equivariantStrongRootedGraphListing (optionListing vertices) (protectedOptionLabels permutation) none⟩
end
section
variable {V : Type} {X : Type u}
noncomputable def numericFixedHeaderTable (profile : NumericCycleProfile) : Nat :=
  ActualFixedHeaderRegionNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
end
section

noncomputable def numericTableRequestSemantic : NumericTableRequest → Int
  | .block profile output => numericEquivariantBlockTable profile output.multiplicity
  | .acyclic profile output => numericEquivariantAcyclicTable profile output.multiplicity
  | .reachable pools profile output => numericEquivariantReachableTable pools profile output.multiplicity
  | .markedAcyclic unmarked marked output => numericEquivariantMarkedAcyclicTable unmarked marked output.multiplicity
  | .markedReachable unmarked marked output => numericEquivariantMarkedReachableTable unmarked marked output.multiplicity
  | .fixedHeader profile => numericFixedHeaderTable profile
end
section

theorem numeric_table_evaluate_correct (request : NumericTableRequest) : numericTableEvaluate request = numericTableRequestSemantic request := by sorry
end
section

theorem numeric_table_evaluate_fuel_stable (request : NumericTableRequest) (firstFuel secondFuel : Nat) (firstEnough : numericTableRequestRank request < firstFuel) (secondEnough :
    numericTableRequestRank request < secondFuel) : numericTableEvaluateFuel firstFuel request = numericTableEvaluateFuel secondFuel request := by sorry
end
section

theorem numeric_table_fixpoint_unique (lookup : NumericTableRequest → Int) (fixed : ∀ request, numericTableStep lookup request = lookup request) : lookup =
    numericTableRequestSemantic := by sorry
end
section

theorem numeric_table_step_smaller_lookup (request : NumericTableRequest) (first second : NumericTableRequest → Int) (same : ∀ child, numericTableRequestRank child <
    numericTableRequestRank request → first child = second child) : numericTableStep first request = numericTableStep second request := by sorry
end
section

theorem numeric_table_step_semantic (request : NumericTableRequest) : numericTableStep numericTableRequestSemantic request = numericTableRequestSemantic request := by sorry
end
section

theorem profile_anchored_block_content_cell_model (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile) (output : NumericCycleProfile) :
    profileAnchoredBlockContentCell numericFixedHeaderTable (fun child inventory => numericEquivariantBlockTable child inventory.multiplicity) profile anchor output =
    numericEquivariantBlockTable profile output.multiplicity := by sorry
end
section
variable {V : Type u}
abbrev EquivariantPartitionInventorySupport (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  FiniteTagImage (fun partition : EquivariantSetPartition permutation => PartitionBlockOrbitInventory vertices partition)
end
section
variable {V : Type}
abbrev NumericInventorySupport (profile : NumericCycleProfile) :=
  EquivariantPartitionInventorySupport (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
end
section
variable {V : Type}
theorem publication_finite_numericInventorySupportListing (profile : NumericCycleProfile) : Nonempty (FiniteListing ((NumericInventorySupport profile))) := by sorry
noncomputable def numericInventorySupportListing (profile : NumericCycleProfile) : FiniteListing ((NumericInventorySupport profile)) := Classical.choice (publication_finite_numericInventorySupportListing profile)
theorem publication_complete_numericInventorySupportListing (profile : NumericCycleProfile) : (numericInventorySupportListing profile).elements.Nodup ∧ ∀ a, a ∈
    (numericInventorySupportListing profile).elements := by sorry
end
section
variable {V : Type}
noncomputable def numericInventorySum (profile : NumericCycleProfile) (weight : (Nat → Nat) → Int) : Int :=
  ((numericInventorySupportListing profile).elements.map (fun inventory => weight inventory.val)).sum
end
section
variable {V : Type u}
def addOrbitInventories (first second : Nat → Nat) : Nat → Nat := fun i => first i + second i
end
section
variable {V : Type}
noncomputable def numericSourceInventoryCoefficient (selected remainder : NumericCycleProfile)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if addOrbitInventories leftInventory rightInventory = inventory then
    nonemptySourceSign (NatPrefixSum (numericCycleProfileWeight selected + 1) leftInventory) *
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
        selected.multiplicity rightInventory : Nat)
  else 0
end
section
variable {V : Type}
noncomputable def numericSourceInventoryConvolution (selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : Int :=
  numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericEquivariantBlockTable selected leftInventory : Int) *
      (numericEquivariantAcyclicTable remainder rightInventory : Int) *
      numericSourceInventoryCoefficient selected remainder inventory leftInventory rightInventory))
end
section

theorem numeric_acyclic_arithmetic_vector_recurrence (profile : NumericCycleProfile) (inventory : Nat → Nat) (positive : 0 < numericCycleProfileWeight profile) :
    (numericEquivariantAcyclicTable profile inventory : Int) = ((numericCycleVectorArithmeticListing profile).elements.map (fun selected => numericCycleSelectionBinomial profile
    selected * numericSourceInventoryConvolution (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected) inventory)).sum := by sorry
end
section
variable {V : Type u} {P : Type p}
noncomputable def numericPoolInventoryKernel (pools vertices : NumericCycleProfile) (inventory : Nat → Nat) : Int :=
  (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight pools) (numericCycleProfileWeight vertices)
    pools.multiplicity inventory : Nat)
end
section
variable {V : Type} {P : Type p}
noncomputable def numericReachedInventoryCoefficient (selected remainder : NumericCycleProfile)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight remainder) (numericCycleProfileWeight selected)
        remainder.multiplicity leftInventory : Nat)
    else 0
end
section
variable {V : Type} {P : Type p}
noncomputable def numericReachedInventoryConvolution (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : Int :=
  numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericEquivariantReachableTable pools selected leftInventory : Int) *
      (numericEquivariantAcyclicTable remainder rightInventory : Int) *
      numericReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory))
end
section

theorem numeric_reachable_arithmetic_vector_recurrence (pools profile : NumericCycleProfile) (inventory : Nat → Nat) : (numericEquivariantReachableTable pools profile inventory :
    Int) = (numericEquivariantAcyclicTable profile inventory : Int) * numericPoolInventoryKernel pools profile inventory - ((numericCycleVectorArithmeticListing
    profile).elements.map (fun selected => numericCycleSelectionBinomial profile selected * numericReachedInventoryConvolution pools (numericCycleSelectedProfile profile selected)
    (numericCycleRemainderProfile profile selected) inventory)).sum := by sorry
end
section
variable {X : Type u} {A : Type v} {V : Type u} {P : Type p}
abbrev EquivariantMarkedPartitionInventorySupport (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked : InvariantPredicate permutation) :=
  FiniteTagImage (fun partition : EquivariantSaturatedMarkedSinkPartition permutation marked =>
    PartitionBlockOrbitInventory vertices partition.val)
end
section
variable {V : Type}
abbrev NumericMarkedSaturatedInventorySupport (unmarked marked : NumericCycleProfile) :=
  EquivariantMarkedPartitionInventorySupport (numericMarkedProfileVertexListing unmarked marked)
    (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked)
end
section
variable {V : Type}
theorem publication_finite_numericMarkedSaturatedInventorySupportListing (unmarked marked : NumericCycleProfile) : Nonempty (FiniteListing ((NumericMarkedSaturatedInventorySupport
    unmarked marked))) := by sorry
noncomputable def numericMarkedSaturatedInventorySupportListing (unmarked marked : NumericCycleProfile) : FiniteListing ((NumericMarkedSaturatedInventorySupport unmarked marked)) := Classical.choice (publication_finite_numericMarkedSaturatedInventorySupportListing unmarked marked)
theorem publication_complete_numericMarkedSaturatedInventorySupportListing (unmarked marked : NumericCycleProfile) : (numericMarkedSaturatedInventorySupportListing unmarked
    marked).elements.Nodup ∧ ∀ a, a ∈ (numericMarkedSaturatedInventorySupportListing unmarked marked).elements := by sorry
end
section
variable {V : Type}
noncomputable def numericMarkedSaturatedInventorySum (unmarked marked : NumericCycleProfile)
    (weight : (Nat → Nat) → Int) : Int :=
  ((numericMarkedSaturatedInventorySupportListing unmarked marked).elements.map
    (fun inventory => weight inventory.val)).sum
end
section
variable {V : Type}
noncomputable def numericMarkedReturnCoreTable (unmarked marked : NumericCycleProfile) : Int :=
  numericMarkedSaturatedInventorySum unmarked marked (numericEquivariantMarkedReachableTable unmarked marked)
end
section

theorem numeric_fixed_header_arithmetic_vector_recurrence (profile : NumericCycleProfile) : (numericFixedHeaderTable profile : Int) = ((numericCycleVectorArithmeticListing
    profile).elements.map (fun selected => numericCycleSelectionBinomial profile selected * ((2 ^ numericCycleProfileCycleCount (numericCycleRemainderProfile profile selected) :
    Nat) * numericMarkedReturnCoreTable (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)))).sum := by sorry
end
section

def anchorPeriodContentCell (fixedHeaderValue : NumericCycleProfile → Nat)
    (blockValue : NumericCycleProfile → (Nat → Nat) → Nat)
    (selected remainder : NumericCycleProfile) (inventory : Nat → Nat) (length : Nat) : Nat :=
  if 0 < inventory (length + 1) then
    singleOrbitContentCell fixedHeaderValue selected length *
      blockValue remainder (removeOrbitInventory inventory (length + 1))
  else 0
end
section

def anchorContentCell (fixedHeaderValue : NumericCycleProfile → Nat)
    (blockValue : NumericCycleProfile → (Nat → Nat) → Nat)
    (selected remainder : NumericCycleProfile) (inventory : Nat → Nat) : Nat :=
  NatPrefixSum (numericCycleProfileWeight selected)
    (anchorPeriodContentCell fixedHeaderValue blockValue selected remainder inventory)
end
section

theorem numeric_block_anchored_arithmetic_vector_recurrence (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile) (inventory : Nat → Nat) :
    (numericEquivariantBlockTable profile inventory : Int) = ((numericCycleVectorArithmeticListing (numericAnchorIndexRemainder profile anchor)).elements.map (fun vector =>
    numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) vector * (anchorContentCell numericFixedHeaderTable numericEquivariantBlockTable
    (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector) (numericAnchoredRemainderProfile profile anchor.fst.val
    (numeric_anchor_index_cycle_present profile anchor) vector) inventory : Int))).sum := by sorry
end
section
variable {V : Type}
noncomputable def numericMarkedSinkInventoryCoefficient (unmarked marked : NumericCycleProfile)
    (inventory markedInventory unmarkedInventory : Nat → Nat) : Int :=
  if addOrbitInventories markedInventory unmarkedInventory = inventory then
    AlternatingSign (NatPrefixSum (numericCycleProfileWeight marked + 1) markedInventory) *
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight unmarked) (numericCycleProfileWeight marked)
        unmarked.multiplicity markedInventory : Nat)
  else 0
end
section
variable {V : Type}
noncomputable def numericMarkedSinkInventoryConvolution (unmarked marked : NumericCycleProfile)
    (inventory : Nat → Nat) : Int :=
  numericInventorySum marked (fun markedInventory => numericInventorySum unmarked (fun unmarkedInventory =>
    (numericEquivariantBlockTable marked markedInventory : Int) *
      (numericEquivariantAcyclicTable unmarked unmarkedInventory : Int) *
        numericMarkedSinkInventoryCoefficient unmarked marked inventory markedInventory unmarkedInventory))
end
section

theorem numeric_marked_acyclic_profile_recurrence (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantMarkedAcyclicTable unmarked marked inventory =
    numericMarkedSinkInventoryConvolution unmarked marked inventory := by sorry
end
section
variable {V : Type u} {I : Type w}
noncomputable def CycleIndexLengthInventory (cycles : FiniteListing I) (sizes : I → Nat) : Nat → Nat :=
  fun length => (cycles.elements.map (fun i => if sizes i = length then 1 else 0)).sum
end
section
variable {V : Type u} {I : Type w}
theorem cycle_index_inventory_above_size (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas
    : PermutationCycleAtlas permutation sizes positive) (length : Nat) (above : vertices.elements.length < length) : CycleIndexLengthInventory cycles sizes length = 0 := by sorry
end
section
variable {V : Type u}
theorem finite_permutation_exact_period (vertices : FiniteListing V) (permutation : LabelIso V V) (v : V) : ∃ period, period ≤ vertices.elements.length ∧ ExactPermutationPeriod
    permutation v period := by sorry
end
section
variable {V : Type u}
theorem permutation_orbit_representative_exists (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : ∃ v, permutationOrbitOf permutation v = orbit := by sorry
end
section
variable {V : Type u}
noncomputable def permutationOrbitRepresentative (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : V :=
  Classical.choose (permutation_orbit_representative_exists permutation orbit)
end
section
variable {V : Type u}
noncomputable def finiteOrbitPeriod (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : Nat :=
  Classical.choose (finite_permutation_exact_period vertices permutation (permutationOrbitRepresentative permutation orbit))
end
section
variable {V : Type u}
noncomputable def finiteOrbitPositionVertex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) (position : Fin (finiteOrbitPeriod vertices permutation orbit)) : V :=
  (permutation.power position.val).forward (permutationOrbitRepresentative permutation orbit)
end
section
variable {V : Type u}
noncomputable def finiteOrbitCoordinatesVertex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (point : CyclicAtlasVertex (finiteOrbitPeriod vertices permutation)) : V :=
  finiteOrbitPositionVertex vertices permutation point.fst point.snd
end
section
variable {V : Type u}
theorem finite_orbit_coordinates_vertex_injective (vertices : FiniteListing V) (permutation : LabelIso V V) (first second : CyclicAtlasVertex (finiteOrbitPeriod vertices
    permutation)) (same : finiteOrbitCoordinatesVertex vertices permutation first = finiteOrbitCoordinatesVertex vertices permutation second) : first = second := by sorry
end
section
variable {V : Type u}
theorem finite_orbit_coordinates_vertex_surjective (vertices : FiniteListing V) (permutation : LabelIso V V) (v : V) : ∃ point : CyclicAtlasVertex (finiteOrbitPeriod vertices
    permutation), finiteOrbitCoordinatesVertex vertices permutation point = v := by sorry
end
section
variable {V : Type u}
noncomputable def finitePermutationCycleLabels (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso V (CyclicAtlasVertex (finiteOrbitPeriod vertices permutation)) where
  forward v := Classical.choose (finite_orbit_coordinates_vertex_surjective vertices permutation v)
  backward := finiteOrbitCoordinatesVertex vertices permutation
  left_inverse v := Classical.choose_spec (finite_orbit_coordinates_vertex_surjective vertices permutation v)
  right_inverse point := finite_orbit_coordinates_vertex_injective vertices permutation _ point
    (Classical.choose_spec (finite_orbit_coordinates_vertex_surjective vertices permutation
      (finiteOrbitCoordinatesVertex vertices permutation point)))
end
section
variable {V : Type u}
theorem finite_orbit_period_positive (vertices : FiniteListing V) (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : 0 < finiteOrbitPeriod vertices permutation
    orbit := by sorry
end
section
variable {V : Type u}
theorem finite_orbit_coordinates_vertex_commutes (vertices : FiniteListing V) (permutation : LabelIso V V) (point : CyclicAtlasVertex (finiteOrbitPeriod vertices permutation)) :
    finiteOrbitCoordinatesVertex vertices permutation ((cyclicAtlasPermutation (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)).forward
    point) = permutation.forward (finiteOrbitCoordinatesVertex vertices permutation point) := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem label_iso_backward_injective (iso : LabelIso V W) {a b : W} (same : iso.backward a = iso.backward b) : a = b := by sorry
end
section
variable {V : Type u}
noncomputable def finitePermutationCycleAtlas (vertices : FiniteListing V) (permutation : LabelIso V V) :
    PermutationCycleAtlas permutation (finiteOrbitPeriod vertices permutation)
      (finite_orbit_period_positive vertices permutation) where
  labels := finitePermutationCycleLabels vertices permutation
  commutes v := by
    let labels := finitePermutationCycleLabels vertices permutation
    apply label_iso_backward_injective labels
    rw [labels.left_inverse]
    have transported := finite_orbit_coordinates_vertex_commutes vertices permutation (labels.forward v)
    change _ = permutation.forward (labels.backward (labels.forward v)) at transported
    rw [labels.left_inverse] at transported
    exact transported.symm
end
section
variable {V : Type u} {I : Type w}
theorem permutation_orbit_inventory_atlas (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) : PermutationOrbitInventory vertices permutation = CycleIndexLengthInventory cycles sizes := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem permutation_orbit_inventory_zero (vertices : FiniteListing V) (permutation : LabelIso V V) : PermutationOrbitInventory vertices permutation 0 = 0 := by sorry
end
section
variable {X : Type u} {V : Type} {P : Type p}
noncomputable def actualPermutationNumericProfile (vertices : FiniteListing X) (permutation : LabelIso X X) :
    NumericCycleProfile where
  bound := vertices.elements.length
  multiplicity := PermutationOrbitInventory vertices permutation
  zero := permutation_orbit_inventory_zero vertices permutation
  outside length above :=
    (congrFun (permutation_orbit_inventory_atlas vertices (permutationOrbitListing vertices permutation) permutation
      (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
      (finitePermutationCycleAtlas vertices permutation)) length).trans
        (cycle_index_inventory_above_size vertices (permutationOrbitListing vertices permutation) permutation
          (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
          (finitePermutationCycleAtlas vertices permutation) length above)
end
section
variable {V : Type}
noncomputable def numericMarkedReachedInventoryCoefficient
    (leftUnmarked leftMarked rightUnmarked rightMarked : NumericCycleProfile)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0 then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight rightUnmarked)
        (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked)
        rightUnmarked.multiplicity leftInventory : Nat)
    else 0
end
section
variable {V : Type}
noncomputable def numericMarkedReachedInventoryConvolution
    (leftUnmarked leftMarked rightUnmarked rightMarked : NumericCycleProfile) (inventory : Nat → Nat) : Int :=
  numericMarkedSaturatedInventorySum leftUnmarked leftMarked (fun leftInventory =>
    numericMarkedSaturatedInventorySum rightUnmarked rightMarked (fun rightInventory =>
      numericEquivariantMarkedReachableTable leftUnmarked leftMarked leftInventory *
        numericEquivariantMarkedAcyclicTable rightUnmarked rightMarked rightInventory *
          numericMarkedReachedInventoryCoefficient leftUnmarked leftMarked rightUnmarked rightMarked
            inventory leftInventory rightInventory))
end
section

theorem numeric_marked_reachable_arithmetic_vector_recurrence (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantMarkedReachableTable unmarked
    marked inventory = numericEquivariantMarkedAcyclicTable unmarked marked inventory * numericPoolInventoryKernel (actualPermutationNumericProfile unitListing
    sourceRootPoolPermutation) (numericCycleProfileSum unmarked marked) inventory - ((numericCycleVectorArithmeticListing unmarked).elements.map (fun unmarkedVector =>
    numericCycleSelectionBinomial unmarked unmarkedVector * ((numericCycleVectorArithmeticListing marked).elements.map (fun markedVector => numericCycleSelectionBinomial marked
    markedVector * numericMarkedReachedInventoryConvolution (numericCycleSelectedProfile unmarked unmarkedVector) (numericCycleSelectedProfile marked markedVector)
    (numericCycleRemainderProfile unmarked unmarkedVector) (numericCycleRemainderProfile marked markedVector) inventory)).sum)).sum := by sorry
end
theorem publication_anchor_selection_value (profile : NumericCycleProfile) (length : Nat) (present : 0 < profile.multiplicity length) (index : Fin (profile.bound+1)) :
    (numericCycleAnchorSelection profile length present index).val = (if length = index.val then 1 else 0) := by sorry
section
variable {A : Type u} {B : Type w} {V : Type u}
theorem publication_equivariant_value_PartitionBlockOrbitInventory (vertices : FiniteListing V) {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    PartitionBlockOrbitInventory vertices partition = ( PermutationOrbitInventory (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) ) := by
    sorry
end
section
variable {V : Type u}
theorem publication_equivariant_value_EquivariantFixedMarkedSinkInventoryNumber (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate
    permutation) (inventory : Nat → Nat) : EquivariantFixedMarkedSinkInventoryNumber vertices permutation selected inventory = (
    ((equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory).elements.map (fun configuration => equivariantSaturatedSinkPartitionSign
    vertices configuration.fst.val)).sum ) := by sorry
end
section
variable {V : Type u} {P : Type p}
theorem publication_equivariant_value_EquivariantMarkedReachableInventoryNumber (pools : FiniteListing P) (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation
    : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation
    selected inventory = ( EquivariantSignedMarkedInventoryNumber vertices permutation selected (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition
    poolPermutation) (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices) inventory ) := by sorry
end
section
variable {V : Type u}
theorem publication_equivariant_value_EquivariantSignedMarkedInventoryNumber (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w) (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat) :
    EquivariantSignedMarkedInventoryNumber vertices permutation selected headers headerListings inventory = ( ((equivariantSignedMarkedInventoryConfigurationListing vertices
    permutation selected headers headerListings inventory).elements.map (fun configuration => equivariantSaturatedSinkPartitionSign vertices configuration.fst.val)).sum ) := by
    sorry
end
section
variable {V : Type u}
theorem publication_equivariant_value_equivariantPartitionRegionStep (vertices : FiniteListing V) {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (block : Quotient partition.val) : equivariantPartitionRegionStep vertices partition block = ( transportPointedRegion (equivariantPartitionFiberStep partition block)
    (partitionBlockListing vertices partition.val ((equivariantPartitionBlockPermutation partition).forward block)) ) := by sorry
end
section
variable {V : Type} {X : Type u}
theorem publication_equivariant_value_numericEquivariantAcyclicTable (profile : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantAcyclicTable profile inventory = (
    EquivariantAcyclicInventoryNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory ) := by sorry
end
section
variable {V : Type} {X : Type u}
theorem publication_equivariant_value_numericEquivariantBlockTable (profile : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantBlockTable profile inventory = (
    EquivariantDecoratedInventoryNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory ) := by sorry
end
section
variable {V : Type}
theorem publication_equivariant_value_numericEquivariantMarkedAcyclicTable (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantMarkedAcyclicTable
    unmarked marked inventory = ( EquivariantFixedMarkedSinkInventoryNumber (numericMarkedProfileVertexListing unmarked marked) (numericMarkedProfilePermutation unmarked marked)
    (numericMarkedProfileMarks unmarked marked) inventory ) := by sorry
end
section
variable {V : Type}
theorem publication_equivariant_value_numericEquivariantMarkedReachableTable (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) :
    numericEquivariantMarkedReachableTable unmarked marked inventory = ( EquivariantMarkedReachableInventoryNumber unitListing sourceRootPoolPermutation
    (numericMarkedProfileVertexListing unmarked marked) (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked) inventory ) := by sorry
end
section
variable {V : Type} {X : Type u}
theorem publication_equivariant_value_numericEquivariantReachableTable (pools profile : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantReachableTable pools
    profile inventory = ( EquivariantReachableInventoryNumber (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools) (numericCycleProfileVertexListing
    profile) (numericCycleProfilePermutation profile) inventory ) := by sorry
end
section
variable {V : Type} {X : Type u}
theorem publication_equivariant_value_numericFixedHeaderTable (profile : NumericCycleProfile) : numericFixedHeaderTable profile = ( ActualFixedHeaderRegionNumber
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) ) := by sorry
end
section

theorem publication_equivariant_value_numericMarkedProfilePermutation (unmarked marked : NumericCycleProfile) : numericMarkedProfilePermutation unmarked marked = (
    (numericCycleProfilePermutation marked).sum (numericCycleProfilePermutation unmarked) ) := by sorry
end
section
variable {V : Type}
theorem publication_equivariant_value_numericInventorySum (profile : NumericCycleProfile) (weight : (Nat → Nat) → Int) : numericInventorySum profile weight = (
    ((numericInventorySupportListing profile).elements.map (fun inventory => weight inventory.val)).sum ) := by sorry
end
section
variable {V : Type}
theorem publication_equivariant_value_numericMarkedReachedInventoryConvolution (leftUnmarked leftMarked rightUnmarked rightMarked : NumericCycleProfile) (inventory : Nat → Nat) :
    numericMarkedReachedInventoryConvolution leftUnmarked leftMarked rightUnmarked rightMarked inventory = ( numericMarkedSaturatedInventorySum leftUnmarked leftMarked (fun
    leftInventory => numericMarkedSaturatedInventorySum rightUnmarked rightMarked (fun rightInventory => numericEquivariantMarkedReachableTable leftUnmarked leftMarked
    leftInventory * numericEquivariantMarkedAcyclicTable rightUnmarked rightMarked rightInventory * numericMarkedReachedInventoryCoefficient leftUnmarked leftMarked rightUnmarked
    rightMarked inventory leftInventory rightInventory)) ) := by sorry
end
section
variable {V : Type}
theorem publication_equivariant_value_numericMarkedReturnCoreTable (unmarked marked : NumericCycleProfile) : numericMarkedReturnCoreTable unmarked marked = (
    numericMarkedSaturatedInventorySum unmarked marked (numericEquivariantMarkedReachableTable unmarked marked) ) := by sorry
end
section
variable {V : Type}
theorem publication_equivariant_value_numericMarkedSaturatedInventorySum (unmarked marked : NumericCycleProfile) (weight : (Nat → Nat) → Int) : numericMarkedSaturatedInventorySum
    unmarked marked weight = ( ((numericMarkedSaturatedInventorySupportListing unmarked marked).elements.map (fun inventory => weight inventory.val)).sum ) := by sorry
end
section
variable {V : Type}
theorem publication_equivariant_value_numericMarkedSinkInventoryConvolution (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) : numericMarkedSinkInventoryConvolution
    unmarked marked inventory = ( numericInventorySum marked (fun markedInventory => numericInventorySum unmarked (fun unmarkedInventory => (numericEquivariantBlockTable marked
    markedInventory : Int) * (numericEquivariantAcyclicTable unmarked unmarkedInventory : Int) * numericMarkedSinkInventoryCoefficient unmarked marked inventory markedInventory
    unmarkedInventory)) ) := by sorry
end
section
variable {V : Type} {P : Type p}
theorem publication_equivariant_value_numericReachedInventoryConvolution (pools selected remainder : NumericCycleProfile) (inventory : Nat → Nat) :
    numericReachedInventoryConvolution pools selected remainder inventory = ( numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory
    => (numericEquivariantReachableTable pools selected leftInventory : Int) * (numericEquivariantAcyclicTable remainder rightInventory : Int) * numericReachedInventoryCoefficient
    selected remainder inventory leftInventory rightInventory)) ) := by sorry
end
section
variable {V : Type}
theorem publication_equivariant_value_numericSourceInventoryConvolution (selected remainder : NumericCycleProfile) (inventory : Nat → Nat) : numericSourceInventoryConvolution
    selected remainder inventory = ( numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory => (numericEquivariantBlockTable selected
    leftInventory : Int) * (numericEquivariantAcyclicTable remainder rightInventory : Int) * numericSourceInventoryCoefficient selected remainder inventory leftInventory
    rightInventory)) ) := by sorry
end
theorem publication_actual_profile_fields (vertices : FiniteListing V) (permutation : LabelIso V V) : (actualPermutationNumericProfile vertices permutation).bound =
    vertices.elements.length ∧ (actualPermutationNumericProfile vertices permutation).multiplicity = PermutationOrbitInventory vertices permutation := by sorry
theorem publication_remove_cycle_fields (profile : NumericCycleProfile) (length : Nat) (positive : 0 < length) : (numericInventoryRemoveCycle profile length positive).bound =
    profile.bound ∧ (numericInventoryRemoveCycle profile length positive).multiplicity = removeOrbitInventory profile.multiplicity length := by sorry
theorem publication_remove_unit_fields (profile : NumericCycleProfile) : (numericCycleProfileRemoveUnit profile).bound = profile.bound ∧ (numericCycleProfileRemoveUnit
    profile).multiplicity = removeOrbitInventory profile.multiplicity 1 := by sorry
theorem publication_unit_pool_fields : unitPoolNumericProfile.bound = 1 ∧ unitPoolNumericProfile.multiplicity = singletonOrbitInventory 1 := by sorry
theorem publication_marked_profile_left (unmarked marked : NumericCycleProfile) (v : NumericCycleProfileVertex marked) : (numericMarkedProfileMarks unmarked marked).val (.inl v) ↔
    True := by sorry
theorem publication_marked_profile_right (unmarked marked : NumericCycleProfile) (v : NumericCycleProfileVertex unmarked) : (numericMarkedProfileMarks unmarked marked).val (.inr v)
    ↔ False := by sorry
section
variable {P : Type p}
theorem publication_saturated_reachable_pool_type {permutation : LabelIso V V} {selected : InvariantPredicate permutation} (partition : EquivariantSaturatedMarkedSinkPartition
    permutation selected) (poolPermutation : LabelIso P P) : EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation = EquivariantReachableMarkedPoolHeaderGraph
    (Quotient.mk partition.val.val) (equivariantPartitionBlockSelection partition.val selected partition.property).val permutation (equivariantPartitionBlockPermutation
    partition.val) poolPermutation := by sorry
end
theorem publication_inventory_vector_zero : ArithmeticPartitionVector 0 = Unit := by sorry
theorem publication_inventory_vector_succ (n : Nat) : ArithmeticPartitionVector (n+1) = (ArithmeticPartitionVector n × Nat) := by sorry
theorem publication_numericTableRequestStage_block (profile output : NumericCycleProfile) : numericTableRequestStage (.block profile output) = (0) := by sorry
theorem publication_numericTableRequestStage_acyclic (profile output : NumericCycleProfile) : numericTableRequestStage (.acyclic profile output) = (1) := by sorry
theorem publication_numericTableRequestStage_reachable (pools profile output : NumericCycleProfile) : numericTableRequestStage (.reachable pools profile output) = (2) := by sorry
theorem publication_numericTableRequestStage_markedAcyclic (unmarked marked output : NumericCycleProfile) : numericTableRequestStage (.markedAcyclic unmarked marked output) = (3)
    := by sorry
theorem publication_numericTableRequestStage_markedReachable (unmarked marked output : NumericCycleProfile) : numericTableRequestStage (.markedReachable unmarked marked output) =
    (4) := by sorry
theorem publication_numericTableRequestStage_fixedHeader (profile : NumericCycleProfile) : numericTableRequestStage (.fixedHeader profile) = (5) := by sorry
theorem publication_numericTableRequestWeight_block (profile output : NumericCycleProfile) : numericTableRequestWeight (.block profile output) = (numericCycleProfileWeight profile)
    := by sorry
theorem publication_numericTableRequestWeight_acyclic (profile output : NumericCycleProfile) : numericTableRequestWeight (.acyclic profile output) = (numericCycleProfileWeight
    profile) := by sorry
theorem publication_numericTableRequestWeight_reachable (pools profile output : NumericCycleProfile) : numericTableRequestWeight (.reachable pools profile output) =
    (numericCycleProfileWeight profile) := by sorry
theorem publication_numericTableRequestWeight_markedAcyclic (unmarked marked output : NumericCycleProfile) : numericTableRequestWeight (.markedAcyclic unmarked marked output) =
    (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked) := by sorry
theorem publication_numericTableRequestWeight_markedReachable (unmarked marked output : NumericCycleProfile) : numericTableRequestWeight (.markedReachable unmarked marked output) =
    (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked) := by sorry
theorem publication_numericTableRequestWeight_fixedHeader (profile : NumericCycleProfile) : numericTableRequestWeight (.fixedHeader profile) = (numericCycleProfileWeight profile)
    := by sorry
theorem publication_numericTableRequestSemantic_block (profile output : NumericCycleProfile) : numericTableRequestSemantic (.block profile output) = (numericEquivariantBlockTable
    profile output.multiplicity) := by sorry
theorem publication_numericTableRequestSemantic_acyclic (profile output : NumericCycleProfile) : numericTableRequestSemantic (.acyclic profile output) =
    (numericEquivariantAcyclicTable profile output.multiplicity) := by sorry
theorem publication_numericTableRequestSemantic_reachable (pools profile output : NumericCycleProfile) : numericTableRequestSemantic (.reachable pools profile output) =
    (numericEquivariantReachableTable pools profile output.multiplicity) := by sorry
theorem publication_numericTableRequestSemantic_markedAcyclic (unmarked marked output : NumericCycleProfile) : numericTableRequestSemantic (.markedAcyclic unmarked marked output) =
    (numericEquivariantMarkedAcyclicTable unmarked marked output.multiplicity) := by sorry
theorem publication_numericTableRequestSemantic_markedReachable (unmarked marked output : NumericCycleProfile) : numericTableRequestSemantic (.markedReachable unmarked marked
    output) = (numericEquivariantMarkedReachableTable unmarked marked output.multiplicity) := by sorry
theorem publication_numericTableRequestSemantic_fixedHeader (profile : NumericCycleProfile) : numericTableRequestSemantic (.fixedHeader profile) = (numericFixedHeaderTable profile)
    := by sorry
end PublicationEquivariantSystem

/-! Cycle-partition Burnside sums, actual S/W/R and both exit fixed
populations, exact class weights and permitted invariant-loop factors. -/
section PublicationEquivariantBurnside
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
section
variable {V : Type u} {W : Type w}
def LabelIso.symm (iso : LabelIso V W) : LabelIso W V where
  forward := iso.backward
  backward := iso.forward
  left_inverse := iso.right_inverse
  right_inverse := iso.left_inverse
end
section
variable {V : Type u} {W : Type w} {U : Type z}
def LabelIso.trans (first : LabelIso V W) (second : LabelIso W U) : LabelIso V U where
  forward := fun v => second.forward (first.forward v)
  backward := fun v => first.backward (second.backward v)
  left_inverse := by
    intro v
    rw [second.left_inverse, first.left_inverse]
  right_inverse := by
    intro v
    rw [first.right_inverse, second.right_inverse]
end
section
variable {V : Type u} {W : Type w}
def GraphIso.symm {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) : GraphIso F E where
  forward := iso.backward
  backward := iso.forward
  left_inverse := iso.right_inverse
  right_inverse := iso.left_inverse
  edge_iff := by
    intro a b
    have h := (iso.edge_iff (iso.backward a) (iso.backward b)).symm
    simpa only [iso.right_inverse] using h
end
section
variable {V : Type u} {W : Type w}
def GraphIso.trans {U : Type u} {E : V → V → Prop} {F : W → W → Prop}
    {G : U → U → Prop} (first : GraphIso E F) (second : GraphIso F G) : GraphIso E G where
  forward := fun v => second.forward (first.forward v)
  backward := fun w => first.backward (second.backward w)
  left_inverse := by
    intro v
    rw [second.left_inverse, first.left_inverse]
  right_inverse := by
    intro w
    rw [first.right_inverse, second.right_inverse]
  edge_iff := fun a b => (first.edge_iff a b).trans (second.edge_iff _ _)
end
section
variable {V : Type u} {W : Type w}
def transportedRelation (iso : LabelIso V W) (E : V → V → Prop) (a b : W) : Prop :=
  E (iso.backward a) (iso.backward b)
end
section
variable {V : Type u}
def RootedRelabelingStable (root : V) (family : (V → V → Prop) → Prop) : Prop :=
  ∀ labels : RootFixingLabelIso root, ∀ edges, family edges → family (transportedRelation labels.val edges)
end
section
variable {V : Type u}
theorem publication_finite_markedComplementListing (vertices : FiniteListing V) (marked : V → Prop) : Nonempty (FiniteListing ({vertex // ¬ marked vertex})) := by sorry
noncomputable def markedComplementListing (vertices : FiniteListing V) (marked : V → Prop) : FiniteListing ({vertex // ¬ marked vertex}) := Classical.choice (publication_finite_markedComplementListing vertices marked)
theorem publication_complete_markedComplementListing (vertices : FiniteListing V) (marked : V → Prop) : (markedComplementListing vertices marked).elements.Nodup ∧ ∀ a, a ∈
    (markedComplementListing vertices marked).elements := by sorry
end
section
variable {V : Type u}
theorem publication_finite_labelIsoListing (vertices : FiniteListing V) : Nonempty (FiniteListing ((LabelIso V V))) := by sorry
noncomputable def labelIsoListing (vertices : FiniteListing V) : FiniteListing ((LabelIso V V)) := Classical.choice (publication_finite_labelIsoListing vertices)
theorem publication_complete_labelIsoListing (vertices : FiniteListing V) : (labelIsoListing vertices).elements.Nodup ∧ ∀ a, a ∈ (labelIsoListing vertices).elements := by sorry
end
section
variable {V : Type u} {W : Type w} {A : Type z}
noncomputable def permutationCycleInventoryWeight (vertices : FiniteListing V) (inventory : Nat → Nat) : Nat :=
  (tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) inventory).elements.length
end
section
variable {V : Type u} {I : Type v}
def complementInvariantPredicate (permutation : LabelIso V V) (predicate : InvariantPredicate permutation) :
    InvariantPredicate permutation := ⟨fun v => ¬ predicate.val v,
      fun v => ⟨fun missing next => missing ((predicate.property v).mpr next),
        fun missing before => missing ((predicate.property v).mp before)⟩⟩
end
section
variable {V : Type u} {W : Type w}
theorem label_iso_injective (iso : LabelIso V W) {a b : V} (same : iso.forward a = iso.forward b) : a = b := by sorry
end
section
variable {V : Type u}
def fixedMarkedPredicate (permutation : LabelIso V V) (marked : V → Prop)
    (fixed : ∀ vertex, marked vertex → permutation.forward vertex = vertex) :
    InvariantPredicate permutation :=
  ⟨marked, fun vertex => by
    constructor
    · intro selected
      rw [fixed vertex selected]
      exact selected
    · intro selected
      have nextFixed := fixed (permutation.forward vertex) selected
      have same : permutation.forward vertex = vertex := label_iso_injective permutation nextFixed
      exact same ▸ selected⟩
end
section
variable {V : Type u} {I : Type v}
def invariantSubsetPermutation (permutation : LabelIso V V) (predicate : InvariantPredicate permutation) :
    LabelIso {v // predicate.val v} {v // predicate.val v} where
  forward := fun v => ⟨permutation.forward v.val, (predicate.property v.val).mp v.property⟩
  backward := fun v => ⟨permutation.backward v.val, (predicate.property (permutation.backward v.val)).mpr
    ((permutation.right_inverse v.val).symm ▸ v.property)⟩
  left_inverse := fun v => Subtype.ext (permutation.left_inverse v.val)
  right_inverse := fun v => Subtype.ext (permutation.right_inverse v.val)
end
section
variable {V : Type u}
def markedComplementPermutation (permutation : LabelIso V V) (marked : V → Prop)
    (fixed : ∀ vertex, marked vertex → permutation.forward vertex = vertex) :
    LabelIso {vertex // ¬ marked vertex} {vertex // ¬ marked vertex} :=
  invariantSubsetPermutation permutation
    (complementInvariantPredicate permutation (fixedMarkedPredicate permutation marked fixed))
end
section
variable {V : Type u}
noncomputable def markedPermutationInventory (vertices : FiniteListing V) (marked : V → Prop)
    (permutation : LabelIso V V) (fixed : ∀ vertex, marked vertex → permutation.forward vertex = vertex) :
    Nat → Nat :=
  PermutationOrbitInventory (markedComplementListing vertices marked)
    (markedComplementPermutation permutation marked fixed)
end
section
variable {V : Type u}
theorem rootFixingMarkedPoints (root : V) (labels : RootFixingLabelIso root) : ∀ vertex, vertex = root → labels.val.forward vertex = vertex := by sorry
end
section
variable {V : Type u}
noncomputable def rootFixingCycleInventory (vertices : FiniteListing V) (root : V)
    (labels : RootFixingLabelIso root) : Nat → Nat :=
  markedPermutationInventory vertices (fun vertex => vertex = root) labels.val (rootFixingMarkedPoints root labels)
end
section
variable {V : Type u}
abbrev RootFixingCycleClass (vertices : FiniteListing V) (root : V) :=
  FiniteTagImage (rootFixingCycleInventory vertices root)
end
section
variable {V : Type u}
theorem publication_finite_rootedGraphInvariantListing (vertices : FiniteListing V) (family : (V → V → Prop) → Prop) (labels : LabelIso V V) : Nonempty (FiniteListing ({graph :
    {edges // family edges} // PermutationInvariant labels graph.val})) := by sorry
noncomputable def rootedGraphInvariantListing (vertices : FiniteListing V)
    (family : (V → V → Prop) → Prop) (labels : LabelIso V V) : FiniteListing ({graph : {edges // family edges} // PermutationInvariant labels graph.val}) := Classical.choice (publication_finite_rootedGraphInvariantListing vertices family labels)
theorem publication_complete_rootedGraphInvariantListing (vertices : FiniteListing V) (family : (V → V → Prop) → Prop) (labels : LabelIso V V) : (rootedGraphInvariantListing
    vertices family labels).elements.Nodup ∧ ∀ a, a ∈ (rootedGraphInvariantListing vertices family labels).elements := by sorry
end
section
variable {V : Type u}
noncomputable def rootFixingCycleClassFixedCount (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (cycleClass : RootFixingCycleClass vertices root) : Nat :=
  (rootedGraphInvariantListing vertices family
    (finiteTagImageRepresentative (rootFixingCycleInventory vertices root) cycleClass).val).elements.length
end
section
variable {X : Type u} {V : Type} {P : Type p}
theorem actual_permutation_numeric_profile_weight (vertices : FiniteListing X) (permutation : LabelIso X X) : numericCycleProfileWeight (actualPermutationNumericProfile vertices
    permutation) = vertices.elements.length := by sorry
end
section
variable {V : Type u}
noncomputable def actualCyclePartition (vertices : FiniteListing V) (permutation : LabelIso V V) :
    CyclePartition vertices.elements.length :=
  let profile := actualPermutationNumericProfile vertices permutation
  ⟨profile.multiplicity, profile.zero, profile.outside,
    actual_permutation_numeric_profile_weight vertices permutation⟩
end
section
variable {V : Type u}
theorem cycle_partition_numeric_profile_weight (size : Nat) (partition : CyclePartition size) : numericCycleProfileWeight (cyclePartitionNumericProfile size partition) = size := by
    sorry
end
section
variable {X : Type u} {A : Type w}
theorem finite_tag_image_representative_tag (tag : X → A) (image : FiniteTagImage tag) : tag (finiteTagImageRepresentative tag image) = image.val := by sorry
end
section
variable {V : Type u}
noncomputable def extendMarkedComplementLabels (marked : V → Prop)
    (labels : LabelIso {vertex // ¬ marked vertex} {vertex // ¬ marked vertex}) : LabelIso V V := by
  classical
  exact {
    forward := fun vertex => if selected : marked vertex then vertex else (labels.forward ⟨vertex, selected⟩).val
    backward := fun vertex => if selected : marked vertex then vertex else (labels.backward ⟨vertex, selected⟩).val
    left_inverse := by
      intro vertex
      by_cases selected : marked vertex
      · simp only [dif_pos selected]
      · have imageUnmarked := (labels.forward ⟨vertex, selected⟩).property
        simp only [dif_neg selected, dif_neg imageUnmarked]
        exact congrArg Subtype.val (labels.left_inverse ⟨vertex, selected⟩)
    right_inverse := by
      intro vertex
      by_cases selected : marked vertex
      · simp only [dif_pos selected]
      · have imageUnmarked := (labels.backward ⟨vertex, selected⟩).property
        simp only [dif_neg selected, dif_neg imageUnmarked]
        exact congrArg Subtype.val (labels.right_inverse ⟨vertex, selected⟩) }
end
section
variable {V : Type u} {W : Type w} {U : Type z}
def finLabelIso {first second : Nat} (same : first = second) : LabelIso (Fin first) (Fin second) where
  forward := Fin.cast same
  backward := Fin.cast same.symm
  left_inverse := fun _ => Fin.ext rfl
  right_inverse := fun _ => Fin.ext rfl
end
section
variable {V : Type u} {W : Type w} {U : Type z}
noncomputable def listingLabelIso (listing : FiniteListing V) : LabelIso V (Fin listing.elements.length) := by
  classical
  exact {
    forward := fun v => ⟨listing.elements.idxOf v, List.idxOf_lt_length_of_mem (listing.complete v)⟩
    backward := fun i => listing.elements[i.val]'i.isLt
    left_inverse := fun v => List.getElem_idxOf (List.idxOf_lt_length_of_mem (listing.complete v))
    right_inverse := fun i => Fin.ext (listing.nodup.idxOf_getElem i.val i.isLt) }
end
section
variable {V : Type u} {W : Type w} {U : Type z}
noncomputable def equalSizeLabelIso (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) : LabelIso V W :=
  (listingLabelIso source).trans ((finLabelIso same).trans (listingLabelIso target).symm)
end
section

theorem numeric_cycle_profile_vertex_weight (profile : NumericCycleProfile) : (numericCycleProfileVertexListing profile).elements.length = numericCycleProfileWeight profile := by
    sorry
end
section
variable {V : Type u}
noncomputable def cycleProfileCoordinates (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = vertices.elements.length) :
    LabelIso V (NumericCycleProfileVertex profile) :=
  equalSizeLabelIso vertices (numericCycleProfileVertexListing profile)
    (size.symm.trans (numeric_cycle_profile_vertex_weight profile).symm)
end
section
variable {V : Type u}
noncomputable def realizeCycleProfile (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = vertices.elements.length) : LabelIso V V :=
  (cycleProfileCoordinates vertices profile size).trans
    ((numericCycleProfilePermutation profile).trans (cycleProfileCoordinates vertices profile size).symm)
end
section
variable {V : Type u}
noncomputable def realizeMarkedCycleProfile (vertices : FiniteListing V) (marked : V → Prop)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = (markedComplementListing vertices marked).elements.length) :
    LabelIso V V :=
  extendMarkedComplementLabels marked (realizeCycleProfile (markedComplementListing vertices marked) profile size)
end
section
variable {V : Type u}
theorem realized_marked_cycle_profile_fixed (vertices : FiniteListing V) (marked : V → Prop) (profile : NumericCycleProfile) (size : numericCycleProfileWeight profile =
    (markedComplementListing vertices marked).elements.length) : ∀ vertex, marked vertex → (realizeMarkedCycleProfile vertices marked profile size).forward vertex = vertex := by
    sorry
end
section
variable {V : Type u}
noncomputable def realizeRootFixingCycleProfile (vertices : FiniteListing V) (root : V)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) :
    RootFixingLabelIso root :=
  ⟨realizeMarkedCycleProfile vertices (fun vertex => vertex = root) profile size,
    realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root) profile size root rfl⟩
end
section
variable {V : Type u}
theorem realized_root_fixing_cycle_profile_inventory (vertices : FiniteListing V) (root : V) (profile : NumericCycleProfile) (size : numericCycleProfileWeight profile =
    (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) : rootFixingCycleInventory vertices root (realizeRootFixingCycleProfile vertices root profile
    size) = profile.multiplicity := by sorry
end
section
variable {V : Type u}
noncomputable def rootFixingCycleClassPartitionLabels (vertices : FiniteListing V) (root : V) :
    LabelIso (RootFixingCycleClass vertices root)
      (CyclePartition (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) where
  forward cycleClass := actualCyclePartition (markedComplementListing vertices (fun vertex => vertex = root))
    (markedComplementPermutation
      (finiteTagImageRepresentative (rootFixingCycleInventory vertices root) cycleClass).val
      (fun vertex => vertex = root)
      (rootFixingMarkedPoints root
        (finiteTagImageRepresentative (rootFixingCycleInventory vertices root) cycleClass)))
  backward partition := ⟨partition.val,
    realizeRootFixingCycleProfile vertices root (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition),
    realized_root_fixing_cycle_profile_inventory vertices root (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition)⟩
  left_inverse := by
    intro cycleClass
    apply Subtype.ext
    exact finite_tag_image_representative_tag (rootFixingCycleInventory vertices root) cycleClass
  right_inverse := by
    intro partition
    apply Subtype.ext
    exact finite_tag_image_representative_tag (rootFixingCycleInventory vertices root) _
end
section
variable {V : Type u}
noncomputable def rootFixingCyclePartitionFixedCount (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop)
    (partition : CyclePartition (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) : Nat :=
  rootFixingCycleClassFixedCount vertices root family
    ((rootFixingCycleClassPartitionLabels vertices root).backward partition)
end
section
variable {V : Type u}
theorem publication_finite_rootFixingCyclePartitionListing (vertices : FiniteListing V) (root : V) : Nonempty (FiniteListing ((CyclePartition (markedComplementListing vertices (fun
    vertex => vertex = root)).elements.length))) := by sorry
noncomputable def rootFixingCyclePartitionListing (vertices : FiniteListing V) (root : V) : FiniteListing ((CyclePartition (markedComplementListing vertices (fun vertex => vertex = root)).elements.length)) := Classical.choice (publication_finite_rootFixingCyclePartitionListing vertices root)
theorem publication_complete_rootFixingCyclePartitionListing (vertices : FiniteListing V) (root : V) : (rootFixingCyclePartitionListing vertices root).elements.Nodup ∧ ∀ a, a ∈
    (rootFixingCyclePartitionListing vertices root).elements := by sorry
end
section
variable {V : Type u}
theorem publication_finite_rootedGraphFamilyOrbitListing (vertices : FiniteListing V) (root : V) (family : (V → V → Prop) → Prop) : Nonempty (FiniteListing ((Quotient
    (rootedFamilySetoid root family)))) := by sorry
noncomputable def rootedGraphFamilyOrbitListing (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) : FiniteListing ((Quotient (rootedFamilySetoid root family))) := Classical.choice (publication_finite_rootedGraphFamilyOrbitListing vertices root family)
theorem publication_complete_rootedGraphFamilyOrbitListing (vertices : FiniteListing V) (root : V) (family : (V → V → Prop) → Prop) : (rootedGraphFamilyOrbitListing vertices root
    family).elements.Nodup ∧ ∀ a, a ∈ (rootedGraphFamilyOrbitListing vertices root family).elements := by sorry
end
section
variable {V : Type u}
theorem rooted_graph_cycle_partition_burnside (vertices : FiniteListing V) (root : V) (family : (V → V → Prop) → Prop) (stable : RootedRelabelingStable root family) :
    (rootedGraphFamilyOrbitListing vertices root family).elements.length = ((rootFixingCyclePartitionListing vertices root).elements.map (fun partition =>
    permutationCycleInventoryWeight (markedComplementListing vertices (fun vertex => vertex = root)) partition.val * rootFixingCyclePartitionFixedCount vertices root family
    partition)).sum / Factorial (vertices.elements.length - 1) := by sorry
end
section
variable {V : Type u}
abbrev RootExitFixingLabelIso (root exit : V) :=
  {labels : LabelIso V V // labels.forward root = root ∧ labels.forward exit = exit}
end
section
variable {V : Type u}
def RootExitRelabelingStable (root exit : V) (family : (V → V → Prop) → Prop) : Prop :=
  ∀ labels : RootExitFixingLabelIso root exit, ∀ edges, family edges → family (transportedRelation labels.val edges)
end
section
variable {V : Type u}
theorem rootExitFixingMarkedPoints (root exit : V) (labels : RootExitFixingLabelIso root exit) : ∀ vertex, vertex = root ∨ vertex = exit → labels.val.forward vertex = vertex := by
    sorry
end
section
variable {V : Type u}
noncomputable def rootExitFixingCycleInventory (vertices : FiniteListing V) (root exit : V)
    (labels : RootExitFixingLabelIso root exit) : Nat → Nat :=
  markedPermutationInventory vertices (fun vertex => vertex = root ∨ vertex = exit)
    labels.val (rootExitFixingMarkedPoints root exit labels)
end
section
variable {V : Type u}
abbrev RootExitFixingCycleClass (vertices : FiniteListing V) (root exit : V) :=
  FiniteTagImage (rootExitFixingCycleInventory vertices root exit)
end
section
variable {V : Type u}
noncomputable def rootExitFixingCycleClassFixedCount (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) (cycleClass : RootExitFixingCycleClass vertices root exit) : Nat :=
  (rootedGraphInvariantListing vertices family
    (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass).val).elements.length
end
section
variable {V : Type u}
noncomputable def realizeRootExitFixingCycleProfile (vertices : FiniteListing V) (root exit : V)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile =
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) :
    RootExitFixingLabelIso root exit :=
  ⟨realizeMarkedCycleProfile vertices (fun vertex => vertex = root ∨ vertex = exit) profile size,
    realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root ∨ vertex = exit)
      profile size root (Or.inl rfl),
    realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root ∨ vertex = exit)
      profile size exit (Or.inr rfl)⟩
end
section
variable {V : Type u}
theorem realized_root_exit_fixing_cycle_profile_inventory (vertices : FiniteListing V) (root exit : V) (profile : NumericCycleProfile) (size : numericCycleProfileWeight profile =
    (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) : rootExitFixingCycleInventory vertices root exit
    (realizeRootExitFixingCycleProfile vertices root exit profile size) = profile.multiplicity := by sorry
end
section
variable {V : Type u}
noncomputable def rootExitFixingCycleClassPartitionLabels (vertices : FiniteListing V) (root exit : V) :
    LabelIso (RootExitFixingCycleClass vertices root exit)
      (CyclePartition (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) where
  forward cycleClass := actualCyclePartition
    (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit))
    (markedComplementPermutation
      (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass).val
      (fun vertex => vertex = root ∨ vertex = exit)
      (rootExitFixingMarkedPoints root exit
        (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass)))
  backward partition := ⟨partition.val,
    realizeRootExitFixingCycleProfile vertices root exit (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition),
    realized_root_exit_fixing_cycle_profile_inventory vertices root exit (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition)⟩
  left_inverse := by
    intro cycleClass
    apply Subtype.ext
    exact finite_tag_image_representative_tag (rootExitFixingCycleInventory vertices root exit) cycleClass
  right_inverse := by
    intro partition
    apply Subtype.ext
    exact finite_tag_image_representative_tag (rootExitFixingCycleInventory vertices root exit) _
end
section
variable {V : Type u}
noncomputable def rootExitFixingCyclePartitionFixedCount (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop)
    (partition : CyclePartition
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) : Nat :=
  rootExitFixingCycleClassFixedCount vertices root exit family
    ((rootExitFixingCycleClassPartitionLabels vertices root exit).backward partition)
end
section
variable {V : Type u}
theorem publication_finite_rootExitFixingCyclePartitionListing (vertices : FiniteListing V) (root exit : V) : Nonempty (FiniteListing ((CyclePartition (markedComplementListing
    vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length))) := by sorry
noncomputable def rootExitFixingCyclePartitionListing (vertices : FiniteListing V) (root exit : V) : FiniteListing ((CyclePartition
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length)) := Classical.choice (publication_finite_rootExitFixingCyclePartitionListing vertices root exit)
theorem publication_complete_rootExitFixingCyclePartitionListing (vertices : FiniteListing V) (root exit : V) : (rootExitFixingCyclePartitionListing vertices root
    exit).elements.Nodup ∧ ∀ a, a ∈ (rootExitFixingCyclePartitionListing vertices root exit).elements := by sorry
end
section
variable {V : Type u} {W : Type w}
def RootExitIsomorphic (root exit : V) (edges target : V → V → Prop) : Prop :=
  ∃ labels : GraphIso edges target, labels.forward root = root ∧ labels.forward exit = exit
end
section
variable {V : Type u} {W : Type w}
theorem root_exit_iso_refl (root exit : V) (edges : V → V → Prop) : RootExitIsomorphic root exit edges edges := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem root_exit_iso_symm {root exit : V} {edges target : V → V → Prop} (related : RootExitIsomorphic root exit edges target) : RootExitIsomorphic root exit target edges := by
    sorry
end
section
variable {V : Type u} {W : Type w}
theorem root_exit_iso_trans {root exit : V} {edges middle target : V → V → Prop} (first : RootExitIsomorphic root exit edges middle) (second : RootExitIsomorphic root exit middle
    target) : RootExitIsomorphic root exit edges target := by sorry
end
section
variable {V : Type u} {W : Type w}
def rootExitFamilySetoid (root exit : V) (family : (V → V → Prop) → Prop) : Setoid {edges // family edges} where
  r := fun first second => RootExitIsomorphic root exit first.val second.val
  iseqv := ⟨fun graph => root_exit_iso_refl root exit graph.val, root_exit_iso_symm, root_exit_iso_trans⟩
end
section
variable {V : Type u}
theorem publication_finite_rootExitGraphFamilyOrbitListing (vertices : FiniteListing V) (root exit : V) (family : (V → V → Prop) → Prop) : Nonempty (FiniteListing ((Quotient
    (rootExitFamilySetoid root exit family)))) := by sorry
noncomputable def rootExitGraphFamilyOrbitListing (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) : FiniteListing ((Quotient (rootExitFamilySetoid root exit family))) := Classical.choice (publication_finite_rootExitGraphFamilyOrbitListing vertices root exit family)
theorem publication_complete_rootExitGraphFamilyOrbitListing (vertices : FiniteListing V) (root exit : V) (family : (V → V → Prop) → Prop) : (rootExitGraphFamilyOrbitListing
    vertices root exit family).elements.Nodup ∧ ∀ a, a ∈ (rootExitGraphFamilyOrbitListing vertices root exit family).elements := by sorry
end
section
variable {V : Type u}
theorem root_exit_graph_cycle_partition_burnside (vertices : FiniteListing V) (root exit : V) (away : exit ≠ root) (family : (V → V → Prop) → Prop) (stable :
    RootExitRelabelingStable root exit family) : (rootExitGraphFamilyOrbitListing vertices root exit family).elements.length = ((rootExitFixingCyclePartitionListing vertices root
    exit).elements.map (fun partition => permutationCycleInventoryWeight (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)) partition.val *
    rootExitFixingCyclePartitionFixedCount vertices root exit family partition)).sum / Factorial (vertices.elements.length - 2) := by sorry
end
section
variable {V : Type u}
theorem rooted_reducible_family_stable (vertices : FiniteListing V) (root : V) : RootedRelabelingStable root (RootedReducible root) := by sorry
end
section
variable {V : Type u}
theorem rooted_source_family_stable (vertices : FiniteListing V) (root : V) : RootedRelabelingStable root (RootedSource root) := by sorry
end
section
variable {V : Type u}
theorem strong_rooted_family_stable (vertices : FiniteListing V) (root : V) : RootedRelabelingStable root (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root) :=
    by sorry
end
section
variable {V : Type u}
theorem rooted_exit_family_stable (vertices : FiniteListing V) (root exit : V) : RootExitRelabelingStable root exit (RootedExit root exit) := by sorry
end
section
variable {V : Type u}
theorem rooted_source_sink_family_stable (vertices : FiniteListing V) (root sink : V) : RootExitRelabelingStable root sink (RootedSourceSink root sink) := by sorry
end
section
variable {V : Type u}
theorem rooted_loopless_family_stable (root : V) (family : (V → V → Prop) → Prop) (stable : RootedRelabelingStable root family) : RootedRelabelingStable root (fun edges => Loopless
    edges ∧ family edges) := by sorry
end
section
variable {V : Type u}
theorem root_exit_loopless_family_stable (root exit : V) (family : (V → V → Prop) → Prop) (stable : RootExitRelabelingStable root exit family) : RootExitRelabelingStable root exit
    (fun edges => Loopless edges ∧ family edges) := by sorry
end
section
variable {V : Type u}
theorem publication_finite_rootFixingLabelIsoListing (vertices : FiniteListing V) (root : V) : Nonempty (FiniteListing ((RootFixingLabelIso root))) := by sorry
noncomputable def rootFixingLabelIsoListing (vertices : FiniteListing V) (root : V) : FiniteListing ((RootFixingLabelIso root)) := Classical.choice (publication_finite_rootFixingLabelIsoListing vertices root)
theorem publication_complete_rootFixingLabelIsoListing (vertices : FiniteListing V) (root : V) : (rootFixingLabelIsoListing vertices root).elements.Nodup ∧ ∀ a, a ∈
    (rootFixingLabelIsoListing vertices root).elements := by sorry
end
section
variable {V : Type u}
theorem actual_simple_reducible_burnside_factorial_average (vertices : FiniteListing V) (root : V) : finiteCardinality (simple_orbits_finite vertices.elements vertices.complete
    root) = ((rootFixingLabelIsoListing vertices root).elements.map (fun labels => (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible root edges)
    labels.val).elements.length)).sum / Factorial (vertices.elements.length - 1) := by sorry
end
section
variable {V : Type u}
theorem actual_loopless_source_burnside_factorial_average (vertices : FiniteListing V) (root : V) : (rootedGraphFamilyOrbitListing vertices root (fun edges => Loopless edges ∧
    RootedSource root edges)).elements.length = ((rootFixingLabelIsoListing vertices root).elements.map (fun labels => (rootedGraphInvariantListing vertices (fun edges => Loopless
    edges ∧ RootedSource root edges) labels.val).elements.length)).sum / Factorial (vertices.elements.length - 1) := by sorry
end
section
variable {V : Type u}
theorem actual_strong_rooted_burnside_factorial_average (vertices : FiniteListing V) (root : V) : (rootedGraphFamilyOrbitListing vertices root (fun edges => Strong edges ∧ Loopless
    edges ∧ T1T2Collapse edges root)).elements.length = ((rootFixingLabelIsoListing vertices root).elements.map (fun labels => (rootedGraphInvariantListing vertices (fun edges =>
    Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root) labels.val).elements.length)).sum / Factorial (vertices.elements.length - 1) := by sorry
end
section
variable {V : Type u} {W : Type w}
def GraphIso.refl (E : V → V → Prop) : GraphIso E E where
  forward := id
  backward := id
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl
  edge_iff := fun _ _ => Iff.rfl
end
section
variable {V : Type u} {W : Type w}
def graphFamilyPlainSetoid (family : (V → V → Prop) → Prop) : Setoid {edges // family edges} where
  r := fun first second => Nonempty (GraphIso first.val second.val)
  iseqv := ⟨fun graph => ⟨GraphIso.refl graph.val⟩,
    fun ⟨labels⟩ => ⟨labels.symm⟩,
    fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩
end
section
variable {V : Type u} {W : Type w}
theorem publication_finite_graphFamilyPlainOrbitListing (vertices : FiniteListing V) (family : (V → V → Prop) → Prop) : Nonempty (FiniteListing ((Quotient (graphFamilyPlainSetoid
    family)))) := by sorry
noncomputable def graphFamilyPlainOrbitListing (vertices : FiniteListing V)
    (family : (V → V → Prop) → Prop) : FiniteListing ((Quotient (graphFamilyPlainSetoid family))) := Classical.choice (publication_finite_graphFamilyPlainOrbitListing vertices family)
theorem publication_complete_graphFamilyPlainOrbitListing (vertices : FiniteListing V) (family : (V → V → Prop) → Prop) : (graphFamilyPlainOrbitListing vertices
    family).elements.Nodup ∧ ∀ a, a ∈ (graphFamilyPlainOrbitListing vertices family).elements := by sorry
end
section
variable {V : Type u}
theorem actual_loopless_source_plain_burnside_factorial_average (vertices : FiniteListing V) (root : V) : (graphFamilyPlainOrbitListing vertices (fun edges => Loopless edges ∧
    RootedSource root edges)).elements.length = ((rootFixingLabelIsoListing vertices root).elements.map (fun labels => (rootedGraphInvariantListing vertices (fun edges => Loopless
    edges ∧ RootedSource root edges) labels.val).elements.length)).sum / Factorial (vertices.elements.length - 1) := by sorry
end
section
variable {V : Type u}
theorem publication_finite_rootExitFixingLabelIsoListing (vertices : FiniteListing V) (root exit : V) : Nonempty (FiniteListing ((RootExitFixingLabelIso root exit))) := by sorry
noncomputable def rootExitFixingLabelIsoListing (vertices : FiniteListing V) (root exit : V) : FiniteListing ((RootExitFixingLabelIso root exit)) := Classical.choice (publication_finite_rootExitFixingLabelIsoListing vertices root exit)
theorem publication_complete_rootExitFixingLabelIsoListing (vertices : FiniteListing V) (root exit : V) : (rootExitFixingLabelIsoListing vertices root exit).elements.Nodup ∧ ∀ a, a
    ∈ (rootExitFixingLabelIsoListing vertices root exit).elements := by sorry
end
section
variable {V : Type u}
theorem actual_rooted_exit_burnside_factorial_average (vertices : FiniteListing V) (root exit : V) (away : exit ≠ root) : (rootExitGraphFamilyOrbitListing vertices root exit (fun
    edges => Loopless edges ∧ RootedExit root exit edges)).elements.length = ((rootExitFixingLabelIsoListing vertices root exit).elements.map (fun labels =>
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit root exit edges) labels.val).elements.length)).sum / Factorial (vertices.elements.length - 2) :=
    by sorry
end
section
variable {V : Type u}
theorem actual_source_sink_burnside_factorial_average (vertices : FiniteListing V) (root sink : V) (away : sink ≠ root) : (rootExitGraphFamilyOrbitListing vertices root sink (fun
    edges => Loopless edges ∧ RootedSourceSink root sink edges)).elements.length = ((rootExitFixingLabelIsoListing vertices root sink).elements.map (fun labels =>
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root sink edges) labels.val).elements.length)).sum / Factorial (vertices.elements.length -
    2) := by sorry
end
section
variable {V : Type u}
theorem actual_source_sink_plain_burnside_factorial_average (vertices : FiniteListing V) (root sink : V) (away : sink ≠ root) : (graphFamilyPlainOrbitListing vertices (fun edges =>
    Loopless edges ∧ RootedSourceSink root sink edges)).elements.length = ((rootExitFixingLabelIsoListing vertices root sink).elements.map (fun labels =>
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root sink edges) labels.val).elements.length)).sum / Factorial (vertices.elements.length -
    2) := by sorry
end
section
variable {V : Type u}
def fixedRootComplementPredicate (permutation : LabelIso V V) (header : V) (fixed : permutation.forward header = header) :
    InvariantPredicate permutation := ⟨fun v => v ≠ header, fun _v =>
      ⟨fun missing returned => missing (label_iso_injective permutation (returned.trans fixed.symm)),
        fun missing same => missing ((congrArg permutation.forward same).trans fixed)⟩⟩
end
section
variable {V : Type u}
def fixedRootComplementPermutation (permutation : LabelIso V V) (header : V) (fixed : permutation.forward header = header) :
    LabelIso (RootComplement header) (RootComplement header) :=
  invariantSubsetPermutation permutation (fixedRootComplementPredicate permutation header fixed)
end
section
variable {V : Type u}
theorem actual_source_numeric_fixed_count {X : Type} (vertices : FiniteListing X) (root : X) (permutation : LabelIso X X) (fixed : permutation.forward root = root) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges) permutation).elements.length : Int) = numericInventorySum
    (actualPermutationNumericProfile (subtypeListing vertices (fun vertex => vertex ≠ root)) (fixedRootComplementPermutation permutation root fixed)) (fun inventory =>
    (numericEquivariantReachableTable (actualPermutationNumericProfile unitListing sourceRootPoolPermutation) (actualPermutationNumericProfile (subtypeListing vertices (fun vertex
    => vertex ≠ root)) (fixedRootComplementPermutation permutation root fixed)) inventory : Int)) := by sorry
end
section
variable {V : Type u}
theorem actual_strong_rooted_numeric_fixed_count (vertices : FiniteListing V) (root : V) (permutation : LabelIso V V) (fixed : permutation.forward root = root) :
    (rootedGraphInvariantListing vertices (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root) permutation).elements.length = numericFixedHeaderTable
    (actualPermutationNumericProfile (subtypeListing vertices (fun vertex => vertex ≠ root)) (fixedRootComplementPermutation permutation root fixed)) := by sorry
end
section

theorem publication_finite_numericCycleSelectionVectorListing (profile : NumericCycleProfile) : Nonempty (FiniteListing ((NumericCycleSelectionVector profile))) := by sorry
noncomputable def numericCycleSelectionVectorListing (profile : NumericCycleProfile) : FiniteListing ((NumericCycleSelectionVector profile)) := Classical.choice (publication_finite_numericCycleSelectionVectorListing profile)
theorem publication_complete_numericCycleSelectionVectorListing (profile : NumericCycleProfile) : (numericCycleSelectionVectorListing profile).elements.Nodup ∧ ∀ a, a ∈
    (numericCycleSelectionVectorListing profile).elements := by sorry
end
section

abbrev numericFixedRootProfile := unitPoolNumericProfile
end
section

def numericRootPoolProfile (selected : NumericCycleProfile) : NumericCycleProfile :=
  numericCycleProfileSum numericFixedRootProfile selected
end
section

noncomputable def numericRootedFixedProfileTerm (selected remainder : NumericCycleProfile) : Int :=
  (numericFixedHeaderTable selected : Int) *
    numericInventorySum remainder (fun inventory =>
      (numericEquivariantReachableTable (numericRootPoolProfile selected) remainder inventory : Int))
end
section

noncomputable def numericRootedFixedTable (profile : NumericCycleProfile) : Int :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    numericCycleSelectionBinomial profile selected *
      numericRootedFixedProfileTerm (numericCycleSelectedProfile profile selected)
        (numericCycleRemainderProfile profile selected))).sum
end
section

theorem actual_rooted_fixed_numeric_vector_count {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation).elements.length : Int) = numericRootedFixedTable
    (actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ h)) (fixedRootComplementPermutation permutation h fixed)) := by sorry
end
section
variable {V : Type u} {I : Type v} {P : Type p}
abbrev EquivariantReachableSinkPoolHeaderGraph (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  EquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation poolPermutation ×
    InvariantPredicate tailPermutation
end
section
variable {V : Type u}
def ReachesSelected (edges : V → V → Prop) (selected : V → Prop) (vertex : V) : Prop :=
  ∃ target, selected target ∧ Reach edges vertex target
end
section
variable {V : Type u} {C : Type v} {P : Type p}
def HeaderCoReaches (owner : V → C) (edges : V → C → Prop) (selected : C → Prop) : C → Prop :=
  ReachesSelected (headerCondensation owner edges) selected
end
section
variable {V : Type u} {C : Type v}
abbrev ReachablePoolHeaderGraph (P : Type p) (owner : V → C) :=
  {graph : PoolHeaderGraph P owner // ∀ head, PoolHeaderReached graph head}
end
section
variable {V : Type u} {C : Type v} {P : Type p}
abbrev ReachableSinkPoolHeaderGraph (P : Type p) (owner : V → C) :=
  ReachablePoolHeaderGraph P owner × (V → Prop)
end
section
variable {V : Type u} {C : Type v} {P : Type p}
def headerSinkTargets (owner : V → C) (sinks : V → Prop) (head : C) : Prop :=
  ∃ tail, owner tail = head ∧ sinks tail
end
section
variable {V : Type u} {C : Type v} {P : Type p}
def SinkPoolCoReached {owner : V → C} (graph : ReachableSinkPoolHeaderGraph P owner) (head : C) : Prop :=
  HeaderCoReaches owner graph.fst.val.fst.val (headerSinkTargets owner graph.snd) head
end
section
variable {V : Type u} {I : Type v} {P : Type p}
def equivariantSinkPoolBase {owner : V → I} {tailPermutation : LabelIso V V}
    {headPermutation : LabelIso I I} {poolPermutation : LabelIso P P}
    (graph : EquivariantReachableSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) :
    ReachableSinkPoolHeaderGraph P owner :=
  (⟨graph.fst.val.val, graph.fst.property⟩, graph.snd.val)
end
section
variable {V : Type u} {I : Type v} {P : Type p}
abbrev EquivariantCoReachSinkPoolHeaderGraph (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  {graph : EquivariantReachableSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation //
    ∀ head, SinkPoolCoReached (equivariantSinkPoolBase graph) head}
end
section
variable {V : Type u} {I : Type v} {P : Type p}
abbrev EquivariantPartitionCoReachSinkAssembly (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (poolPermutation : LabelIso P P) :=
  EquivariantPartitionRegionFamily vertices partition ×
    EquivariantCoReachSinkPoolHeaderGraph (Quotient.mk partition.val) permutation
      (equivariantPartitionBlockPermutation partition) poolPermutation
end
section
variable {V : Type u} {P : Type p}
abbrev EquivariantCoReachSinkAssemblyPopulation (vertices : FiniteListing V)
    (permutation : LabelIso V V) (poolPermutation : LabelIso P P) :=
  Sigma (fun partition : EquivariantSetPartition permutation =>
    EquivariantPartitionCoReachSinkAssembly vertices partition poolPermutation)
end
section
variable {V : Type u} {P : Type p}
abbrev EquivariantCoReachSinkInventoryConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (poolPermutation : LabelIso P P) (inventory : Nat → Nat) :=
  {data : EquivariantCoReachSinkAssemblyPopulation vertices permutation poolPermutation //
    PartitionBlockOrbitInventory vertices data.fst = inventory}
end
section
variable {V : Type u} {P : Type p}
theorem publication_finite_equivariantCoReachSinkInventoryConfigurationListing (pools : FiniteListing P) (vertices : FiniteListing V) (permutation : LabelIso V V) (poolPermutation
    : LabelIso P P) (inventory : Nat → Nat) : Nonempty (FiniteListing ((EquivariantCoReachSinkInventoryConfiguration vertices permutation poolPermutation inventory))) := by sorry
noncomputable def equivariantCoReachSinkInventoryConfigurationListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (poolPermutation : LabelIso P P)
    (inventory : Nat → Nat) : FiniteListing ((EquivariantCoReachSinkInventoryConfiguration vertices permutation poolPermutation inventory)) := Classical.choice (publication_finite_equivariantCoReachSinkInventoryConfigurationListing pools vertices permutation poolPermutation inventory)
theorem publication_complete_equivariantCoReachSinkInventoryConfigurationListing (pools : FiniteListing P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (poolPermutation : LabelIso P P) (inventory : Nat → Nat) : (equivariantCoReachSinkInventoryConfigurationListing pools vertices permutation poolPermutation
    inventory).elements.Nodup ∧ ∀ a, a ∈ (equivariantCoReachSinkInventoryConfigurationListing pools vertices permutation poolPermutation inventory).elements := by sorry
end
section
variable {V : Type u} {P : Type p}
noncomputable def EquivariantCoReachSinkInventoryNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantCoReachSinkInventoryConfigurationListing pools vertices permutation poolPermutation inventory⟩
end
section
variable {V : Type} {P : Type p}
noncomputable def numericEquivariantCoReachSinkTable (pools profile : NumericCycleProfile)
    (inventory : Nat → Nat) : Nat :=
  EquivariantCoReachSinkInventoryNumber (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory
end
section
variable {V : Type}
noncomputable def numericSourceSinkMiddleInventoryExpression (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink) : Int :=
  let old := subtypeListing vertices (fun v => v ≠ sink)
  let oldPermutation := fixedRootComplementPermutation permutation sink sinkFixed
  let oldRoot : RootComplement sink := ⟨root, Ne.symm away⟩
  let middle := subtypeListing old (fun v => v ≠ oldRoot)
  let middlePermutation := fixedRootComplementPermutation oldPermutation oldRoot (Subtype.ext rootFixed)
  let profile := actualPermutationNumericProfile middle middlePermutation
  numericInventorySum profile (fun inventory => (numericEquivariantCoReachSinkTable unitPoolNumericProfile profile inventory : Int))
end
section
variable {V : Type}
theorem actual_source_sink_fixed_numeric_e_inventory_count (vertices : FiniteListing V) (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root) (rootFixed :
    permutation.forward root = root) (sinkFixed : permutation.forward sink = sink) (nonemptyMiddle : ∃ v, v ≠ root ∧ v ≠ sink) : ((rootedGraphInvariantListing vertices (fun edges
    => Loopless edges ∧ RootedSourceSink root sink edges) permutation).elements.length : Int) = 2 * numericSourceSinkMiddleInventoryExpression vertices permutation root sink away
    rootFixed sinkFixed := by sorry
end
section
variable {V : Type u}
theorem actual_source_sink_two_vertex_fixed_count_on_carrier (vertices : FiniteListing V) (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root) (sinkFixed :
    permutation.forward sink = sink) (onlyEndpoints : ∀ v, v = root ∨ v = sink) : (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root sink
    edges) permutation).elements.length = 1 := by sorry
end
section
variable {V : Type u} {I : Type v} {P : Type p}
abbrev EquivariantCoReachPointedPoolHeaderGraph (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :=
  {graph : EquivariantReachablePoolHeaderGraph owner tail head pool //
    ∀ i, Reach (headerCondensation owner graph.val.val.fst.val) i exit}
end
section
variable {V : Type u} {P : Type p}
abbrev EquivariantCoReachPointedInventoryConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (pool : LabelIso P P) (exit : V) (inventory : Nat → Nat) :=
  EquivariantHeaderInventoryConfiguration vertices permutation
    (fun partition => EquivariantCoReachPointedPoolHeaderGraph (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) pool (Quotient.mk partition.val exit)) inventory
end
section
variable {V : Type u} {P : Type p}
theorem publication_finite_equivariantCoReachPointedInventoryConfigurationListing (pools : FiniteListing P) (pool : LabelIso P P) (vertices : FiniteListing V) (permutation :
    LabelIso V V) (exit : V) (inventory : Nat → Nat) : Nonempty (FiniteListing ((EquivariantCoReachPointedInventoryConfiguration vertices permutation pool exit inventory))) := by
    sorry
noncomputable def equivariantCoReachPointedInventoryConfigurationListing (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) : FiniteListing ((EquivariantCoReachPointedInventoryConfiguration vertices permutation pool exit inventory)) := Classical.choice (publication_finite_equivariantCoReachPointedInventoryConfigurationListing pools pool vertices permutation exit inventory)
theorem publication_complete_equivariantCoReachPointedInventoryConfigurationListing (pools : FiniteListing P) (pool : LabelIso P P) (vertices : FiniteListing V) (permutation :
    LabelIso V V) (exit : V) (inventory : Nat → Nat) : (equivariantCoReachPointedInventoryConfigurationListing pools pool vertices permutation exit inventory).elements.Nodup ∧ ∀ a,
    a ∈ (equivariantCoReachPointedInventoryConfigurationListing pools pool vertices permutation exit inventory).elements := by sorry
end
section
variable {V : Type u} {P : Type p}
noncomputable def EquivariantCoReachPointedInventoryNumber (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantCoReachPointedInventoryConfigurationListing pools pool vertices permutation exit inventory⟩
end
section
variable {V : Type} {P : Type p}
noncomputable def numericPointedCoReachTable (pools unmarked : NumericCycleProfile)
    (inventory : Nat → Nat) : Nat :=
  EquivariantCoReachPointedInventoryNumber (numericCycleProfileVertexListing pools)
    (numericCycleProfilePermutation pools) (optionListing (numericCycleProfileVertexListing unmarked))
    (protectedOptionLabels (numericCycleProfilePermutation unmarked)) none inventory
end
section

noncomputable def numericRootedExitArithmeticCount (profile : NumericCycleProfile) : Int :=
  (numericFixedHeaderTable (numericRootPoolProfile profile) : Int) +
    ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
      numericCycleSelectionBinomial profile selected *
        ((numericFixedHeaderTable (numericCycleSelectedProfile profile selected) : Int) *
          numericInventorySum (numericRootPoolProfile (numericCycleRemainderProfile profile selected))
            (fun inventory => (numericPointedCoReachTable
              (numericRootPoolProfile (numericCycleSelectedProfile profile selected))
              (numericCycleRemainderProfile profile selected) inventory : Int))))).sum
end
section

theorem actual_rooted_exit_fixed_arithmetic_count {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V)
    (fixedExit : permutation.forward exit = exit) (distinct : exit ≠ h) : ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges)
    permutation).elements.length : Int) = numericRootedExitArithmeticCount (actualPermutationNumericProfile (subtypeListing (subtypeListing vertices (fun v => v ≠ h)) (fun v => v ≠
    (⟨exit, distinct⟩ : RootComplement h))) (fixedRootComplementPermutation (fixedRootComplementPermutation permutation h fixed) (⟨exit, distinct⟩ : RootComplement h) (Subtype.ext
    fixedExit))) := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem arithmetic_cycle_class_weight_divisibility (profile : NumericCycleProfile) : numericCycleCentralizerFactor profile ∣ Factorial (numericCycleProfileWeight profile) := by
    sorry
end
section
variable {V : Type u}
def arithmeticCycleClassWeight (profile : NumericCycleProfile) : Nat :=
  Factorial (numericCycleProfileWeight profile) / numericCycleCentralizerFactor profile
end
section
variable {V : Type u}
theorem arithmetic_cycle_class_weight_model (profile : NumericCycleProfile) : permutationCycleInventoryWeight (numericCycleProfileVertexListing profile) profile.multiplicity =
    arithmeticCycleClassWeight profile := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem permutation_inventory_weight_of_profile_size (vertices : FiniteListing V) (profile : NumericCycleProfile) (size : vertices.elements.length = numericCycleProfileWeight
    profile) : permutationCycleInventoryWeight vertices profile.multiplicity = arithmeticCycleClassWeight profile := by sorry
end
section
variable {V : Type u}
theorem numeric_cycle_centralizer_factor_positive (profile : NumericCycleProfile) : 0 < numericCycleCentralizerFactor profile := by sorry
end
section
variable {V : Type} {P : Type p}
noncomputable def numericCoReachedInventoryCoefficient (_selected remainder : NumericCycleProfile)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then
      1
    else 0
end
section
variable {V : Type} {P : Type p}
noncomputable def numericCoReachedInventoryConvolution (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : Int :=
  numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericEquivariantCoReachSinkTable pools selected leftInventory : Int) *
      (numericEquivariantReachableTable (numericCycleProfileSum pools selected) remainder rightInventory : Int) *
      numericCoReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory))
end
section
variable {V : Type} {P : Type p}
theorem numeric_coreach_sink_arithmetic_vector_recurrence (pools profile : NumericCycleProfile) (inventory : Nat → Nat) : (numericEquivariantCoReachSinkTable pools profile
    inventory : Int) = (2 ^ numericCycleProfileCycleCount profile : Nat) * (numericEquivariantReachableTable pools profile inventory : Int) - ((numericCycleVectorArithmeticListing
    profile).elements.map (fun vector => numericCycleSelectionBinomial profile vector * numericCoReachedInventoryConvolution pools (numericCycleSelectedProfile profile vector)
    (numericCycleRemainderProfile profile vector) inventory)).sum := by sorry
end
section
variable {V : Type} {P : Type p}
noncomputable def numericPointedCoReachedInventoryCoefficient (_selected remainder : NumericCycleProfile)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then 1 else 0
end
section
variable {V : Type} {P : Type p}
noncomputable def numericPointedCoReachedInventoryConvolution (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : Int :=
  numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericPointedCoReachTable pools (numericCycleProfileRemoveUnit selected) leftInventory : Int) *
      (numericEquivariantReachableTable (numericCycleProfileSum pools selected) remainder rightInventory : Int) *
      numericPointedCoReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory))
end
section
variable {V : Type} {P : Type p}
theorem numeric_pointed_coreach_arithmetic_vector_recurrence (pools unmarked : NumericCycleProfile) (inventory : Nat → Nat) : (numericPointedCoReachTable pools unmarked inventory :
    Int) = (numericEquivariantReachableTable pools (numericRootPoolProfile unmarked) inventory : Int) - ((numericCycleSelectionVectorListing unmarked).elements.map (fun selected =>
    numericCycleSelectionBinomial unmarked selected * numericPointedCoReachedInventoryConvolution pools (numericRootPoolProfile (numericCycleSelectedProfile unmarked selected))
    (numericCycleRemainderProfile unmarked selected) inventory)).sum := by sorry
end
section
variable {V : Type u}
def fixedLoopForbidden (permutation : LabelIso V V) (root : V)
    (fixed : permutation.forward root = root) : InvariantPredicate permutation :=
  ⟨fun v => v = root, fun v => by
    constructor
    · intro same
      subst v
      exact fixed
    · intro same
      exact label_iso_injective permutation (same.trans fixed.symm)⟩
end
section
variable {V : Type u} {I : Type u}
theorem actual_reducible_loop_profile_factor (vertices : FiniteListing V) (permutation : LabelIso V V) (root : V) (fixed : permutation.forward root = root) (indices : FiniteListing
    I) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index) (atlas : PermutationCycleAtlas (invariantSubsetPermutation permutation (complementInvariantPredicate permutation
    (fixedLoopForbidden permutation root fixed))) sizes positive) : (rootedGraphInvariantListing vertices (RootedReducible root) permutation).elements.length =
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible root edges) permutation).elements.length * 2 ^ (indices.elements.length + 1) := by sorry
end
section
variable {V : Type u} {I : Type u}
theorem actual_source_loop_profile_factor (vertices : FiniteListing V) (permutation : LabelIso V V) (root : V) (fixed : permutation.forward root = root) (indices : FiniteListing I)
    (sizes : I → Nat) (positive : ∀ index, 0 < sizes index) (atlas : PermutationCycleAtlas (invariantSubsetPermutation permutation (complementInvariantPredicate permutation
    (fixedLoopForbidden permutation root fixed))) sizes positive) : (rootedGraphInvariantListing vertices (RootedSource root) permutation).elements.length =
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges) permutation).elements.length * 2 ^ indices.elements.length := by sorry
end
section
variable {V : Type u} {I : Type u}
theorem actual_strong_rooted_loop_profile_factor (vertices : FiniteListing V) (permutation : LabelIso V V) (root : V) (fixed : permutation.forward root = root) (indices :
    FiniteListing I) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index) (atlas : PermutationCycleAtlas (invariantSubsetPermutation permutation (complementInvariantPredicate
    permutation (fixedLoopForbidden permutation root fixed))) sizes positive) : (rootedGraphInvariantListing vertices (fun edges => Strong edges ∧ RootedReducible root edges)
    permutation).elements.length = (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ Strong edges ∧ RootedReducible root edges) permutation).elements.length * 2
    ^ (indices.elements.length + 1) := by sorry
end
section
variable {V : Type u}
def twoFixedLoopsForbidden (permutation : LabelIso V V) (root exit : V)
    (rootFixed : permutation.forward root = root)
    (exitFixed : permutation.forward exit = exit) : InvariantPredicate permutation :=
  ⟨fun v => v = root ∨ v = exit, fun v =>
    or_congr ((fixedLoopForbidden permutation root rootFixed).property v)
      ((fixedLoopForbidden permutation exit exitFixed).property v)⟩
end
section
variable {V : Type u} {I : Type u}
theorem actual_rooted_exit_loop_profile_factor (vertices : FiniteListing V) (permutation : LabelIso V V) (root exit : V) (rootFixed : permutation.forward root = root) (exitFixed :
    permutation.forward exit = exit) (different : exit ≠ root) (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index) (atlas : PermutationCycleAtlas
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed))) sizes positive) :
    (rootedGraphInvariantListing vertices (RootedExit root exit) permutation).elements.length = (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit root
    exit edges) permutation).elements.length * 2 ^ (indices.elements.length + 2) := by sorry
end
section
variable {V : Type u} {I : Type u}
theorem actual_source_sink_loop_profile_factor (vertices : FiniteListing V) (permutation : LabelIso V V) (root exit : V) (rootFixed : permutation.forward root = root) (exitFixed :
    permutation.forward exit = exit) (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index) (atlas : PermutationCycleAtlas (invariantSubsetPermutation
    permutation (complementInvariantPredicate permutation (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed))) sizes positive) : (rootedGraphInvariantListing
    vertices (RootedSourceSink root exit) permutation).elements.length = (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root exit edges)
    permutation).elements.length * 2 ^ indices.elements.length := by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_actualCyclePartition (vertices : FiniteListing V) (permutation : LabelIso V V) : actualCyclePartition vertices permutation = (
let profile := actualPermutationNumericProfile vertices permutation;
  ⟨profile.multiplicity, profile.zero, profile.outside,
    actual_permutation_numeric_profile_weight vertices permutation⟩
) := by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_markedPermutationInventory (vertices : FiniteListing V) (marked : V → Prop) (permutation : LabelIso V V) (fixed : ∀ vertex, marked vertex →
    permutation.forward vertex = vertex) : markedPermutationInventory vertices marked permutation fixed = ( PermutationOrbitInventory (markedComplementListing vertices marked)
    (markedComplementPermutation permutation marked fixed) ) := by sorry
end
section
variable {V : Type} {P : Type p}
theorem publication_burnside_value_numericCoReachedInventoryConvolution (pools selected remainder : NumericCycleProfile) (inventory : Nat → Nat) :
    numericCoReachedInventoryConvolution pools selected remainder inventory = ( numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory
    => (numericEquivariantCoReachSinkTable pools selected leftInventory : Int) * (numericEquivariantReachableTable (numericCycleProfileSum pools selected) remainder rightInventory
    : Int) * numericCoReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory)) ) := by sorry
end
section
variable {V : Type} {P : Type p}
theorem publication_burnside_value_numericEquivariantCoReachSinkTable (pools profile : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantCoReachSinkTable pools
    profile inventory = ( EquivariantCoReachSinkInventoryNumber (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools) (numericCycleProfileVertexListing
    profile) (numericCycleProfilePermutation profile) inventory ) := by sorry
end
section
variable {V : Type} {P : Type p}
theorem publication_burnside_value_numericPointedCoReachTable (pools unmarked : NumericCycleProfile) (inventory : Nat → Nat) : numericPointedCoReachTable pools unmarked inventory =
    ( EquivariantCoReachPointedInventoryNumber (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools) (optionListing (numericCycleProfileVertexListing
    unmarked)) (protectedOptionLabels (numericCycleProfilePermutation unmarked)) none inventory ) := by sorry
end
section
variable {V : Type} {P : Type p}
theorem publication_burnside_value_numericPointedCoReachedInventoryConvolution (pools selected remainder : NumericCycleProfile) (inventory : Nat → Nat) :
    numericPointedCoReachedInventoryConvolution pools selected remainder inventory = ( numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun
    rightInventory => (numericPointedCoReachTable pools (numericCycleProfileRemoveUnit selected) leftInventory : Int) * (numericEquivariantReachableTable (numericCycleProfileSum
    pools selected) remainder rightInventory : Int) * numericPointedCoReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory)) ) := by sorry
end
section

theorem publication_burnside_value_numericRootedExitArithmeticCount (profile : NumericCycleProfile) : numericRootedExitArithmeticCount profile = ( (numericFixedHeaderTable
    (numericRootPoolProfile profile) : Int) + ((numericCycleSelectionVectorListing profile).elements.map (fun selected => numericCycleSelectionBinomial profile selected *
    ((numericFixedHeaderTable (numericCycleSelectedProfile profile selected) : Int) * numericInventorySum (numericRootPoolProfile (numericCycleRemainderProfile profile selected))
    (fun inventory => (numericPointedCoReachTable (numericRootPoolProfile (numericCycleSelectedProfile profile selected)) (numericCycleRemainderProfile profile selected) inventory
    : Int))))).sum ) := by sorry
end
section

theorem publication_burnside_value_numericRootedFixedProfileTerm (selected remainder : NumericCycleProfile) : numericRootedFixedProfileTerm selected remainder = (
    (numericFixedHeaderTable selected : Int) * numericInventorySum remainder (fun inventory => (numericEquivariantReachableTable (numericRootPoolProfile selected) remainder
    inventory : Int)) ) := by sorry
end
section

theorem publication_burnside_value_numericRootedFixedTable (profile : NumericCycleProfile) : numericRootedFixedTable profile = ( ((numericCycleSelectionVectorListing
    profile).elements.map (fun selected => numericCycleSelectionBinomial profile selected * numericRootedFixedProfileTerm (numericCycleSelectedProfile profile selected)
    (numericCycleRemainderProfile profile selected))).sum ) := by sorry
end
section
variable {V : Type}
theorem publication_burnside_value_numericSourceSinkMiddleInventoryExpression (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink) : numericSourceSinkMiddleInventoryExpression vertices permutation root sink away rootFixed sinkFixed = (
let old := subtypeListing vertices (fun v => v ≠ sink);
  let oldPermutation := fixedRootComplementPermutation permutation sink sinkFixed;
  let oldRoot : RootComplement sink := ⟨root, Ne.symm away⟩;
  let middle := subtypeListing old (fun v => v ≠ oldRoot);
  let middlePermutation := fixedRootComplementPermutation oldPermutation oldRoot (Subtype.ext rootFixed);
  let profile := actualPermutationNumericProfile middle middlePermutation;
  numericInventorySum profile (fun inventory => (numericEquivariantCoReachSinkTable unitPoolNumericProfile profile inventory : Int))
) := by sorry
end
section
variable {V : Type u} {W : Type w} {A : Type z}
theorem publication_burnside_value_permutationCycleInventoryWeight (vertices : FiniteListing V) (inventory : Nat → Nat) : permutationCycleInventoryWeight vertices inventory = (
    (tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) inventory).elements.length ) := by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_realizeCycleProfile (vertices : FiniteListing V) (profile : NumericCycleProfile) (size : numericCycleProfileWeight profile =
    vertices.elements.length) : realizeCycleProfile vertices profile size = ( (cycleProfileCoordinates vertices profile size).trans ((numericCycleProfilePermutation profile).trans
    (cycleProfileCoordinates vertices profile size).symm) ) := by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_realizeMarkedCycleProfile (vertices : FiniteListing V) (marked : V → Prop) (profile : NumericCycleProfile) (size : numericCycleProfileWeight
    profile = (markedComplementListing vertices marked).elements.length) : realizeMarkedCycleProfile vertices marked profile size = ( extendMarkedComplementLabels marked
    (realizeCycleProfile (markedComplementListing vertices marked) profile size) ) := by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_realizeRootExitFixingCycleProfile (vertices : FiniteListing V) (root exit : V) (profile : NumericCycleProfile) (size : numericCycleProfileWeight
    profile = (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) : realizeRootExitFixingCycleProfile vertices root exit profile size
    = ( ⟨realizeMarkedCycleProfile vertices (fun vertex => vertex = root ∨ vertex = exit) profile size, realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root ∨
    vertex = exit) profile size root (Or.inl rfl), realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root ∨ vertex = exit) profile size exit (Or.inr rfl)⟩ ) :=
    by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_realizeRootFixingCycleProfile (vertices : FiniteListing V) (root : V) (profile : NumericCycleProfile) (size : numericCycleProfileWeight profile =
    (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) : realizeRootFixingCycleProfile vertices root profile size = ( ⟨realizeMarkedCycleProfile
    vertices (fun vertex => vertex = root) profile size, realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root) profile size root rfl⟩ ) := by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_rootExitFixingCycleClassFixedCount (vertices : FiniteListing V) (root exit : V) (family : (V → V → Prop) → Prop) (cycleClass :
    RootExitFixingCycleClass vertices root exit) : rootExitFixingCycleClassFixedCount vertices root exit family cycleClass = ( (rootedGraphInvariantListing vertices family
    (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass).val).elements.length ) := by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_rootExitFixingCycleInventory (vertices : FiniteListing V) (root exit : V) (labels : RootExitFixingLabelIso root exit) :
    rootExitFixingCycleInventory vertices root exit labels = ( markedPermutationInventory vertices (fun vertex => vertex = root ∨ vertex = exit) labels.val
    (rootExitFixingMarkedPoints root exit labels) ) := by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_rootExitFixingCyclePartitionFixedCount (vertices : FiniteListing V) (root exit : V) (family : (V → V → Prop) → Prop) (partition : CyclePartition
    (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) : rootExitFixingCyclePartitionFixedCount vertices root exit family partition =
    ( rootExitFixingCycleClassFixedCount vertices root exit family ((rootExitFixingCycleClassPartitionLabels vertices root exit).backward partition) ) := by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_rootFixingCycleClassFixedCount (vertices : FiniteListing V) (root : V) (family : (V → V → Prop) → Prop) (cycleClass : RootFixingCycleClass
    vertices root) : rootFixingCycleClassFixedCount vertices root family cycleClass = ( (rootedGraphInvariantListing vertices family (finiteTagImageRepresentative
    (rootFixingCycleInventory vertices root) cycleClass).val).elements.length ) := by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_rootFixingCycleInventory (vertices : FiniteListing V) (root : V) (labels : RootFixingLabelIso root) : rootFixingCycleInventory vertices root
    labels = ( markedPermutationInventory vertices (fun vertex => vertex = root) labels.val (rootFixingMarkedPoints root labels) ) := by sorry
end
section
variable {V : Type u}
theorem publication_burnside_value_rootFixingCyclePartitionFixedCount (vertices : FiniteListing V) (root : V) (family : (V → V → Prop) → Prop) (partition : CyclePartition
    (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) : rootFixingCyclePartitionFixedCount vertices root family partition = (
    rootFixingCycleClassFixedCount vertices root family ((rootFixingCycleClassPartitionLabels vertices root).backward partition) ) := by sorry
end
theorem publication_burnside_forward_rootFixingCycleClassPartitionLabels (vertices : FiniteListing V) (root : V) (cycleClass : RootFixingCycleClass vertices root) :
    (rootFixingCycleClassPartitionLabels vertices root).forward cycleClass = (actualCyclePartition (markedComplementListing vertices (fun vertex => vertex = root))
    (markedComplementPermutation (finiteTagImageRepresentative (rootFixingCycleInventory vertices root) cycleClass).val (fun vertex => vertex = root) (rootFixingMarkedPoints root
    (finiteTagImageRepresentative (rootFixingCycleInventory vertices root) cycleClass)))) := by sorry
theorem publication_burnside_forward_rootExitFixingCycleClassPartitionLabels (vertices : FiniteListing V) (root exit : V) (cycleClass : RootExitFixingCycleClass vertices root exit)
    : (rootExitFixingCycleClassPartitionLabels vertices root exit).forward cycleClass = (actualCyclePartition (markedComplementListing vertices (fun vertex => vertex = root ∨
    vertex = exit)) (markedComplementPermutation (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass).val (fun vertex => vertex = root ∨
    vertex = exit) (rootExitFixingMarkedPoints root exit (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass)))) := by sorry
end PublicationEquivariantBurnside

/-! Principal AllValid claims with all mathematical inputs exposed. -/
section PublicationFinalAllValid
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
section
variable {V W A : Type}
abbrev ElectionMSOAtomicBits (poles mobile sets : Nat) :=
  (Fin (mobile+poles) → Fin (mobile+poles) → Bool) ×
    ((Fin (mobile+poles) → Fin (mobile+poles) → Bool) × (Fin (mobile+poles) → Fin sets → Bool))
end
section
variable {V W A : Type}
def ElectionMSOFiniteType (poles mobile sets : Nat) : Nat → Type
  | 0 => ElectionMSOAtomicBits poles mobile sets
  | rank+1 => ElectionMSOAtomicBits poles mobile sets ×
    ((Fin mobile → ElectionMSOFiniteType poles mobile sets rank → Bool) ×
      (Fin sets → ElectionMSOFiniteType poles mobile sets rank → Bool))
end
section
variable {V W A : Type}
abbrev ElectionOriginalBlockFiniteState := ElectionMSOFiniteType 2 8 8 8
end
section
variable {A B L R : Type}
inductive ElectionSPNetworkExpression where
  | unit
  | edge (state : Fin 3)
  | series (first second : ElectionSPNetworkExpression)
  | parallel (first second : ElectionSPNetworkExpression)
  | add (forward backward : Bool) (body : ElectionSPNetworkExpression)
  | exchange (body : ElectionSPNetworkExpression)
end
section
variable {L R : Type}
abbrev ElectionMSOGlueContext (mobile : Nat) := Fin (mobile+2) → Bool × Bool
end
section
variable {A B V : Type}
structure ElectionMSOEffectiveFinite (A : Type) where
  listing : FiniteListing A
  equality : DecidableEq A
end
section
variable {V W A : Type}
def electionMSOBoolListing : FiniteListing Bool where
  elements := [false,true]
  nodup := by decide
  complete flag := by cases flag <;> simp
end
section
variable {A B V : Type}
def electionMSOEffectiveBool : ElectionMSOEffectiveFinite Bool :=
  ⟨electionMSOBoolListing,inferInstance⟩
end
section
variable {A B V : Type}
def electionMSOEffectiveFin (size : Nat) : ElectionMSOEffectiveFinite (Fin size) :=
  ⟨finListing size,inferInstance⟩
end
section
variable {A B V : Type}
def electionMSOEffectiveFunctionEquality (domain : FiniteListing A) (equality : DecidableEq B) : DecidableEq (A → B) := by
  let _ := equality
  intro first second
  exact if same : domain.elements.all (fun vertex => decide (first vertex=second vertex))=true then
    isTrue (funext (fun vertex => of_decide_eq_true ((List.all_eq_true.mp same) vertex (domain.complete vertex))))
  else isFalse (fun equal => same (by subst second;simp))
end
section
variable {A : Type u} {B : A → Type w}
def piSet [DecidableEq A] (g : ∀ a, B a) (a : A) (b : B a) (x : A) : B x :=
  if same : x = a then same.symm ▸ b else g x
end
section
variable {A : Type u} {B : A → Type w}
def piCandidates [DecidableEq A] (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a) :
    List A → List (∀ a, B a)
  | [] => [defaultValue]
  | a :: xs => (piCandidates values defaultValue xs).flatMap
      (fun g => (values a).map (fun b => piSet g a b))
end
section
variable {A : Type u} {B : A → Type w}
theorem piCandidates_cover [DecidableEq A] (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a) (complete : ∀ a b, b ∈ values a) (xs : List A) (f : ∀ a, B a) : ∃ g, g ∈
    piCandidates values defaultValue xs ∧ ∀ a, a ∈ xs → g a = f a := by sorry
end
section
variable {A : Type u} {B : A → Type w}
theorem piCandidates_nodup [DecidableEq A] (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a) {xs : List A} (nodup : xs.Nodup) (rowNodup : ∀ a, (values a).Nodup) : (piCandidates
    values defaultValue xs).Nodup := by sorry
end
section
variable {A B V : Type}
def electionMSOEffectiveFunction (domain : ElectionMSOEffectiveFinite A) (codomain : ElectionMSOEffectiveFinite B)
    (defaultValue : B) : ElectionMSOEffectiveFinite (A → B) := by
  let _ := domain.equality
  exact {
    listing := {
      elements := piCandidates (fun _ => codomain.listing.elements) (fun _ => defaultValue) domain.listing.elements
      nodup := piCandidates_nodup _ _ domain.listing.nodup (fun _ => codomain.listing.nodup)
      complete := by
        intro function
        obtain ⟨candidate,member,agrees⟩ := piCandidates_cover (fun _ => codomain.listing.elements)
          (fun _ => defaultValue) (fun _ => codomain.listing.complete) domain.listing.elements function
        have same : candidate=function := funext (fun vertex => agrees vertex (domain.listing.complete vertex))
        exact same ▸ member }
    equality := electionMSOEffectiveFunctionEquality domain.listing codomain.equality }
end
section
variable {A : Type u} {B : Type w}
theorem listProduct_nodup {xs : List A} {ys : List B} (xNodup : xs.Nodup) (yNodup : ys.Nodup) : (listProduct xs ys).Nodup := by sorry
end
section
variable {A : Type u} {B : Type w}
theorem mem_listProduct {xs : List A} {ys : List B} {a : A} {b : B} : (a, b) ∈ listProduct xs ys ↔ a ∈ xs ∧ b ∈ ys := by sorry
end
section
variable {A : Type u} {B : Type w}
def productListing (first : FiniteListing A) (second : FiniteListing B) : FiniteListing (A × B) :=
  ⟨listProduct first.elements second.elements, listProduct_nodup first.nodup second.nodup,
    fun pair => mem_listProduct.mpr ⟨first.complete pair.1, second.complete pair.2⟩⟩
end
section
variable {A B V : Type}
def electionMSOEffectiveProduct (first : ElectionMSOEffectiveFinite A) (second : ElectionMSOEffectiveFinite B) :
    ElectionMSOEffectiveFinite (A × B) := by
  let _ := first.equality
  let _ := second.equality
  exact ⟨productListing first.listing second.listing,inferInstance⟩
end
section
variable {A B V : Type}
def electionMSOEffectiveAtoms (poles mobile sets : Nat) : ElectionMSOEffectiveFinite (ElectionMSOAtomicBits poles mobile sets) :=
  let vertices := electionMSOEffectiveFin (mobile+poles)
  let pairs := electionMSOEffectiveFunction vertices (electionMSOEffectiveFunction vertices electionMSOEffectiveBool false) (fun _ => false)
  let members := electionMSOEffectiveFunction vertices
    (electionMSOEffectiveFunction (electionMSOEffectiveFin sets) electionMSOEffectiveBool false) (fun _ => false)
  electionMSOEffectiveProduct pairs (electionMSOEffectiveProduct pairs members)
end
section
variable {A B V : Type}
def electionMSOEffectiveType (poles mobile sets : Nat) :
    (rank : Nat) → ElectionMSOEffectiveFinite (ElectionMSOFiniteType poles mobile sets rank)
  | 0 => electionMSOEffectiveAtoms poles mobile sets
  | rank+1 =>
    let lower := electionMSOEffectiveType poles mobile sets rank
    let row := electionMSOEffectiveFunction lower electionMSOEffectiveBool false
    let vertices := electionMSOEffectiveFunction (electionMSOEffectiveFin mobile) row (fun _ => false)
    let regions := electionMSOEffectiveFunction (electionMSOEffectiveFin sets) row (fun _ => false)
    electionMSOEffectiveProduct (electionMSOEffectiveAtoms poles mobile sets) (electionMSOEffectiveProduct vertices regions)
end
section
variable {L R : Type}
def electionMSOExecutableBinaryImage (mobile sets rank : Nat)
    (left right : ElectionMSOFiniteType 2 mobile sets rank → Bool)
    (compatible : ElectionMSOFiniteType 2 mobile sets rank → ElectionMSOFiniteType 2 mobile sets rank → Bool)
    (move : ElectionMSOFiniteType 2 mobile sets rank → ElectionMSOFiniteType 2 mobile sets rank → ElectionMSOFiniteType 2 mobile sets rank)
    (target : ElectionMSOFiniteType 2 mobile sets rank) : Bool := by
  let _ := (electionMSOEffectiveType 2 mobile sets rank).equality
  exact (electionMSOEffectiveType 2 mobile sets rank).listing.elements.any (fun first =>
    (electionMSOEffectiveType 2 mobile sets rank).listing.elements.any (fun second =>
      decide (left first=true ∧ right second=true ∧ compatible first second=true ∧ move first second=target)))
end
section
variable {L R : Type}
def electionMSOGlueAtomicTable (mobile sets : Nat) (context : ElectionMSOGlueContext mobile)
    (left right : ElectionMSOAtomicBits 2 mobile sets) : ElectionMSOAtomicBits 2 mobile sets :=
  ((fun first second => decide ((context first).1=true ∧ (context second).1=true ∧ left.1 first second=true ∨
    (context first).2=true ∧ (context second).2=true ∧ right.1 first second=true)),
   (fun first second => decide ((context first).1=true ∧ (context second).1=true ∧ left.2.1 first second=true ∨
    (context first).2=true ∧ (context second).2=true ∧ right.2.1 first second=true)),
   fun vertex region => decide ((context vertex).1=true ∧ left.2.2 vertex region=true ∨
    (context vertex).2=true ∧ right.2.2 vertex region=true))
end
section
variable {L R : Type}
def electionMSOGlueContextUpdate (mobile : Nat) (context : ElectionMSOGlueContext mobile) (slot : Fin mobile)
    (flags : Bool × Bool) : ElectionMSOGlueContext mobile :=
  fun index => if index.val=slot.val then flags else context index
end
section
variable {L R : Type}
def electionMSOGlueRoleFlags (series : Bool) (role : Fin 5) : Bool × Bool :=
  if series=true then
    if role.val=1 then (true,true) else if role.val=0 ∨ role.val=3 then (true,false) else (false,true)
  else if role.val=3 then (true,false) else if role.val=4 then (false,true) else (true,true)
end
section
variable {V C : Type}
def electionMSOPoleIndex (mobile poles : Nat) (pole : Fin poles) : Fin (mobile+poles) :=
  ⟨mobile+pole.val,by omega⟩
end
section
variable {V W A : Type}
def electionMSOTypeAtoms (poles mobile sets : Nat) : (rank : Nat) →
    ElectionMSOFiniteType poles mobile sets rank → ElectionMSOAtomicBits poles mobile sets
  | 0,code => code
  | _+1,code => code.1
end
section
variable {L R : Type}
def electionMSOGlueSetFilter (series : Bool) (mobile sets rank : Nat) (slot : Fin sets)
    (left right : ElectionMSOFiniteType 2 mobile sets rank) : Bool :=
  let leftAtoms := electionMSOTypeAtoms 2 mobile sets rank left
  let rightAtoms := electionMSOTypeAtoms 2 mobile sets rank right
  if series=true then decide
    (leftAtoms.2.2 (electionMSOPoleIndex mobile 2 1) slot=true ↔ rightAtoms.2.2 (electionMSOPoleIndex mobile 2 0) slot=true)
  else decide ((leftAtoms.2.2 (electionMSOPoleIndex mobile 2 0) slot=true ↔ rightAtoms.2.2 (electionMSOPoleIndex mobile 2 0) slot=true) ∧
    (leftAtoms.2.2 (electionMSOPoleIndex mobile 2 1) slot=true ↔ rightAtoms.2.2 (electionMSOPoleIndex mobile 2 1) slot=true))
end
section
variable {L R : Type}
def electionMSOGlueClassTest (mobile sets rank : Nat) (slot : Fin mobile) (wanted : Option (Fin 2))
    (code : ElectionMSOFiniteType 2 mobile sets rank) : Bool :=
  let atoms := electionMSOTypeAtoms 2 mobile sets rank code
  match wanted with
  | some pole => atoms.1 ⟨slot.val,by omega⟩ (electionMSOPoleIndex mobile 2 pole)
  | none => decide (atoms.1 ⟨slot.val,by omega⟩ (electionMSOPoleIndex mobile 2 0)≠true ∧
      atoms.1 ⟨slot.val,by omega⟩ (electionMSOPoleIndex mobile 2 1)≠true)
end
section
variable {L R : Type}
def electionMSOGlueRoleLeft (series : Bool) (role : Fin 5) : Option (Fin 2) :=
  if role.val=3 then none else
    if series=true then some (if role.val=0 then 0 else 1) else some (if role.val=1 then 1 else 0)
end
section
variable {L R : Type}
def electionMSOGlueRoleRight (series : Bool) (role : Fin 5) : Option (Fin 2) :=
  if role.val=4 then none else
    if series=true then some (if role.val=2 then 1 else 0) else some (if role.val=1 then 1 else 0)
end
section
variable {L R : Type}
def electionMSOGlueRoleValid (series : Bool) (role : Fin 5) : Bool := decide (series=true ∨ role.val≠2)
end
section
variable {L R : Type}
def electionMSOGlueVertexFilter (series : Bool) (mobile sets rank : Nat) (slot : Fin mobile) (role : Fin 5)
    (left right : ElectionMSOFiniteType 2 mobile sets rank) : Bool :=
  decide (electionMSOGlueRoleValid series role=true ∧
    electionMSOGlueClassTest mobile sets rank slot (electionMSOGlueRoleLeft series role) left=true ∧
    electionMSOGlueClassTest mobile sets rank slot (electionMSOGlueRoleRight series role) right=true)
end
section
variable {L R : Type}
def electionMSOExecutableGlueTable (series : Bool) (mobile sets : Nat) :
    (rank : Nat) → ElectionMSOGlueContext mobile →
      ElectionMSOFiniteType 2 mobile sets rank → ElectionMSOFiniteType 2 mobile sets rank → ElectionMSOFiniteType 2 mobile sets rank
  | 0,context,left,right => electionMSOGlueAtomicTable mobile sets context left right
  | rank+1,context,left,right =>
    (electionMSOGlueAtomicTable mobile sets context left.1 right.1,
      (fun slot target => (finListing 5).elements.any (fun role =>
        electionMSOExecutableBinaryImage mobile sets rank (left.2.1 slot) (right.2.1 slot)
          (electionMSOGlueVertexFilter series mobile sets rank slot role)
          (electionMSOExecutableGlueTable series mobile sets rank
            (electionMSOGlueContextUpdate mobile context slot (electionMSOGlueRoleFlags series role))) target)),
      fun slot target => electionMSOExecutableBinaryImage mobile sets rank (left.2.2 slot) (right.2.2 slot)
        (electionMSOGlueSetFilter series mobile sets rank slot)
        (electionMSOExecutableGlueTable series mobile sets rank context) target)
end
section
variable {L R : Type}
def electionOriginalExecutableGlueContext (series : Bool) : ElectionMSOGlueContext 8 :=
  fun index => if series=true then if index.val=9 then (false,true) else (true,false) else (true,true)
end
section
variable {L R : Type}
def electionOriginalExecutableGlueState (series : Bool) (left right : ElectionOriginalBlockFiniteState) : ElectionOriginalBlockFiniteState :=
  electionMSOExecutableGlueTable series 8 8 8 (electionOriginalExecutableGlueContext series) left right
end
section
variable {C V L R : Type}
def electionMSOExecutableRowImage (poles mobile sets rank : Nat)
    (row : ElectionMSOFiniteType poles mobile sets rank → Bool)
    (move : ElectionMSOFiniteType poles mobile sets rank → ElectionMSOFiniteType poles mobile sets rank)
    (target : ElectionMSOFiniteType poles mobile sets rank) : Bool := by
  let _ := (electionMSOEffectiveType poles mobile sets rank).equality
  exact (electionMSOEffectiveType poles mobile sets rank).listing.elements.any
    (fun source => decide (row source=true ∧ move source=target))
end
section
variable {C V L R : Type}
def electionMSOExecutableContextMap (poles mobile sets : Nat)
    (atomic : C → ElectionMSOAtomicBits poles mobile sets → ElectionMSOAtomicBits poles mobile sets)
    (next : C → Fin mobile → C) :
    (rank : Nat) → C → ElectionMSOFiniteType poles mobile sets rank → ElectionMSOFiniteType poles mobile sets rank
  | 0,context,code => atomic context code
  | rank+1,context,code => (atomic context code.1,
      (fun slot target => electionMSOExecutableRowImage poles mobile sets rank (code.2.1 slot)
        (electionMSOExecutableContextMap poles mobile sets atomic next rank (next context slot)) target),
      fun slot target => electionMSOExecutableRowImage poles mobile sets rank (code.2.2 slot)
        (electionMSOExecutableContextMap poles mobile sets atomic next rank context) target)
end
section
variable {C V L R : Type}
def electionMSOExecutablePoleAtomicMap (mobile sets : Nat) (forward backward : Bool)
    (code : ElectionMSOAtomicBits 2 mobile sets) : ElectionMSOAtomicBits 2 mobile sets :=
  (code.1,(fun first second => decide (code.2.1 first second=true ∨
    (forward=true ∧ code.1 first (electionMSOPoleIndex mobile 2 0)=true ∧ code.1 second (electionMSOPoleIndex mobile 2 1)=true) ∨
    (backward=true ∧ code.1 first (electionMSOPoleIndex mobile 2 1)=true ∧ code.1 second (electionMSOPoleIndex mobile 2 0)=true))),code.2.2)
end
section
variable {C V L R : Type}
def electionMSOExecutablePoleTypeMap (mobile sets rank : Nat) (forward backward : Bool)
    (code : ElectionMSOFiniteType 2 mobile sets rank) : ElectionMSOFiniteType 2 mobile sets rank :=
  electionMSOExecutableContextMap 2 mobile sets (fun _ : Unit => electionMSOExecutablePoleAtomicMap mobile sets forward backward)
    (fun _ _ => ()) rank () code
end
section
variable {C V L R : Type}
def electionOriginalExecutablePoleClosureMap (forward backward : Bool) (state : ElectionOriginalBlockFiniteState) : ElectionOriginalBlockFiniteState :=
  electionMSOExecutablePoleTypeMap 8 8 8 forward backward state
end
section
variable {V C : Type}
def electionMSOPoleSwapCoordinate (mobile : Nat) (keep : Fin mobile → Bool) (index : Nat) : Nat :=
  if here : index<mobile then
    if keep ⟨index,here⟩=true then index else mobile+1
  else if index=mobile+1 then mobile else mobile+1
end
section
variable {V C : Type}
theorem election_mso_pole_swap_ENTIRE_coordinate_bounded (mobile : Nat) (keep : Fin mobile → Bool) (index : Fin (mobile+2)) : electionMSOPoleSwapCoordinate mobile keep
    index.val<mobile+2 := by sorry
end
section
variable {V C : Type}
def electionMSOPoleSwapIndex (mobile : Nat) (keep : Fin mobile → Bool) (index : Fin (mobile+2)) : Fin (mobile+2) :=
  ⟨electionMSOPoleSwapCoordinate mobile keep index.val,election_mso_pole_swap_ENTIRE_coordinate_bounded mobile keep index⟩
end
section
variable {V C : Type}
def electionMSOPoleSwapAtomicMap (mobile sets : Nat) (keep : Fin mobile → Bool)
    (code : ElectionMSOAtomicBits 2 mobile sets) : ElectionMSOAtomicBits 2 mobile sets :=
  ((fun first second => code.1 (electionMSOPoleSwapIndex mobile keep first) (electionMSOPoleSwapIndex mobile keep second)),
   (fun first second => code.2.1 (electionMSOPoleSwapIndex mobile keep first) (electionMSOPoleSwapIndex mobile keep second)),
   fun vertex region => code.2.2 (electionMSOPoleSwapIndex mobile keep vertex) region)
end
section
variable {V C : Type}
def electionMSOPoleSwapBind (mobile : Nat) (keep : Fin mobile → Bool) (slot : Fin mobile) : Fin mobile → Bool :=
  fun index => if index=slot then true else keep index
end
section
variable {C V L R : Type}
def electionOriginalExecutablePoleSwap (state : ElectionOriginalBlockFiniteState) : ElectionOriginalBlockFiniteState :=
  electionMSOExecutableContextMap 2 8 8 (electionMSOPoleSwapAtomicMap 8 8) (electionMSOPoleSwapBind 8) 8 (fun _ => false) state
end
section
variable {V W A : Type}
def electionMSOActualPoleValues (first second : V) : Nat → V :=
  fun index => if index=9 then second else first
end
section
variable {A B L R : Type}
def electionMSOEffectiveSum (first : ElectionMSOEffectiveFinite A) (second : ElectionMSOEffectiveFinite B) :
    ElectionMSOEffectiveFinite (Sum A B) := by
  let _ := first.equality
  let _ := second.equality
  exact ⟨sumListing first.listing second.listing,inferInstance⟩
end
section
variable {V : Type}
def electionMSOAssign {A : Type} (values : Nat → A) (slot : Nat) (value : A) : Nat → A :=
  fun index => if index=slot then value else values index
end
section
variable {A B V : Type}
def electionMSOExecutableAtomicCode (poles mobile sets : Nat) (data : ElectionMSOEffectiveFinite V)
    (edges : V → V → Bool) (vertices : Nat → V) (regions : Nat → V → Bool) : ElectionMSOAtomicBits poles mobile sets := by
  let _ := data.equality
  exact ((fun first second => decide (vertices first.val=vertices second.val)),
    (fun first second => edges (vertices first.val) (vertices second.val)),
    fun vertex region => regions region.val (vertices vertex.val))
end
section
variable {A B V : Type}
def electionMSOExecutableTypeCode (poles mobile sets : Nat) (data : ElectionMSOEffectiveFinite V) :
    (rank : Nat) → (V → V → Bool) → (Nat → V) → (Nat → V → Bool) → ElectionMSOFiniteType poles mobile sets rank
  | 0,edges,vertices,regions => electionMSOExecutableAtomicCode poles mobile sets data edges vertices regions
  | rank+1,edges,vertices,regions => by
    let _ := (electionMSOEffectiveType poles mobile sets rank).equality
    exact (electionMSOExecutableAtomicCode poles mobile sets data edges vertices regions,
      (fun slot child => data.listing.elements.any (fun value => decide
        (electionMSOExecutableTypeCode poles mobile sets data rank edges (electionMSOAssign vertices slot.val value) regions=child))),
      fun slot child => (electionMSOEffectiveFunction data electionMSOEffectiveBool false).listing.elements.any (fun value => decide
        (electionMSOExecutableTypeCode poles mobile sets data rank edges vertices (electionMSOAssign regions slot.val value)=child)))
end
section
variable {A B L R : Type}
def electionSPSeedBoolRelation (state : Option (Fin 3)) : Sum (Fin 2) (Fin 0) → Sum (Fin 2) (Fin 0) → Bool
  | Sum.inl first,Sum.inl second => match state with
    | none => false
    | some mode => decide ((first.val=0 ∧ second.val=1 ∧ (mode.val=0 ∨ mode.val=2)) ∨
        (first.val=1 ∧ second.val=0 ∧ (mode.val=1 ∨ mode.val=2)))
  | Sum.inr absent,_ => Fin.elim0 absent
  | _,Sum.inr absent => Fin.elim0 absent
end
section
variable {A B L R : Type}
def electionSPExecutableSeedState (state : Option (Fin 3)) : ElectionOriginalBlockFiniteState :=
  electionMSOExecutableTypeCode 2 8 8
    (electionMSOEffectiveSum (electionMSOEffectiveFin 2) (electionMSOEffectiveFin 0)) 8
    (electionSPSeedBoolRelation state) (electionMSOActualPoleValues (Sum.inl 0) (Sum.inl 1)) (fun _ _ => false)
end
section
variable {A B L R : Type}
def electionSPExecutableNetworkState : ElectionSPNetworkExpression → ElectionOriginalBlockFiniteState
  | .unit => electionSPExecutableSeedState none
  | .edge state => electionSPExecutableSeedState (some state)
  | .parallel first second => electionOriginalExecutableGlueState false (electionSPExecutableNetworkState first) (electionSPExecutableNetworkState second)
  | .series first second => electionOriginalExecutableGlueState true (electionSPExecutableNetworkState first) (electionSPExecutableNetworkState second)
  | .add forward backward body => electionOriginalExecutablePoleClosureMap forward backward (electionSPExecutableNetworkState body)
  | .exchange body => electionOriginalExecutablePoleSwap (electionSPExecutableNetworkState body)
end
section
variable {A B L R : Type}
def ElectionSPGeneratedState (state : ElectionOriginalBlockFiniteState) : Prop :=
  ∃ expression,electionSPExecutableNetworkState expression=state
end
section
variable {A B L R : Type}
def electionFiniteClosureUnique [DecidableEq A] : List A → List A
  | [] => []
  | first :: rest =>
    let tail := electionFiniteClosureUnique rest
    if first ∈ tail then tail else first :: tail
end
section
variable {A B L R : Type}
def electionFiniteClosureStage [DecidableEq A] (seeds : List A) (successors : List A → List A) : Nat → List A
  | 0 => electionFiniteClosureUnique seeds
  | stage+1 =>
    let previous := electionFiniteClosureStage seeds successors stage
    electionFiniteClosureUnique (previous ++ seeds ++ successors previous)
end
section
variable {A B L R : Type}
def electionSPGeneratedSeeds : List ElectionOriginalBlockFiniteState :=
  [electionSPExecutableSeedState none,electionSPExecutableSeedState (some 0),
   electionSPExecutableSeedState (some 1),electionSPExecutableSeedState (some 2)]
end
section
variable {A B L R : Type}
def electionSPGeneratedSuccessors (states : List ElectionOriginalBlockFiniteState) : List ElectionOriginalBlockFiniteState :=
  states.flatMap (fun state => [electionOriginalExecutablePoleSwap state,
    electionOriginalExecutablePoleClosureMap false false state,electionOriginalExecutablePoleClosureMap false true state,
    electionOriginalExecutablePoleClosureMap true false state,electionOriginalExecutablePoleClosureMap true true state]) ++
  states.flatMap (fun first => states.flatMap (fun second =>
    [electionOriginalExecutableGlueState false first second,electionOriginalExecutableGlueState true first second]))
end
section
variable {A B L R : Type}
def electionSPGeneratedStage (stage : Nat) : List ElectionOriginalBlockFiniteState := by
  let _ := (electionMSOEffectiveType 2 8 8 8).equality
  exact electionFiniteClosureStage electionSPGeneratedSeeds electionSPGeneratedSuccessors stage
end
section
variable {A B L R : Type}
def electionSPNativeGeneratedStates : List ElectionOriginalBlockFiniteState :=
  electionSPGeneratedStage (electionMSOEffectiveType 2 8 8 8).listing.elements.length
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_native_saturation_complete (state : ElectionOriginalBlockFiniteState) : state ∈ electionSPNativeGeneratedStates ↔ ElectionSPGeneratedState state
    := by sorry
end
section
variable {V W A : Type}
noncomputable def electionMSOAtomicCode (poles mobile sets : Nat) (edges : V → V → Prop)
    (vertices : Nat → V) (regions : Nat → V → Prop) : ElectionMSOAtomicBits poles mobile sets := by
  classical
  exact (fun first second => decide (vertices first.val=vertices second.val),
    (fun first second => decide (edges (vertices first.val) (vertices second.val)),
      fun vertex region => decide (regions region.val (vertices vertex.val))))
end
section
variable {V W A : Type}
noncomputable def electionMSOTypeCode (poles mobile sets : Nat) :
    (rank : Nat) → (edges : V → V → Prop) → (vertices : Nat → V) → (regions : Nat → V → Prop) →
      ElectionMSOFiniteType poles mobile sets rank
  | 0,edges,vertices,regions => electionMSOAtomicCode poles mobile sets edges vertices regions
  | rank+1,edges,vertices,regions => by
    classical
    exact (electionMSOAtomicCode poles mobile sets edges vertices regions,
      (fun slot child => decide (∃ value,electionMSOTypeCode poles mobile sets rank edges
        (electionMSOAssign vertices slot.val value) regions=child)),
      fun slot child => decide (∃ value : V → Prop,electionMSOTypeCode poles mobile sets rank edges vertices
        (electionMSOAssign regions slot.val value)=child))
end
section
variable {V W A : Type}
noncomputable def electionOriginalBlockFiniteCode (edges : V → V → Prop) (first second : V) : ElectionOriginalBlockFiniteState :=
  electionMSOTypeCode 2 8 8 8 edges (electionMSOActualPoleValues first second) (fun _ _ => False)
end
section
variable {A B L R : Type}
def ElectionSPNetworkInterior : ElectionSPNetworkExpression → Type
  | .unit | .edge _ => Fin 0
  | .parallel first second => Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)
  | .series first second => Sum (Fin 1) (Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second))
  | .add _ _ body | .exchange body => ElectionSPNetworkInterior body
end
section
variable {A B L R : Type}
abbrev ElectionSPNetworkCarrier (expression : ElectionSPNetworkExpression) :=
  Sum (Fin 2) (ElectionSPNetworkInterior expression)
end
section
variable {V W L R L' R' : Type}
abbrev ElectionMSOParallelCarrier (poles : Nat) (L R : Type) := Sum (Fin poles) (Sum L R)
end
section
variable {V W L R L' R' : Type}
def electionMSOParallelLeftEmbedding (poles : Nat) : Sum (Fin poles) L → ElectionMSOParallelCarrier poles L R
  | .inl pole => .inl pole
  | .inr vertex => .inr (.inl vertex)
end
section
variable {V W L R L' R' : Type}
def electionMSOParallelRightEmbedding (poles : Nat) : Sum (Fin poles) R → ElectionMSOParallelCarrier poles L R
  | .inl pole => .inl pole
  | .inr vertex => .inr (.inr vertex)
end
section
variable {V W L R L' R' : Type}
def electionMSOParallelUnion (poles : Nat)
    (left : Sum (Fin poles) L → Sum (Fin poles) L → Prop)
    (right : Sum (Fin poles) R → Sum (Fin poles) R → Prop)
    (first second : ElectionMSOParallelCarrier poles L R) : Prop :=
  (∃ a b,electionMSOParallelLeftEmbedding poles a=first ∧ electionMSOParallelLeftEmbedding poles b=second ∧ left a b) ∨
  (∃ a b,electionMSOParallelRightEmbedding poles a=first ∧ electionMSOParallelRightEmbedding poles b=second ∧ right a b)
end
section
variable {L R L' R' : Type}
abbrev ElectionMSOSeriesCarrier (L R : Type) := Sum (Fin 3) (Sum L R)
end
section
variable {L R L' R' : Type}
def electionMSOSeriesLeftEmbedding : Sum (Fin 2) L → ElectionMSOSeriesCarrier L R
  | .inl pole => if pole.val=0 then .inl 0 else .inl 1
  | .inr vertex => .inr (.inl vertex)
end
section
variable {L R L' R' : Type}
def electionMSOSeriesRightEmbedding : Sum (Fin 2) R → ElectionMSOSeriesCarrier L R
  | .inl pole => if pole.val=0 then .inl 1 else .inl 2
  | .inr vertex => .inr (.inr vertex)
end
section
variable {L R L' R' : Type}
def electionMSOSeriesUnion
    (left : Sum (Fin 2) L → Sum (Fin 2) L → Prop)
    (right : Sum (Fin 2) R → Sum (Fin 2) R → Prop)
    (first second : ElectionMSOSeriesCarrier L R) : Prop :=
  (∃ a b,electionMSOSeriesLeftEmbedding a=first ∧ electionMSOSeriesLeftEmbedding b=second ∧ left a b) ∨
  (∃ a b,electionMSOSeriesRightEmbedding a=first ∧ electionMSOSeriesRightEmbedding b=second ∧ right a b)
end
section
variable {V C : Type}
def electionOriginalPoleClosure (edges : V → V → Prop) (first second : V)
    (forward backward : Bool) (a b : V) : Prop :=
  edges a b ∨ (forward=true ∧ a=first ∧ b=second) ∨ (backward=true ∧ a=second ∧ b=first)
end
section
variable {A B L R : Type}
def electionSPPoleSwapCoordinate : Sum (Fin 2) A → Sum (Fin 2) A
  | Sum.inl pole => if pole.val=0 then Sum.inl 1 else Sum.inl 0
  | Sum.inr value => Sum.inr value
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_swap_coordinate_twice (vertex : Sum (Fin 2) A) : electionSPPoleSwapCoordinate (electionSPPoleSwapCoordinate vertex)=vertex := by sorry
end
section
variable {A B L R : Type}
def electionSPPoleSwapLabels (A : Type) : LabelIso (Sum (Fin 2) A) (Sum (Fin 2) A) :=
  ⟨electionSPPoleSwapCoordinate,electionSPPoleSwapCoordinate,
    election_sp_states_ENTIRE_swap_coordinate_twice,election_sp_states_ENTIRE_swap_coordinate_twice⟩
end
section
variable {L R L' R' : Type}
theorem election_mso_series_ENTIRE_three_boundary_cases (pole : Fin 3) : pole=0 ∨ pole=1 ∨ pole=2 := by sorry
end
section
variable {L R L' R' : Type}
theorem election_mso_series_ENTIRE_two_pole_cases (pole : Fin 2) : pole=0 ∨ pole=1 := by sorry
end
section
variable {A B L R : Type}
def electionSPSeriesNormalization (L R : Type) :
    LabelIso (ElectionMSOSeriesCarrier L R) (Sum (Fin 2) (Sum (Fin 1) (Sum L R))) where
  forward vertex := match vertex with
    | Sum.inl pole => if pole.val=0 then Sum.inl 0 else if pole.val=1 then Sum.inr (Sum.inl 0) else Sum.inl 1
    | Sum.inr (Sum.inl value) => Sum.inr (Sum.inr (Sum.inl value))
    | Sum.inr (Sum.inr value) => Sum.inr (Sum.inr (Sum.inr value))
  backward vertex := match vertex with
    | Sum.inl pole => if pole.val=0 then Sum.inl 0 else Sum.inl 2
    | Sum.inr (Sum.inl _) => Sum.inl 1
    | Sum.inr (Sum.inr (Sum.inl value)) => Sum.inr (Sum.inl value)
    | Sum.inr (Sum.inr (Sum.inr value)) => Sum.inr (Sum.inr value)
  left_inverse vertex := by
    rcases vertex with pole | (value | value)
    · rcases election_mso_series_ENTIRE_three_boundary_cases pole with rfl | rfl | rfl <;> rfl
    · rfl
    · rfl
  right_inverse vertex := by
    rcases vertex with pole | (joint | (value | value))
    · rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
    · have same : joint=(0 : Fin 1) := Fin.ext (by omega)
      subst joint
      rfl
    · rfl
    · rfl
end
section
variable {A B L R : Type}
noncomputable def electionSPNetworkGraph : (expression : ElectionSPNetworkExpression) →
    ElectionSPNetworkCarrier expression → ElectionSPNetworkCarrier expression → Prop
  | .unit => fun first second => electionSPSeedBoolRelation none first second=true
  | .edge state => fun first second => electionSPSeedBoolRelation (some state) first second=true
  | .parallel first second => electionMSOParallelUnion 2 (electionSPNetworkGraph first) (electionSPNetworkGraph second)
  | .series first second => transportedRelation
      (electionSPSeriesNormalization (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second))
      (electionMSOSeriesUnion (electionSPNetworkGraph first) (electionSPNetworkGraph second))
  | .add forward backward body => electionOriginalPoleClosure (electionSPNetworkGraph body) (Sum.inl 0) (Sum.inl 1) forward backward
  | .exchange body => transportedRelation (electionSPPoleSwapLabels (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body)
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_every_expression_actual_graph (expression : ElectionSPNetworkExpression) : electionSPExecutableNetworkState expression=
    electionOriginalBlockFiniteCode (electionSPNetworkGraph expression) (Sum.inl 0) (Sum.inl 1) := by sorry
end
section
variable {V C : Type}
def ElectionOriginalProperBlockCondition (edges : V → V → Prop) : Prop :=
  ((∀ vertex,¬edges vertex vertex) ∧ Strong edges ∧ RobustSupport edges (fun _ => True) ∧
    ∀ root,T1T2Collapse edges root) ∧ ∃ a b : V,a≠b
end
section
variable {V : Type}
inductive ElectionMSOFormula where
  | truth
  | eq (first second : Nat)
  | edge (first second : Nat)
  | member (vertex set : Nat)
  | neg (body : ElectionMSOFormula)
  | conj (first second : ElectionMSOFormula)
  | disj (first second : ElectionMSOFormula)
  | impl (first second : ElectionMSOFormula)
  | allV (slot : Nat) (body : ElectionMSOFormula)
  | someV (slot : Nat) (body : ElectionMSOFormula)
  | allS (slot : Nat) (body : ElectionMSOFormula)
end
section
variable {A B V : Type}
def electionMSOExecutableFiniteEval (poles mobile sets : Nat) : (formula : ElectionMSOFormula) →
    (rank : Nat) → ElectionMSOFiniteType poles mobile sets rank → Bool
  | .truth,_,_ => true
  | .eq first second,rank,code => if fits : first<mobile+poles ∧ second<mobile+poles then
      (electionMSOTypeAtoms poles mobile sets rank code).1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false
  | .edge first second,rank,code => if fits : first<mobile+poles ∧ second<mobile+poles then
      (electionMSOTypeAtoms poles mobile sets rank code).2.1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false
  | .member vertex region,rank,code => if fits : vertex<mobile+poles ∧ region<sets then
      (electionMSOTypeAtoms poles mobile sets rank code).2.2 ⟨vertex,fits.1⟩ ⟨region,fits.2⟩ else false
  | .neg body,rank,code => decide (electionMSOExecutableFiniteEval poles mobile sets body rank code≠true)
  | .conj first second,rank,code => decide (electionMSOExecutableFiniteEval poles mobile sets first rank code=true ∧
      electionMSOExecutableFiniteEval poles mobile sets second rank code=true)
  | .disj first second,rank,code => decide (electionMSOExecutableFiniteEval poles mobile sets first rank code=true ∨
      electionMSOExecutableFiniteEval poles mobile sets second rank code=true)
  | .impl first second,rank,code => decide (electionMSOExecutableFiniteEval poles mobile sets first rank code=true →
      electionMSOExecutableFiniteEval poles mobile sets second rank code=true)
  | .allV _ _,0,_ | .someV _ _,0,_ | .allS _ _,0,_ => false
  | .allV slot body,rank+1,code => if fits : slot<mobile then
      (electionMSOEffectiveType poles mobile sets rank).listing.elements.all (fun child =>
        if code.2.1 ⟨slot,fits⟩ child=true then electionMSOExecutableFiniteEval poles mobile sets body rank child else true) else false
  | .someV slot body,rank+1,code => if fits : slot<mobile then
      (electionMSOEffectiveType poles mobile sets rank).listing.elements.any (fun child =>
        if code.2.1 ⟨slot,fits⟩ child=true then electionMSOExecutableFiniteEval poles mobile sets body rank child else false) else false
  | .allS slot body,rank+1,code => if fits : slot<sets then
      (electionMSOEffectiveType poles mobile sets rank).listing.elements.all (fun child =>
        if code.2.2 ⟨slot,fits⟩ child=true then electionMSOExecutableFiniteEval poles mobile sets body rank child else true) else false
end
section
variable {V : Type}
def electionMSOArc (support : Bool) (first second : Nat) : ElectionMSOFormula :=
  if support then .conj (.neg (.eq first second)) (.disj (.edge first second) (.edge second first))
  else .edge first second
end
section
variable {V : Type}
def electionMSODeletedReach (support : Bool) (root first second : Nat) : ElectionMSOFormula :=
  .conj (.neg (.eq first root)) (.conj (.neg (.eq second root))
    (.allS 0 (.impl (.member first 0) (.impl (.neg (.member root 0))
      (.impl (.allV 6 (.allV 7 (.impl
        (.conj (.neg (.eq 6 root)) (.conj (.neg (.eq 7 root))
          (.conj (.member 6 0) (electionMSOArc support 6 7)))) (.member 7 0)))) (.member second 0))))))
end
section
variable {V : Type}
def electionMSODeletionConnected (support : Bool) : ElectionMSOFormula :=
  .allV 0 (.allV 1 (.allV 2 (.impl (.conj (.neg (.eq 1 0)) (.neg (.eq 2 0)))
    (electionMSODeletedReach support 0 1 2))))
end
section
variable {V : Type}
def electionMSOReach (support : Bool) (first second : Nat) : ElectionMSOFormula :=
  .allS 0 (.impl (.member first 0)
    (.impl (.allV 6 (.allV 7 (.impl (.conj (.member 6 0) (electionMSOArc support 6 7)) (.member 7 0))))
      (.member second 0)))
end
section
variable {V : Type}
def electionMSOStrong (support : Bool) : ElectionMSOFormula :=
  .allV 0 (.allV 1 (electionMSOReach support 0 1))
end
section
variable {V : Type}
def electionMSORobustSupport : ElectionMSOFormula :=
  .conj (.someV 0 .truth) (.conj (electionMSOStrong true) (electionMSODeletionConnected true))
end
section
variable {V : Type}
def electionMSODeletedSCC (root center target : Nat) : ElectionMSOFormula :=
  .conj (electionMSODeletedReach false root center target) (electionMSODeletedReach false root target center)
end
section
variable {V : Type}
def electionMSOEntry (target : Nat) : ElectionMSOFormula :=
  .conj (electionMSODeletedSCC 0 1 target)
    (.someV 5 (.conj (.edge 5 target) (.neg (electionMSODeletedSCC 0 1 5))))
end
section
variable {V : Type}
def electionMSOSingleDeletion : ElectionMSOFormula :=
  .allV 0 (.allV 1 (.allV 2 (.allV 3
    (.impl (.conj (.neg (.eq 1 0)) (.conj (.neg (.eq 2 0)) (.neg (.eq 3 0))))
      (.impl (.conj (electionMSOEntry 2) (electionMSOEntry 3)) (.eq 2 3))))))
end
section
variable {V : Type}
def electionMSOOriginalBlockTheta : ElectionMSOFormula :=
  .conj (.allV 0 (.neg (.edge 0 0)))
    (.conj (electionMSOStrong false) (.conj electionMSORobustSupport electionMSOSingleDeletion))
end
section
variable {V : Type}
def electionMSOOriginalProperBlockTheta : ElectionMSOFormula :=
  .conj electionMSOOriginalBlockTheta (.someV 0 (.someV 1 (.neg (.eq 0 1))))
end
section
variable {C V L R : Type}
def electionOriginalExecutableStateAccept (state : ElectionOriginalBlockFiniteState) : Bool :=
  electionMSOExecutableFiniteEval 2 8 8 electionMSOOriginalProperBlockTheta 8 state
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_every_expression_original_acceptance (expression : ElectionSPNetworkExpression) : electionOriginalExecutableStateAccept
    (electionSPExecutableNetworkState expression)=true ↔ ElectionOriginalProperBlockCondition (electionSPNetworkGraph expression) := by sorry
end
section
variable {A B L R : Type}
abbrev ElectionSPFiniteNetworkState := {state : ElectionOriginalBlockFiniteState // ElectionSPGeneratedState state}
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_generated_parallel {first second : ElectionOriginalBlockFiniteState} (left : ElectionSPGeneratedState first) (right : ElectionSPGeneratedState
    second) : ElectionSPGeneratedState (electionOriginalExecutableGlueState false first second) := by sorry
end
section
variable {A B L R : Type}
def electionSPFiniteParallel (first second : ElectionSPFiniteNetworkState) : ElectionSPFiniteNetworkState :=
  ⟨electionOriginalExecutableGlueState false first.val second.val,election_sp_states_ENTIRE_generated_parallel first.property second.property⟩
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_finite_parallel_comm (first second : ElectionSPFiniteNetworkState) : electionSPFiniteParallel first second=electionSPFiniteParallel second first
    := by sorry
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_finite_parallel_assoc (first second third : ElectionSPFiniteNetworkState) : electionSPFiniteParallel (electionSPFiniteParallel first second)
    third= electionSPFiniteParallel first (electionSPFiniteParallel second third) := by sorry
end
section
variable {A B L R : Type}
def electionSPFiniteUnit : ElectionSPFiniteNetworkState := ⟨electionSPExecutableSeedState none,⟨.unit,rfl⟩⟩
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_finite_parallel_unit_right (state : ElectionSPFiniteNetworkState) : electionSPFiniteParallel state electionSPFiniteUnit=state := by sorry
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_generated_exchange {state : ElectionOriginalBlockFiniteState} (generated : ElectionSPGeneratedState state) : ElectionSPGeneratedState
    (electionOriginalExecutablePoleSwap state) := by sorry
end
section
variable {A B L R : Type}
def electionSPFiniteExchange (state : ElectionSPFiniteNetworkState) : ElectionSPFiniteNetworkState :=
  ⟨electionOriginalExecutablePoleSwap state.val,election_sp_states_ENTIRE_generated_exchange state.property⟩
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_finite_exchange_involution (state : ElectionSPFiniteNetworkState) : electionSPFiniteExchange (electionSPFiniteExchange state)=state := by sorry
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_finite_parallel_exchange (first second : ElectionSPFiniteNetworkState) : electionSPFiniteExchange (electionSPFiniteParallel first second)=
    electionSPFiniteParallel (electionSPFiniteExchange first) (electionSPFiniteExchange second) := by sorry
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_generated_series {first second : ElectionOriginalBlockFiniteState} (left : ElectionSPGeneratedState first) (right : ElectionSPGeneratedState
    second) : ElectionSPGeneratedState (electionOriginalExecutableGlueState true first second) := by sorry
end
section
variable {A B L R : Type}
def electionSPFiniteSeries (first second : ElectionSPFiniteNetworkState) : ElectionSPFiniteNetworkState :=
  ⟨electionOriginalExecutableGlueState true first.val second.val,election_sp_states_ENTIRE_generated_series first.property second.property⟩
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_finite_series_exchange (first second : ElectionSPFiniteNetworkState) : electionSPFiniteExchange (electionSPFiniteSeries first second)=
    electionSPFiniteSeries (electionSPFiniteExchange second) (electionSPFiniteExchange first) := by sorry
end
section
variable {A B L R : Type}
theorem election_finite_closure_ENTIRE_nodup_of_map (map : A → B) (values : List A) (nodup : (values.map map).Nodup) : values.Nodup := by sorry
end
section
variable {A B L R : Type}
theorem election_sp_states_ENTIRE_native_saturation_nodup : electionSPNativeGeneratedStates.Nodup := by sorry
end
section
variable {A : Type u} {B : Type w}
theorem nodup_map_on {xs : List A} {f : A → B} (nodup : xs.Nodup) (injective : ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b) : (xs.map f).Nodup := by sorry
end
section
variable {A B L R : Type}
def electionSPEffectiveGeneratedStates : ElectionMSOEffectiveFinite {state : ElectionOriginalBlockFiniteState // ElectionSPGeneratedState state} := by
  let _ := (electionMSOEffectiveType 2 8 8 8).equality
  let entries := electionSPNativeGeneratedStates
  have projection : entries.attach.map (fun state => state.val)=entries := by
    simpa only [id,List.map_id] using (List.attach_map_val (l:=entries) (f:=id))
  have attached : entries.attach.Nodup := election_finite_closure_ENTIRE_nodup_of_map (fun state => state.val) entries.attach
    (projection.symm ▸ election_sp_states_ENTIRE_native_saturation_nodup)
  let promote : {state : ElectionOriginalBlockFiniteState // state ∈ entries} →
      {state : ElectionOriginalBlockFiniteState // ElectionSPGeneratedState state} :=
    fun state => ⟨state.val,(election_sp_states_ENTIRE_native_saturation_complete state.val).mp state.property⟩
  exact {
    listing := {
      elements := entries.attach.map promote
      nodup := nodup_map_on (f:=promote) attached (fun first _ second _ same => Subtype.ext
        (congrArg (fun state : {state : ElectionOriginalBlockFiniteState // ElectionSPGeneratedState state} => state.val) same))
      complete := by
        intro state
        have member := (election_sp_states_ENTIRE_native_saturation_complete state.val).mpr state.property
        exact List.mem_map.mpr ⟨⟨state.val,member⟩,List.mem_attach entries _,Subtype.ext rfl⟩ }
    equality := inferInstance }
end
section

def ElectionAVNetworkWordSame (first last : ElectionRationalCycleTable) : Prop :=
  ∀ observe,electionRationalCycleObservation first observe=electionRationalCycleObservation last observe
end
section

def electionBlockTreeActualRootedArticulationSource (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound electionRationalCycleX (electionRationalCycleAllValidRootedResult (bound-1))
end
section
variable {U : Type}
abbrev ElectionSPBranchBlockOrbit {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation) :=
  PermutationOrbit (equivariantPartitionBlockPermutation partition)
end
section
variable {U : Type}
structure ElectionSPFixedProfileFrame (permutation : LabelIso U U) (exchange : Bool) where
  partition : EquivariantSetPartition permutation
  forward : Bool
  backward : Bool
  forward_fixed : (if exchange then backward else forward)=forward
  backward_fixed : (if exchange then forward else backward)=backward
end
section

noncomputable def electionRMTMarkedMPartitionPortCount {U : Type} (vertices : FiniteListing U)
    (partition : Setoid U) (forward backward : Bool) : Nat :=
  (quotientListing vertices partition).elements.length+(if forward=true ∨ backward=true then 1 else 0)
end
section
variable {U : Type}
noncomputable abbrev ElectionSPBranchBlockCyclePeriod (vertices : FiniteListing U)
    {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation) :=
  finiteOrbitPeriod (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
end
section
variable {U : Type}
variable {I J U : Type}
def electionSPFiniteParallelFold (state : I→ElectionSPFiniteNetworkState) : List I→ElectionSPFiniteNetworkState
  | [] => electionSPFiniteUnit
  | head::tail => electionSPFiniteParallel (state head) (electionSPFiniteParallelFold state tail)
end
section
variable {U : Type}
variable {I J U : Type}
def electionSPFinitePoleAction (exchange : Bool) (state : ElectionSPFiniteNetworkState) : ElectionSPFiniteNetworkState :=
  if exchange then electionSPFiniteExchange state else state
end
section
variable {V : Type u}
def FlatStrongGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Acyclic (deleteVertex E h) ∧ Loopless E}
end
section

def FlatMarkedPhysicalReturnClauses {V : Type u} (h r : V) (graph : FlatStrongGraph V h) : Prop :=
  (∀ b, graph.val r b → b = h) ∧ Strong (inducedRelation graph.val (fun v => v ≠ r))
end
section
variable {V : Type u}
abbrev FlatMarkedWholeValidGraph (V : Type u) (h x : V) :=
  {graph : FlatStrongGraph V h // T1T2Collapse graph.val x}
end
section
variable {V : Type u}
abbrev FlatMarkedWholeIsGraph (V : Type u) (h x r : V) :=
  {graph : FlatMarkedWholeValidGraph V h x // FlatMarkedPhysicalReturnClauses h r graph.val}
end
section
variable {V : Type u} {Q : Type v}
structure SelfcoreTowerReturnGraph (C : Type u) (root : C) where
  graph : StrongRootedGraph (Option C) (some root)
  bodyStrong : Strong (fun a b => graph.val (some a) (some b))
  returnRow : ∀ a, graph.val none (some a) ↔ a=root
end
section

abbrev StandaloneValidHeaderFMMP2bMKey := Nat × Nat × Nat
end
section

def flatMarkedP2bMReduceFullKey (key : StandaloneValidHeaderFMMP2bMKey) : StandaloneValidHeaderFMMP2bMKey :=
  (key.1-key.2.1,key.2.1,key.2.2-key.2.1)
end
section

noncomputable def flatMarkedSingleMGraphFullKey {V : Type u} (vertices : FiniteListing V)
    (E : V → V → Prop) (x r : V) : StandaloneValidHeaderFMMP2bMKey :=
  (selectionSize vertices.elements (fun v => E x v),bitValue (decide (E x r)),graphInDegree vertices E r)
end
section

noncomputable def flatMarkedSingleMGraphSourceKey {V : Type u} (vertices : FiniteListing V)
    (E : V → V → Prop) (x r : V) : StandaloneValidHeaderFMMP2bMKey :=
  flatMarkedP2bMReduceFullKey (flatMarkedSingleMGraphFullKey vertices E x r)
end
section

def standaloneValidHeaderFMMMSinglePermute (key : StandaloneValidHeaderFMMP2bMKey) :
    StandaloneValidHeaderFMMP2bMKey := (key.2.2,key.2.1,key.1)
end
section

noncomputable def flatMarkedPhysicalMSourceKey {V : Type} (vertices : FiniteListing V)
    (E : V → V → Prop) (x r : V) : StandaloneValidHeaderFMMP2bMKey :=
  standaloneValidHeaderFMMMSinglePermute (flatMarkedSingleMGraphSourceKey vertices E x r)
end
section
variable {V : Type u} {h : V}
noncomputable def levelActualReturnShot (E : V → V → Prop) (ret : Option V) (a : V) : Bool :=
  decide (∃ r, ret = some r ∧ E a r)
end
section

def standaloneValidHeaderSelfcoreContextPreviousShot (previous : Option (List Nat)) : Option Nat :=
  previous.bind (fun row => if 1<row.length then row[1]? else none)
end
section

def standaloneValidHeaderSelfcoreReverseGuard (previousFrames : List (List Nat × Nat)) (a : Nat) : Bool :=
  if previousFrames.length≥1 then
    match standaloneValidHeaderSelfcoreContextPreviousShot (previousFrames.head?.map Prod.fst) with
    | none => true
    | some g => decide (g=(if 0<a then 1 else 0))
  else true
end
section
variable {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true)
noncomputable abbrev n := (subtypeListing targets (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3
end
section
variable {U : Type}
variable {U W Z : Type}
def electionSPOrbitPoleParity (exchange : Bool) : Nat→Bool
  | 0 => false
  | n+1 => Bool.xor (electionSPOrbitPoleParity exchange n) exchange
end
section
variable {U : Type}
variable {I J U : Type}
noncomputable def electionSPFiniteOrbitWeight (exchange : Bool) (period : Nat) (state : ElectionSPFiniteNetworkState) :
    ElectionSPFiniteNetworkState :=
  electionSPFiniteParallelFold (fun k : Fin period => electionSPFinitePoleAction (electionSPOrbitPoleParity exchange k.val) state)
    (finListing period).elements
end
section
variable {U : Type}
variable {I J U : Type}
noncomputable def electionSPFiniteReturnFrameNative (vertices : FiniteListing U)
    {permutation : LabelIso U U} {exchange : Bool} (frame : ElectionSPFixedProfileFrame permutation exchange)
    (codes : ElectionSPBranchBlockOrbit frame.partition→ElectionSPFiniteNetworkState) : ElectionOriginalBlockFiniteState :=
  electionOriginalExecutablePoleClosureMap frame.forward frame.backward
    (electionSPFiniteParallelFold (fun orbit =>
      electionSPFiniteOrbitWeight exchange (ElectionSPBranchBlockCyclePeriod vertices frame.partition orbit) (codes orbit))
      (equivariantPartitionBlockOrbitListing vertices frame.partition).elements).val
end
section

def ElectionRMTMarkedMFrameNativeFilter {U : Type} (vertices : FiniteListing U)
    {permutation : LabelIso U U} {exchange : Bool} (frame : ElectionSPFixedProfileFrame permutation exchange)
    (state : ElectionOriginalBlockFiniteState) (codes : ElectionSPBranchBlockOrbit frame.partition→ElectionSPFiniteNetworkState) : Prop :=
  (electionOriginalExecutableStateAccept (electionSPFiniteReturnFrameNative vertices frame codes)=true ∧
    3≤electionRMTMarkedMPartitionPortCount vertices frame.partition.val frame.forward frame.backward) ∧
      electionSPFiniteReturnFrameNative vertices frame codes=state
end
section
variable {V : Type u}
noncomputable abbrev StrongSetBlockCyclePeriod (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  finiteOrbitPeriod (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
end
section
variable {V : Type u}
abbrev StrongSetBlockOrbit {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  PermutationOrbit (equivariantPartitionBlockPermutation partition)
end
section
variable {I : Type u} {J : Type w} {V : Type z}
def fiberEqualityLabels (fiber : I → Type z) {a b : I} (same : a = b) : LabelIso (fiber a) (fiber b) where
  forward x := same ▸ x
  backward x := same.symm ▸ x
  left_inverse := by cases same; intro x; rfl
  right_inverse := by cases same; intro x; rfl
end
section
variable {V : Type u}
theorem finite_orbit_period_exact (vertices : FiniteListing V) (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : ExactPermutationPeriod permutation
    (permutationOrbitRepresentative permutation orbit) (finiteOrbitPeriod vertices permutation orbit) := by sorry
end
section
variable {V : Type u}
theorem equivariant_partition_block_power {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (n : Nat) (v : V) : ((equivariantPartitionBlockPermutation
    partition).power n).forward (Quotient.mk partition.val v) = Quotient.mk partition.val ((permutation.power n).forward v) := by sorry
end
section
variable {V : Type u}
def strongSetBlockPower {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (n : Nat) (C : Quotient partition.val) :
    LabelIso (PartitionBlock partition.val C)
      (PartitionBlock partition.val (((equivariantPartitionBlockPermutation partition).power n).forward C)) where
  forward v := ⟨(permutation.power n).forward v.val,
    (equivariant_partition_block_power partition n v.val).symm.trans
      (congrArg ((equivariantPartitionBlockPermutation partition).power n).forward v.property)⟩
  backward v := ⟨(permutation.power n).backward v.val, by
    have same := equivariant_partition_block_power partition n ((permutation.power n).backward v.val)
    rw [(permutation.power n).right_inverse] at same
    have back := congrArg ((equivariantPartitionBlockPermutation partition).power n).backward
      (same.trans v.property)
    exact ((equivariantPartitionBlockPermutation partition).power n).left_inverse _ |>.symm.trans
      (back.trans (((equivariantPartitionBlockPermutation partition).power n).left_inverse C))⟩
  left_inverse v := Subtype.ext ((permutation.power n).left_inverse v.val)
  right_inverse v := Subtype.ext ((permutation.power n).right_inverse v.val)
end
section
variable {V : Type u}
noncomputable def strongSetOrbitBase {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) :=
  permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit
end
section
variable {V : Type u}
noncomputable def strongSetOrbitReturn (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) :
    LabelIso (PartitionBlock partition.val (strongSetOrbitBase partition orbit))
      (PartitionBlock partition.val (strongSetOrbitBase partition orbit)) :=
  (strongSetBlockPower partition (StrongSetBlockCyclePeriod vertices partition orbit) (strongSetOrbitBase partition orbit)).trans
    (fiberEqualityLabels (PartitionBlock partition.val)
      (finite_orbit_period_exact (quotientListing vertices partition.val)
        (equivariantPartitionBlockPermutation partition) orbit).2.1)
end
section
variable {U : Type}
variable {U W Z : Type}
noncomputable def electionSPBranchOrbitReturn (vertices : FiniteListing U)
    {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation)
    (orbit : ElectionSPBranchBlockOrbit partition) := strongSetOrbitReturn vertices partition orbit
end
section
variable {U W : Type}
abbrev ElectionSPNumericSeriesGetter := NumericCycleProfile→Bool→ElectionOriginalBlockFiniteState→Nat
end
section

structure ElectionSPNumericMassStage (mass : Nat) where
  series : (profile : NumericCycleProfile)→numericCycleProfileWeight profile=mass→Bool→ElectionOriginalBlockFiniteState→Nat
  sets : (profile : NumericCycleProfile)→numericCycleProfileWeight profile=mass→Bool→ElectionSPFiniteNetworkState→Nat
  gamma : (profile : NumericCycleProfile)→numericCycleProfileWeight profile=mass→Bool→ElectionSPFiniteNetworkState→Nat
end
section

abbrev ElectionSPNumericPriorStages (mass : Nat) := (smaller : Nat)→smaller<mass→ElectionSPNumericMassStage smaller
end
section
variable {U : Type}
abbrev ElectionSPFixedPoleFlags (exchange : Bool) :=
  {flags : Bool × Bool // (if exchange then flags.snd else flags.fst)=flags.fst ∧
    (if exchange then flags.fst else flags.snd)=flags.snd}
end
section
variable {V : Type u}
def boolListing : FiniteListing Bool where
  elements := [false, true]
  nodup := by simp
  complete := by intro b; cases b <;> simp
end
section
variable {U : Type}
variable {U I : Type}
noncomputable def electionSPFixedPoleFlagsListing (exchange : Bool) : FiniteListing (ElectionSPFixedPoleFlags exchange) :=
  subtypeListing (productListing boolListing boolListing) (fun flags =>
    (if exchange then flags.snd else flags.fst)=flags.fst ∧ (if exchange then flags.fst else flags.snd)=flags.snd)
end
section
variable {A : Type u} {B : A → Type w}
noncomputable def piListing (domain : FiniteListing A) (fibers : ∀ a, FiniteListing (B a))
    (defaultValue : ∀ a, B a) : FiniteListing (∀ a, B a) := by
  classical
  exact {
    elements := piCandidates (fun a => (fibers a).elements) defaultValue domain.elements
    nodup := piCandidates_nodup _ _ domain.nodup (fun a => (fibers a).nodup)
    complete := by
      intro f
      obtain ⟨g, member, agrees⟩ := piCandidates_cover (fun a => (fibers a).elements)
        defaultValue (fun a => (fibers a).complete) domain.elements f
      have same : g = f := funext (fun a => agrees a (domain.complete a))
      exact same ▸ member }
end
section
variable {A : Type u} {B : A → Type w}
noncomputable def generalPiListing (domain : FiniteListing A)
    (fibers : ∀ a, FiniteListing (B a)) : FiniteListing (∀ a, B a) := by
  classical
  by_cases populated : ∀ a, Nonempty (B a)
  · exact piListing domain fibers (fun a => Classical.choice (populated a))
  · exact ⟨[], List.nodup_nil, fun f => False.elim (populated (fun a => ⟨f a⟩))⟩
end
section
variable {V W A : Type}
noncomputable def electionMSOBoolFunctionListing (domain : FiniteListing A) : FiniteListing (A → Bool) :=
  generalPiListing domain (fun _ => electionMSOBoolListing)
end
section
variable {V W A : Type}
noncomputable def electionMSOAtomicBitsListing (poles mobile sets : Nat) : FiniteListing (ElectionMSOAtomicBits poles mobile sets) :=
  let vertices := finListing (mobile+poles)
  let pairs := generalPiListing vertices (fun _ => electionMSOBoolFunctionListing vertices)
  productListing pairs (productListing pairs
    (generalPiListing vertices (fun _ => electionMSOBoolFunctionListing (finListing sets))))
end
section
variable {V W A : Type}
noncomputable def electionMSOFiniteTypeListing (poles mobile sets : Nat) :
    (rank : Nat) → FiniteListing (ElectionMSOFiniteType poles mobile sets rank)
  | 0 => electionMSOAtomicBitsListing poles mobile sets
  | rank+1 => productListing (electionMSOAtomicBitsListing poles mobile sets)
    (productListing
      (generalPiListing (finListing mobile) (fun _ => electionMSOBoolFunctionListing (electionMSOFiniteTypeListing poles mobile sets rank)))
      (generalPiListing (finListing sets) (fun _ => electionMSOBoolFunctionListing (electionMSOFiniteTypeListing poles mobile sets rank))))
end
section
variable {U : Type}
variable {I J U : Type}
noncomputable def electionSPFiniteGeneratedStateListing : FiniteListing ElectionSPFiniteNetworkState :=
  subtypeListing (electionMSOFiniteTypeListing 2 8 8 8) ElectionSPGeneratedState
end
section
variable {U : Type}
noncomputable def electionSPGammaFlagAcceptedNativeListing {exchange : Bool} (flags : ElectionSPFixedPoleFlags exchange)
    (state : ElectionOriginalBlockFiniteState) :=
  subtypeListing electionSPFiniteGeneratedStateListing
    (fun code => electionOriginalExecutablePoleClosureMap flags.val.fst flags.val.snd code.val=state)
end
section
variable {U : Type}
abbrev ElectionSPStrictGammaLookup (bound : Nat) :=
  (profile : NumericCycleProfile)→numericCycleProfileWeight profile<bound→Bool→ElectionSPFiniteNetworkState→Nat
end
section
variable {U W : Type}
abbrev ElectionSPNumericGammaGetter := NumericCycleProfile→Bool→ElectionSPFiniteNetworkState→Nat
end
section
variable {U : Type}
noncomputable def electionSPExtendStrictGammaLookup (bound : Nat) (lookup : ElectionSPStrictGammaLookup bound) : ElectionSPNumericGammaGetter :=
  fun profile exchange code => if smaller : numericCycleProfileWeight profile<bound then lookup profile smaller exchange code else 0
end
section
variable {U W : Type}
noncomputable def electionSPAfterOrdinaryJointsProfile (vertices : FiniteListing U) (permutation : LabelIso U U) (n : Nat) : NumericCycleProfile where
  bound := vertices.elements.length
  multiplicity length := (actualPermutationNumericProfile vertices permutation).multiplicity length-(if length=1 then n else 0)
  zero := by
    change PermutationOrbitInventory vertices permutation 0-(if (0 : Nat)=1 then n else 0)=0
    rw [permutation_orbit_inventory_zero]
    exact Nat.zero_sub _
  outside length above := by rw [(actualPermutationNumericProfile vertices permutation).outside length above];exact Nat.zero_sub _
end
section
variable {U W : Type}
noncomputable def electionSPAfterReversingJointsProfile (vertices : FiniteListing U) (permutation : LabelIso U U) (n : Nat) : NumericCycleProfile where
  bound := vertices.elements.length
  multiplicity length := PermutationOrbitInventory vertices permutation length-
    ((if length=2 then n/2 else 0)+(if length=1 then n%2 else 0))
  zero := by rw [permutation_orbit_inventory_zero];exact Nat.zero_sub _
  outside length above := by
    have outside := (actualPermutationNumericProfile vertices permutation).outside length above
    change PermutationOrbitInventory vertices permutation length=0 at outside
    rw [outside]
    exact Nat.zero_sub _
end
section
variable {U W : Type}
def electionSPFallingPhysicalChoices : Nat→Nat→Nat
  | _,0 => 1
  | available,n+1 => available*electionSPFallingPhysicalChoices (available-1) n
end
section
variable {V : Type u}
def LabelIso.identity (V : Type u) : LabelIso V V where
  forward := id
  backward := id
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl
end
section
variable {U W : Type}
def electionSPNumericJointPermutation (profile : NumericCycleProfile) (n : Nat) :=
  (LabelIso.identity (Fin n)).sum (numericCycleProfilePermutation profile)
end
section
variable {U W : Type}
noncomputable def electionSPNumericJointPopulationListing (profile : NumericCycleProfile) (n : Nat) :=
  sumListing (finListing n) (numericCycleProfileVertexListing profile)
end
section
variable {U W : Type}
abbrev ElectionSPInjectivePhysicalTuple (U : Type) (n : Nat) := {joint : Fin n→U // ∀ i j,joint i=joint j → i=j}
end
section
variable {U W : Type}
abbrev ElectionSPOrdinaryFixedJointTuple (permutation : LabelIso U U) (n : Nat) :=
  ElectionSPInjectivePhysicalTuple (PermutationFixedPoint permutation) n
end
section
variable {U W : Type}
def electionSPNumericSelectedJoints (profile : NumericCycleProfile) (n : Nat) :
    ElectionSPOrdinaryFixedJointTuple (electionSPNumericJointPermutation profile n) n :=
  ⟨fun j => ⟨Sum.inl j,rfl⟩,fun _ _ same => Sum.inl.inj (congrArg Subtype.val same)⟩
end
section
variable {U : Type}
def electionSPNativeSeriesWord : List ElectionOriginalBlockFiniteState → Option ElectionOriginalBlockFiniteState
  | [] => none
  | first :: rest => some (rest.foldl (electionOriginalExecutableGlueState true) first)
end
section
variable {U W : Type}
noncomputable def electionSPNumericSeriesWordCoefficient (gamma : ElectionSPNumericGammaGetter) {m : Nat}
    (profiles : Fin m→NumericCycleProfile) (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((subtypeListing (generalPiListing (finListing m) (fun _ => electionSPFiniteGeneratedStateListing))
    (fun codes => electionSPNativeSeriesWord ((List.finRange m).map (fun i => (codes i).val))=some state)).elements.map (fun codes =>
      ((finListing m).elements.map (fun i => gamma (profiles i) false (codes.val i))).prod)).sum
end
section
variable {V : Type u} {I : Type w}
abbrev ColorPopulationVector (vertices : FiniteListing V) (I : Type w) :=
  I → Fin (vertices.elements.length + 1)
end
section
variable {V : Type u} {C : Type w}
abbrev FiberColorPopulationMatrix (vertices : FiniteListing V) (tag : V → C)
    (cells : C → Type z) :=
  ∀ c, ColorPopulationVector (tagFiberListing vertices tag c) (cells c)
end
section
variable {U W : Type}
def electionSPOrdinaryJointPhysical {permutation : LabelIso U U} {n : Nat} (joints : ElectionSPOrdinaryFixedJointTuple permutation n) (j : Fin n) : U :=
  (joints.val j).val
end
section
variable {U W : Type}
abbrev ElectionSPOrdinaryJointRemaining {permutation : LabelIso U U} {n : Nat} (joints : ElectionSPOrdinaryFixedJointTuple permutation n) :=
  {v : U // ∀ j,v≠electionSPOrdinaryJointPhysical joints j}
end
section
variable {U W : Type}
noncomputable def electionSPOrdinaryRemainingListing (vertices : FiniteListing U) {permutation : LabelIso U U} {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n) : FiniteListing (ElectionSPOrdinaryJointRemaining joints) :=
  subtypeListing vertices _
end
section
variable {U W : Type}
def electionSPOrdinaryRemainingPermutation (permutation : LabelIso U U) {n : Nat} (joints : ElectionSPOrdinaryFixedJointTuple permutation n) :
    LabelIso (ElectionSPOrdinaryJointRemaining joints) (ElectionSPOrdinaryJointRemaining joints) where
  forward v := ⟨permutation.forward v.val,fun j same => v.property j
    (label_iso_injective permutation (same.trans (joints.val j).property.symm))⟩
  backward v := ⟨permutation.backward v.val,fun j same => v.property j
    ((permutation.right_inverse v.val).symm.trans ((congrArg permutation.forward same).trans (joints.val j).property))⟩
  left_inverse v := Subtype.ext (permutation.left_inverse v.val)
  right_inverse v := Subtype.ext (permutation.right_inverse v.val)
end
section
variable {V : Type u}
theorem finite_orbit_period_bounded (vertices : FiniteListing V) (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : finiteOrbitPeriod vertices permutation orbit
    ≤ vertices.elements.length := by sorry
end
section
variable {U W : Type}
noncomputable def electionSPOrdinaryOwnerLengthTag (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n)
    (orbit : PermutationOrbit (electionSPOrdinaryRemainingPermutation permutation joints)) :
    Fin ((electionSPOrdinaryRemainingListing vertices joints).elements.length+1) :=
  ⟨finiteOrbitPeriod (electionSPOrdinaryRemainingListing vertices joints) (electionSPOrdinaryRemainingPermutation permutation joints) orbit,
    Nat.lt_succ_of_le (finite_orbit_period_bounded _ _ _)⟩
end
section
variable {U W : Type}
noncomputable def electionSPOrdinaryOwnerOrbitListing (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n) :=
  quotientListing (electionSPOrdinaryRemainingListing vertices joints)
    (permutationOrbitSetoid (electionSPOrdinaryRemainingPermutation permutation joints))
end
section
variable {U W : Type}
abbrev ElectionSPOrdinaryOwnerHistogram (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n) :=
  FiberColorPopulationMatrix (electionSPOrdinaryOwnerOrbitListing vertices permutation joints)
    (electionSPOrdinaryOwnerLengthTag vertices permutation joints) (fun _ => Fin (n+1))
end
section
variable {A : Type u} {C : Type w}
theorem selection_size_bound (labels : List C) (selected : C → Prop) : selectionSize labels selected ≤ labels.length := by sorry
end
section
variable {V : Type u}
theorem selection_size_listing (listing : FiniteListing V) (selected : V → Prop) : (subtypeListing listing selected).elements.length = selectionSize listing.elements selected := by
    sorry
end
section
variable {V : Type u} {I : Type w}
noncomputable def colorPopulationVector (vertices : FiniteListing V) (tag : V → I) :
    ColorPopulationVector vertices I := fun i =>
  ⟨(tagFiberListing vertices tag i).elements.length, by
    change (subtypeListing vertices (fun v => tag v = i)).elements.length < vertices.elements.length + 1
    rw [selection_size_listing]
    exact Nat.lt_succ_of_le (selection_size_bound _ _)⟩
end
section
variable {V : Type u} {C : Type w}
def splitFiberFunction (tag : V → C) (cells : C → Type z)
    (values : ∀ v, cells (tag v)) : ∀ c, TagFiber tag c → cells c :=
  fun _ vertex => vertex.property ▸ values vertex.val
end
section
variable {V : Type u} {C : Type w}
noncomputable def fiberColorPopulationMatrix (vertices : FiniteListing V) (tag : V → C)
    (cells : C → Type z) (values : ∀ v, cells (tag v)) : FiberColorPopulationMatrix vertices tag cells :=
  fun c => colorPopulationVector (tagFiberListing vertices tag c) (splitFiberFunction tag cells values c)
end
section
variable {U W : Type}
noncomputable def electionSPOrdinaryOwnerLengthHistogram (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n)
    (owners : PermutationOrbit (electionSPOrdinaryRemainingPermutation permutation joints)→Fin (n+1)) :=
  fiberColorPopulationMatrix (electionSPOrdinaryOwnerOrbitListing vertices permutation joints)
    (electionSPOrdinaryOwnerLengthTag vertices permutation joints) (fun _ => Fin (n+1)) owners
end
section
variable {U W : Type}
abbrev ElectionSPOrdinaryAllCycleOwners (permutation : LabelIso U U) :=
  Sigma (fun n => Sigma (fun joints : ElectionSPOrdinaryFixedJointTuple permutation n =>
    PermutationOrbit (electionSPOrdinaryRemainingPermutation permutation joints)→Fin (n+1)))
end
section
variable {U W : Type}
abbrev ElectionSPOrdinaryCycleOwnerCell (permutation : LabelIso U U) (pattern : ElectionSPOrdinaryAllCycleOwners permutation)
    (i : Fin (pattern.fst+1)) :=
  {v : ElectionSPOrdinaryJointRemaining pattern.snd.fst //
    pattern.snd.snd (permutationOrbitOf (electionSPOrdinaryRemainingPermutation permutation pattern.snd.fst) v)=i}
end
section
variable {U W : Type}
noncomputable def electionSPOrdinaryCycleOwnerCellListing (vertices : FiniteListing U) (permutation : LabelIso U U)
    (pattern : ElectionSPOrdinaryAllCycleOwners permutation) (i : Fin (pattern.fst+1)) : FiniteListing (ElectionSPOrdinaryCycleOwnerCell permutation pattern i) :=
  subtypeListing (electionSPOrdinaryRemainingListing vertices pattern.snd.fst) _
end
section
variable {U W : Type}
def electionSPOrdinaryCycleOwnerCellPermutation (permutation : LabelIso U U) (pattern : ElectionSPOrdinaryAllCycleOwners permutation)
    (i : Fin (pattern.fst+1)) : LabelIso (ElectionSPOrdinaryCycleOwnerCell permutation pattern i) (ElectionSPOrdinaryCycleOwnerCell permutation pattern i) :=
  let remaining := electionSPOrdinaryRemainingPermutation permutation pattern.snd.fst
  {
    forward := fun v => ⟨remaining.forward v.val,
      (congrArg pattern.snd.snd (permutation_orbit_forward remaining v.val)).trans v.property⟩
    backward := fun v => ⟨remaining.backward v.val,
      (congrArg pattern.snd.snd ((permutation_orbit_forward remaining (remaining.backward v.val)).symm.trans
        (congrArg (permutationOrbitOf remaining) (remaining.right_inverse v.val)))).trans v.property⟩
    left_inverse := fun v => Subtype.ext (remaining.left_inverse v.val)
    right_inverse := fun v => Subtype.ext (remaining.right_inverse v.val) }
end
section
variable {U W : Type}
theorem election_sp_owner_profile_ENTIRE_actual_cell_inventory_IS_histogram_column (vertices : FiniteListing U) (permutation : LabelIso U U) (pattern :
    ElectionSPOrdinaryAllCycleOwners permutation) (i : Fin (pattern.fst+1)) (length : Fin ((electionSPOrdinaryRemainingListing vertices pattern.snd.fst).elements.length+1)) :
    PermutationOrbitInventory (electionSPOrdinaryCycleOwnerCellListing vertices permutation pattern i) (electionSPOrdinaryCycleOwnerCellPermutation permutation pattern i)
    length.val= (electionSPOrdinaryOwnerLengthHistogram vertices permutation pattern.snd.fst pattern.snd.snd length i).val := by sorry
end
section
variable {U W : Type}
noncomputable def electionSPOrdinaryHistogramColumnProfile (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n) (matrix : ElectionSPOrdinaryOwnerHistogram vertices permutation joints)
    (realized : ∃ owners,electionSPOrdinaryOwnerLengthHistogram vertices permutation joints owners=matrix) (i : Fin (n+1)) : NumericCycleProfile where
  bound := (electionSPOrdinaryRemainingListing vertices joints).elements.length
  multiplicity length := if within : length≤(electionSPOrdinaryRemainingListing vertices joints).elements.length then
    (matrix ⟨length,Nat.lt_succ_of_le within⟩ i).val else 0
  zero := by
    obtain ⟨owners,same⟩ := realized
    have zero := (election_sp_owner_profile_ENTIRE_actual_cell_inventory_IS_histogram_column vertices permutation ⟨n,⟨joints,owners⟩⟩ i ⟨0,by omega⟩).symm.trans
      (permutation_orbit_inventory_zero _ _)
    have numeric := congrArg (fun matrix => (matrix ⟨0,by omega⟩ i).val) same
    simp only [dite_eq_left (Nat.zero_le _)]
    exact numeric.symm.trans zero
  outside length above := dite_eq_right (by omega)
end
section
variable {V : Type u} {I : Type w}
noncomputable def colorPopulationVectorListing (vertices : FiniteListing V) (classes : FiniteListing I) :
    FiniteListing (ColorPopulationVector vertices I) :=
  generalPiListing classes (fun _ => finListing (vertices.elements.length + 1))
end
section
variable {V : Type u} {C : Type w}
noncomputable def fiberColorPopulationMatrixListing (vertices : FiniteListing V)
    (classes : FiniteListing C) (tag : V → C) (cells : C → Type z)
    (cellClasses : ∀ c, FiniteListing (cells c)) : FiniteListing (FiberColorPopulationMatrix vertices tag cells) :=
  generalPiListing classes (fun c => colorPopulationVectorListing (tagFiberListing vertices tag c) (cellClasses c))
end
section
variable {U W : Type}
noncomputable def electionSPOrdinaryOwnerHistogramListing (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n) : FiniteListing (ElectionSPOrdinaryOwnerHistogram vertices permutation joints) :=
  fiberColorPopulationMatrixListing (electionSPOrdinaryOwnerOrbitListing vertices permutation joints)
    (finListing ((electionSPOrdinaryRemainingListing vertices joints).elements.length+1))
    (electionSPOrdinaryOwnerLengthTag vertices permutation joints) (fun _ => Fin (n+1)) (fun _ => finListing (n+1))
end
section
variable {V : Type u} {I : Type w}
noncomputable def colorPopulationVectorCoefficient (vertices : FiniteListing V)
    (classes : FiniteListing I) (counts : ColorPopulationVector vertices I) : Nat :=
  if ∃ tag : V → I, colorPopulationVector vertices tag = counts then
    Factorial vertices.elements.length / (classes.elements.map (fun i => Factorial (counts i).val)).prod
  else 0
end
section
variable {U W : Type}
noncomputable def electionSPOrdinaryOwnerHistogramMultinomial (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n) (matrix : ElectionSPOrdinaryOwnerHistogram vertices permutation joints) : Nat :=
  ((finListing ((electionSPOrdinaryRemainingListing vertices joints).elements.length+1)).elements.map (fun length =>
    colorPopulationVectorCoefficient
      (tagFiberListing (electionSPOrdinaryOwnerOrbitListing vertices permutation joints) (electionSPOrdinaryOwnerLengthTag vertices permutation joints) length)
      (finListing (n+1)) (matrix length))).prod
end
section
variable {U : Type}
noncomputable def electionSPZeroShortCircuitWeightedSum {A : Type u} (indices : List A) (weight value : A→Nat) : Nat :=
  (indices.map (fun index => if weight index=0 then 0 else weight index * value index)).sum
end
section
variable {U : Type}
noncomputable def electionSPNumericShortCircuitOrdinaryCoefficient (gamma : ElectionSPNumericGammaGetter) (profile : NumericCycleProfile) (n : Nat)
    (state : ElectionOriginalBlockFiniteState) : Nat :=
  let vertices := electionSPNumericJointPopulationListing profile n
  let permutation := electionSPNumericJointPermutation profile n
  let joints := electionSPNumericSelectedJoints profile n
  electionSPZeroShortCircuitWeightedSum (electionSPOrdinaryOwnerHistogramListing vertices permutation joints).elements
    (electionSPOrdinaryOwnerHistogramMultinomial vertices permutation joints)
    (fun matrix => if realized : ∃ owners,electionSPOrdinaryOwnerLengthHistogram vertices permutation joints owners=matrix then
      electionSPNumericSeriesWordCoefficient gamma (electionSPOrdinaryHistogramColumnProfile vertices permutation joints matrix realized) state else 0)
end
section
variable {U W Z A B : Type}
def electionSPFlatPositionAction (exchange : Bool) (n : Nat) : LabelIso (Fin n) (Fin n) :=
  if exchange then ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩ else LabelIso.identity _
end
section
variable {U W : Type}
noncomputable def electionSPActualOwnerHistogramLengthTag (vertices : FiniteListing U) (source : LabelIso U U)
    (orbit : PermutationOrbit source) : Fin (vertices.elements.length+1) :=
  ⟨finiteOrbitPeriod vertices source orbit,Nat.lt_succ_of_le (finite_orbit_period_bounded vertices source orbit)⟩
end
section
variable {U W : Type}
abbrev ElectionSPActualOwnerHistogramMatrix (vertices : FiniteListing U) (source : LabelIso U U) (target : LabelIso W W) :=
  FiberColorPopulationMatrix (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source)
    (fun _ => PermutationOrbit target)
end
section
variable {U : Type}
noncomputable def electionSPReflectedOwnerCyclePeriod (m : Nat)
    (orbit : PermutationOrbit (electionSPFlatPositionAction true m)) : Nat :=
  finiteOrbitPeriod (finListing m) (electionSPFlatPositionAction true m) orbit
end
section
variable {U : Type}
noncomputable def electionSPReflectedHistogramColumnProfile (vertices : FiniteListing U) (source : LabelIso U U) (m : Nat)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source (electionSPFlatPositionAction true m))
    (orbit : PermutationOrbit (electionSPFlatPositionAction true m)) : NumericCycleProfile where
  bound := vertices.elements.length
  multiplicity q := if q=0 then 0 else if within : electionSPReflectedOwnerCyclePeriod m orbit*q≤vertices.elements.length then
    (matrix ⟨electionSPReflectedOwnerCyclePeriod m orbit*q,Nat.lt_succ_of_le within⟩ orbit).val else 0
  zero := by rw [ite_eq_left rfl]
  outside q above := by
    have nonzero : q≠0 := by omega
    have positive := finite_orbit_period_positive (finListing m) (electionSPFlatPositionAction true m) orbit
    change 0<electionSPReflectedOwnerCyclePeriod m orbit at positive
    have product : q≤electionSPReflectedOwnerCyclePeriod m orbit*q := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right q (Nat.succ_le_of_lt positive)
    have beyond : ¬electionSPReflectedOwnerCyclePeriod m orbit*q≤vertices.elements.length := by omega
    rw [ite_eq_right nonzero,dite_eq_right beyond]
end
section
variable {U W : Type}
noncomputable def electionSPReflectedHistogramListing (vertices : FiniteListing U) (source : LabelIso U U) (m : Nat) :
    FiniteListing (ElectionSPActualOwnerHistogramMatrix vertices source (electionSPFlatPositionAction true m)) :=
  fiberColorPopulationMatrixListing (permutationOrbitListing vertices source) (finListing (vertices.elements.length+1))
    (electionSPActualOwnerHistogramLengthTag vertices source) (fun _ => PermutationOrbit (electionSPFlatPositionAction true m))
    (fun _ => permutationOrbitListing (finListing m) (electionSPFlatPositionAction true m))
end
section
variable {U W : Type}
noncomputable def electionSPReflectedHistogramPhaseCoefficient (m length : Nat)
    (color : PermutationOrbit (electionSPFlatPositionAction true m)) : Nat :=
  if finiteOrbitPeriod (finListing m) (electionSPFlatPositionAction true m) color=1 then 1 else if length%2=0 then 2 else 0
end
section
variable {U W : Type}
noncomputable def electionSPReflectedHistogramMultinomialPhaseFactor (vertices : FiniteListing U) (source : LabelIso U U) (m : Nat)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source (electionSPFlatPositionAction true m)) : Nat :=
  ((finListing (vertices.elements.length+1)).elements.map (fun length =>
    colorPopulationVectorCoefficient
      (tagFiberListing (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source) length)
      (permutationOrbitListing (finListing m) (electionSPFlatPositionAction true m)) (matrix length) *
    ((permutationOrbitListing (finListing m) (electionSPFlatPositionAction true m)).elements.map (fun color =>
      electionSPReflectedHistogramPhaseCoefficient m length.val color ^ (matrix length color).val)).prod)).prod
end
section
variable {U : Type}
noncomputable def electionSPGraphInvolutionReturnExchange {I : Type} (positions : LabelIso I I) (first : I) : Bool :=
  if positions.forward first=first then true else false
end
section
variable {U : Type}
noncomputable def electionSPReflectedOwnerCycleFirst (m : Nat)
    (orbit : PermutationOrbit (electionSPFlatPositionAction true m)) : Fin (electionSPReflectedOwnerCyclePeriod m orbit) :=
  ⟨0,finite_orbit_period_positive (finListing m) (electionSPFlatPositionAction true m) orbit⟩
end
section
variable {U : Type}
noncomputable def electionSPReflectedOwnerCyclePermutation (m : Nat)
    (orbit : PermutationOrbit (electionSPFlatPositionAction true m)) :=
  cyclicPermutation (electionSPReflectedOwnerCyclePeriod m orbit)
    (finite_orbit_period_positive (finListing m) (electionSPFlatPositionAction true m) orbit)
end
section
variable {U : Type}
noncomputable def electionSPReflectedOwnerOrbitReturnExchange (m : Nat)
    (orbit : PermutationOrbit (electionSPFlatPositionAction true m)) :=
  electionSPGraphInvolutionReturnExchange (electionSPReflectedOwnerCyclePermutation m orbit) (electionSPReflectedOwnerCycleFirst m orbit)
end
section
variable {U : Type}
noncomputable def electionSPReflectedOwnerCyclePositionLabels (m : Nat) :=
  (finitePermutationCycleLabels (finListing m) (electionSPFlatPositionAction true m)).symm
end
section
variable {U : Type}
noncomputable def electionSPReflectedOwnerReturnCodeAt (m : Nat)
    (codes : PermutationOrbit (electionSPFlatPositionAction true m)→ElectionSPFiniteNetworkState)
    (orbit : PermutationOrbit (electionSPFlatPositionAction true m)) (k : Fin (electionSPReflectedOwnerCyclePeriod m orbit)) :=
  if k=electionSPReflectedOwnerCycleFirst m orbit then (codes orbit).val
    else electionOriginalExecutablePoleSwap (codes orbit).val
end
section
variable {U : Type}
noncomputable def electionSPReflectedOwnerReturnCodeWord (m : Nat)
    (codes : PermutationOrbit (electionSPFlatPositionAction true m)→ElectionSPFiniteNetworkState) :=
  (List.finRange m).map (fun i =>
    let point := (electionSPReflectedOwnerCyclePositionLabels m).backward i
    electionSPReflectedOwnerReturnCodeAt m codes point.fst point.snd)
end
section
variable {U : Type}
noncomputable def electionSPReflectedOwnerReturnNativeCodesListing (m : Nat) (state : ElectionOriginalBlockFiniteState) :=
  subtypeListing (generalPiListing (permutationOrbitListing (finListing m) (electionSPFlatPositionAction true m))
    (fun _ => electionSPFiniteGeneratedStateListing))
    (fun codes => electionSPNativeSeriesWord (electionSPReflectedOwnerReturnCodeWord m codes)=some state)
end
section
variable {U : Type}
noncomputable def electionSPNumericShortCircuitReflectedCoefficient (gamma : ElectionSPNumericGammaGetter) (profile : NumericCycleProfile) (m : Nat)
    (state : ElectionOriginalBlockFiniteState) : Nat :=
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  electionSPZeroShortCircuitWeightedSum (electionSPReflectedHistogramListing vertices permutation m).elements
    (electionSPReflectedHistogramMultinomialPhaseFactor vertices permutation m)
    (fun matrix => ((electionSPReflectedOwnerReturnNativeCodesListing m state).elements.map (fun codes =>
      ((permutationOrbitListing (finListing m) (electionSPFlatPositionAction true m)).elements.map (fun orbit =>
        gamma (electionSPReflectedHistogramColumnProfile vertices permutation m matrix orbit)
          (electionSPReflectedOwnerOrbitReturnExchange m orbit) (codes.val orbit))).prod)).sum)
end
section
variable {V : Type u} {W : Type w}
noncomputable def permutationFixedPointListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (PermutationFixedPoint permutation) :=
  subtypeListing vertices _
end
section
variable {U W : Type}
abbrev ElectionSPOrdinaryPositiveJointOrder (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  {n : Fin ((permutationFixedPointListing vertices permutation).elements.length+1) // 0<n.val}
end
section
variable {U W : Type}
noncomputable def electionSPOrdinaryPositiveJointOrderListing (vertices : FiniteListing U) (permutation : LabelIso U U) :
    FiniteListing (ElectionSPOrdinaryPositiveJointOrder vertices permutation) :=
  subtypeListing (finListing ((permutationFixedPointListing vertices permutation).elements.length+1)) _
end
section
variable {U W : Type}
abbrev ElectionSPReversingPositiveJointOrder (vertices : FiniteListing U) :=
  {n : Fin (vertices.elements.length+1) // 0<n.val}
end
section
variable {U W : Type}
noncomputable def electionSPReversingPositiveJointOrderListing (vertices : FiniteListing U) :
    FiniteListing (ElectionSPReversingPositiveJointOrder vertices) :=
  subtypeListing (finListing (vertices.elements.length+1)) (fun n => 0<n.val)
end
section
variable {U : Type}
noncomputable def electionSPNumericShortCircuitSeriesOperator (gamma : ElectionSPNumericGammaGetter) (profile : NumericCycleProfile)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) : Nat :=
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  if exchange then
    electionSPZeroShortCircuitWeightedSum (electionSPReversingPositiveJointOrderListing vertices).elements
      (fun order => 2^(order.val.val/2) * electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices permutation 2) (order.val.val/2) *
        (if order.val.val%2=1 then (permutationFixedPointListing vertices permutation).elements.length else 1))
      (fun order => electionSPNumericShortCircuitReflectedCoefficient gamma
        (electionSPAfterReversingJointsProfile vertices permutation order.val.val) (order.val.val+1) state)
  else
    electionSPZeroShortCircuitWeightedSum (electionSPOrdinaryPositiveJointOrderListing vertices permutation).elements
      (fun order => electionSPFallingPhysicalChoices (permutationFixedPointListing vertices permutation).elements.length order.val.val)
      (fun order => electionSPNumericShortCircuitOrdinaryCoefficient gamma
        (electionSPAfterOrdinaryJointsProfile vertices permutation order.val.val) order.val.val state)
end
section
variable {U : Type}
noncomputable def electionSPNumericGuardedSeriesOperator (profile : NumericCycleProfile)
    (lookup : ElectionSPStrictGammaLookup (numericCycleProfileWeight profile)) (exchange : Bool) (state : ElectionOriginalBlockFiniteState) : Nat :=
  electionSPNumericShortCircuitSeriesOperator (electionSPExtendStrictGammaLookup (numericCycleProfileWeight profile) lookup) profile exchange state
end
section

noncomputable def electionSPNumericStageSeries (mass : Nat) (previous : ElectionSPNumericPriorStages mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) : Nat :=
  electionSPNumericGuardedSeriesOperator profile
    (fun next smaller mode native => (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).gamma next rfl mode native)
    exchange state
end
section
variable {U : Type}
abbrev ElectionSPBoundedSeriesLookup (bound : Nat) :=
  (profile : NumericCycleProfile)→numericCycleProfileWeight profile≤bound→Bool→ElectionOriginalBlockFiniteState→Nat
end
section
variable {U : Type}
abbrev ElectionSPStrictSetLookup (bound : Nat) :=
  (profile : NumericCycleProfile)→numericCycleProfileWeight profile<bound→Bool→ElectionSPFiniteNetworkState→Nat
end
section
variable {U : Type}
noncomputable def electionSPExtendBoundedSeriesLookup (bound : Nat) (lookup : ElectionSPBoundedSeriesLookup bound) : ElectionSPNumericSeriesGetter :=
  fun profile exchange code => if bounded : numericCycleProfileWeight profile≤bound then lookup profile bounded exchange code else 0
end
section
variable {U : Type}
noncomputable def electionSPExtendStrictSetLookup (bound : Nat) (lookup : ElectionSPStrictSetLookup bound) : ElectionSPNumericGammaGetter :=
  fun profile exchange code => if smaller : numericCycleProfileWeight profile<bound then lookup profile smaller exchange code else 0
end
section
variable {V : Type u}
abbrev AnchoredInvariantSelection (permutation : LabelIso V V) (anchor : V) :=
  {selected : InvariantPredicate permutation // selected.val anchor}
end
section
variable {U : Type}
variable {U I : Type}
abbrev ElectionSPParallelNativePair (state : ElectionSPFiniteNetworkState) :=
  {codes : ElectionSPFiniteNetworkState×ElectionSPFiniteNetworkState // electionSPFiniteParallel codes.fst codes.snd=state}
end
section
variable {V : Type u}
noncomputable def invariantPredicateListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (InvariantPredicate permutation) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _
end
section
variable {V : Type u}
noncomputable def anchoredInvariantSelectionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) : FiniteListing (AnchoredInvariantSelection permutation anchor) :=
  subtypeListing (invariantPredicateListing vertices permutation) (fun selected => selected.val anchor)
end
section
variable {U : Type}
noncomputable def electionSPNumericNonemptyProfileAnchor (profile : NumericCycleProfile) (positive : 0<numericCycleProfileWeight profile) : NumericCycleProfileVertex profile :=
  (numericCycleProfileVertexListing profile).elements[0]'(by
    have size := numeric_cycle_profile_vertex_weight profile
    omega)
end
section
variable {U : Type}
variable {U I : Type}
def electionSPDividedCycleSizes {slots : Nat} (length : Nat) (sizes : Fin (slots+1)→Nat) : Fin (slots+1)→Nat :=
  fun i => sizes i/(length+1)-1
end
section
variable {U : Type}
noncomputable def electionSPStandardReturnNativeStatesListing (length : Nat) (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :=
  subtypeListing electionSPFiniteGeneratedStateListing
    (fun native => (electionSPFiniteOrbitWeight exchange (length+1) native).val=state)
end
section
variable {U W : Type}
noncomputable def electionSPNumericStandardReturnWeight (series : ElectionSPNumericSeriesGetter) {slots : Nat}
    (length : Nat) (sizes : Fin (slots+1)→Nat) (exchange : Bool) (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((electionSPStandardReturnNativeStatesListing length exchange state).elements.map (fun native =>
    series (actualPermutationNumericProfile (returnCycleVertexListing sizes) (returnCyclePermutation sizes))
      (electionSPOrbitPoleParity exchange (length+1)) native.val.val)).sum
end
section
variable {U : Type}
variable {U I : Type}
abbrev ElectionSPPhysicalCycleCensus (permutation : LabelIso U U) :=
  Sigma (fun slots : Nat => Sigma (fun sizes : {sizes : Fin (slots+1)→Nat // ∀ i,0<sizes i} =>
    PermutationCycleAtlas permutation sizes.val sizes.property))
end
section
variable {I : Type u} {J : Type w} {V : Type u}
def dependentSigmaReindexLabels (labels : LabelIso I J) (fiber : J → Type z) :
    LabelIso (Sigma (fun i => fiber (labels.forward i))) (Sigma fiber) where
  forward data := ⟨labels.forward data.fst, data.snd⟩
  backward data := ⟨labels.backward data.fst, (labels.right_inverse data.fst).symm ▸ data.snd⟩
  left_inverse := by
    intro ⟨i, data⟩
    exact Sigma.ext (labels.left_inverse i) (eqRec_heq (labels.right_inverse (labels.forward i)).symm data)
  right_inverse := by
    intro ⟨j, data⟩
    exact Sigma.ext (labels.right_inverse j) (eqRec_heq (labels.right_inverse j).symm data)
end
section
variable {U : Type}
variable {U I : Type}
def electionSPCycleAtlasIndexLabels {J : Type} (indices : LabelIso I J) (sizes : I→Nat) :
    LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex (fun j => sizes (indices.backward j))) :=
  (dependentSigmaReindexLabels indices.symm (fun i => Fin (sizes i))).symm
end
section
variable {U : Type}
variable {U I : Type}
theorem election_sp_period_phase_ENTIRE_cycle_index_commutes {J : Type} (indices : LabelIso I J) (sizes : I→Nat) (positive : ∀ i,0<sizes i) (point : CyclicAtlasVertex sizes) :
    (electionSPCycleAtlasIndexLabels indices sizes).forward ((cyclicAtlasPermutation sizes positive).forward point)= (cyclicAtlasPermutation (fun j => sizes (indices.backward j))
    (fun j => positive (indices.backward j))).forward ((electionSPCycleAtlasIndexLabels indices sizes).forward point) := by sorry
end
section
variable {U : Type}
variable {U I : Type}
def electionSPCycleAtlasIndexChange {J : Type} (permutation : LabelIso U U)
    (sizes : I→Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (indices : LabelIso I J) :
    PermutationCycleAtlas permutation (fun j => sizes (indices.backward j)) (fun j => positive (indices.backward j)) where
  labels := atlas.labels.trans (electionSPCycleAtlasIndexLabels indices sizes)
  commutes point := (congrArg (electionSPCycleAtlasIndexLabels indices sizes).forward (atlas.commutes point)).trans
    (election_sp_period_phase_ENTIRE_cycle_index_commutes indices sizes positive (atlas.labels.forward point))
end
section
variable {U : Type}
variable {U I : Type}
noncomputable def electionSPPhysicalCycleCensus (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    ElectionSPPhysicalCycleCensus permutation := by
  let cycles := permutationOrbitListing vertices permutation
  have nonempty : 0<cycles.elements.length := List.length_pos_of_mem (cycles.complete (permutationOrbitOf permutation anchor))
  let slots := cycles.elements.length-1
  have count : cycles.elements.length=slots+1 := by dsimp [slots];omega
  let indices := (listingLabelIso cycles).trans (finLabelIso count)
  exact ⟨slots,⟨⟨fun i => finiteOrbitPeriod vertices permutation (indices.backward i),
    fun i => finite_orbit_period_positive vertices permutation (indices.backward i)⟩,
    electionSPCycleAtlasIndexChange permutation (finiteOrbitPeriod vertices permutation)
      (finite_orbit_period_positive vertices permutation) (finitePermutationCycleAtlas vertices permutation) indices⟩⟩
end
section
variable {U W : Type}
noncomputable def electionSPNumericTransitivePeriodKernel (series : ElectionSPNumericSeriesGetter) (vertices : FiniteListing U)
    (permutation : LabelIso U U) (anchor : U) (exchange : Bool) (state : ElectionSPFiniteNetworkState) : Nat :=
  let census := electionSPPhysicalCycleCensus vertices permutation anchor
  ((finListing vertices.elements.length).elements.map (fun length =>
    if (∀ i,(length.val+1)∣census.snd.fst.val i) then
      (length.val+1)^census.fst * electionSPNumericStandardReturnWeight series length.val
        (electionSPDividedCycleSizes length.val census.snd.fst.val) exchange state.val else 0)).sum
end
section
variable {U : Type}
variable {U I : Type}
noncomputable def electionSPParallelNativePairListing (state : ElectionSPFiniteNetworkState) : FiniteListing (ElectionSPParallelNativePair state) :=
  subtypeListing (productListing electionSPFiniteGeneratedStateListing electionSPFiniteGeneratedStateListing)
    (fun codes => electionSPFiniteParallel codes.fst codes.snd=state)
end
section
variable {U : Type}
noncomputable def electionSPNumericSetOperator (series : ElectionSPNumericSeriesGetter) (sets : ElectionSPNumericGammaGetter)
    (profile : NumericCycleProfile) (exchange : Bool) (code : ElectionSPFiniteNetworkState) : Nat :=
  if empty : numericCycleProfileWeight profile=0 then
    if code=electionSPFiniteUnit then 1 else 0
  else
    let vertices := numericCycleProfileVertexListing profile
    let permutation := numericCycleProfilePermutation profile
    let anchor := electionSPNumericNonemptyProfileAnchor profile (Nat.pos_of_ne_zero empty)
    ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected : AnchoredInvariantSelection permutation anchor =>
      ((electionSPParallelNativePairListing code).elements.map (fun codes : ElectionSPParallelNativePair code =>
        electionSPNumericTransitivePeriodKernel series (subtypeListing vertices selected.val.val) (invariantSubsetPermutation permutation selected.val)
          ⟨anchor,selected.property⟩ exchange codes.val.fst *
        sets (actualPermutationNumericProfile (subtypeListing vertices (fun v => ¬selected.val.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))) exchange codes.val.snd)).sum)).sum
end
section
variable {U : Type}
noncomputable def electionSPNumericGuardedSetOperator (profile : NumericCycleProfile)
    (series : ElectionSPBoundedSeriesLookup (numericCycleProfileWeight profile))
    (sets : ElectionSPStrictSetLookup (numericCycleProfileWeight profile))
    (exchange : Bool) (code : ElectionSPFiniteNetworkState) : Nat :=
  electionSPNumericSetOperator (electionSPExtendBoundedSeriesLookup (numericCycleProfileWeight profile) series)
    (electionSPExtendStrictSetLookup (numericCycleProfileWeight profile) sets) profile exchange code
end
section

noncomputable def electionSPNumericStageBoundedSeries (mass : Nat) (previous : ElectionSPNumericPriorStages mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass) :
    ElectionSPBoundedSeriesLookup (numericCycleProfileWeight profile) :=
  fun next bounded mode state => if equal : numericCycleProfileWeight next=mass then
    electionSPNumericStageSeries mass previous next equal mode state
  else (previous (numericCycleProfileWeight next) (by omega)).series next rfl mode state
end
section

noncomputable def electionSPNumericStageSets (mass : Nat) (previous : ElectionSPNumericPriorStages mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass)
    (exchange : Bool) (code : ElectionSPFiniteNetworkState) : Nat :=
  electionSPNumericGuardedSetOperator profile (electionSPNumericStageBoundedSeries mass previous profile same)
    (fun next smaller mode native => (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).sets next rfl mode native)
    exchange code
end
section
variable {U : Type}
noncomputable def electionSPNumericUnitNativeBase (profile : NumericCycleProfile) (state : ElectionOriginalBlockFiniteState) : Nat :=
  if numericCycleProfileWeight profile=0 ∧ electionSPFiniteUnit.val=state then 1 else 0
end
section

noncomputable def electionSPNumericStageGamma (mass : Nat) (previous : ElectionSPNumericPriorStages mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass)
    (exchange : Bool) (code : ElectionSPFiniteNetworkState) : Nat :=
  ((electionSPFixedPoleFlagsListing exchange).elements.map (fun flags =>
    ((electionSPGammaFlagAcceptedNativeListing flags code.val).elements.map (fun native =>
      electionSPNumericStageSets mass previous profile same exchange native.val)).sum)).sum -
    electionSPNumericStageSeries mass previous profile same exchange code.val - electionSPNumericUnitNativeBase profile code.val
end
section

noncomputable def electionSPNumericMassStageStep (mass : Nat) (previous : ElectionSPNumericPriorStages mass) : ElectionSPNumericMassStage mass where
  series := electionSPNumericStageSeries mass previous
  sets := electionSPNumericStageSets mass previous
  gamma := electionSPNumericStageGamma mass previous
end
section

noncomputable def electionSPNumericRecursiveStage : (mass : Nat)→ElectionSPNumericMassStage mass :=
  WellFounded.fix Nat.lt_wfRel.wf electionSPNumericMassStageStep
end
section

noncomputable def electionSPNumericSeriesEvaluator : ElectionSPNumericSeriesGetter :=
  fun profile mode state => (electionSPNumericRecursiveStage (numericCycleProfileWeight profile)).series profile rfl mode state
end
section

noncomputable def electionRMTMarkedMNumericOrbitWeight {U : Type} (vertices : FiniteListing U)
    {permutation : LabelIso U U} (exchange : Bool) (partition : EquivariantSetPartition permutation)
    (orbit : ElectionSPBranchBlockOrbit partition) (code : ElectionSPFiniteNetworkState) : Nat :=
  electionSPNumericSeriesEvaluator
    (actualPermutationNumericProfile (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (electionSPBranchOrbitReturn vertices partition orbit))
    (electionSPOrbitPoleParity exchange (ElectionSPBranchBlockCyclePeriod vertices partition orbit)) code.val
end
section

noncomputable def electionRMTMarkedMNumericFrameCoefficient {U : Type} (vertices : FiniteListing U)
    {permutation : LabelIso U U} {exchange : Bool} (frame : ElectionSPFixedProfileFrame permutation exchange)
    (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((subtypeListing (generalPiListing (equivariantPartitionBlockOrbitListing vertices frame.partition)
    (fun _ => electionSPFiniteGeneratedStateListing)) (ElectionRMTMarkedMFrameNativeFilter vertices frame state)).elements.map
      (fun codes => ((equivariantPartitionBlockOrbitListing vertices frame.partition).elements.map
        (fun orbit => electionRMTMarkedMNumericOrbitWeight vertices exchange frame.partition orbit (codes.val orbit))).prod)).sum
end
section
variable {U : Type}
def electionSPFixedProfileFrameHeaderLabels (permutation : LabelIso U U) (exchange : Bool) :
    LabelIso (ElectionSPFixedProfileFrame permutation exchange)
      (EquivariantSetPartition permutation × ElectionSPFixedPoleFlags exchange) where
  forward frame := ⟨frame.partition,⟨⟨frame.forward,frame.backward⟩,frame.forward_fixed,frame.backward_fixed⟩⟩
  backward data := ⟨data.fst,data.snd.val.fst,data.snd.val.snd,data.snd.property.1,data.snd.property.2⟩
  left_inverse _ := rfl
  right_inverse _ := rfl
end
section
variable {V : Type u}
noncomputable def equivariantSetPartitionListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EquivariantSetPartition permutation) :=
  subtypeListing (unrootedPartitionListing vertices) _
end
section
variable {A : Type u} {B : Type w}
noncomputable def uniqueList (xs : List A) : List A := by
  classical
  exact xs.foldr (fun a tail => if a ∈ tail then tail else a :: tail) []
end
section
variable {A : Type u} {B : Type w}
theorem mem_uniqueList {a : A} {xs : List A} : a ∈ uniqueList xs ↔ a ∈ xs := by sorry
end
section
variable {A : Type u} {B : Type w}
theorem uniqueList_nodup (xs : List A) : (uniqueList xs).Nodup := by sorry
end
section
variable {A : Type u} {B : Type w}
noncomputable def listingFromCover (xs : List A) (complete : ∀ a, a ∈ xs) : FiniteListing A :=
  ⟨uniqueList xs, uniqueList_nodup xs, fun a => mem_uniqueList.mpr (complete a)⟩
end
section
variable {U : Type}
noncomputable def electionSPFixedProfileFrameListing (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) : FiniteListing (ElectionSPFixedProfileFrame permutation exchange) :=
  let flags := subtypeListing (productListing boolListing boolListing)
    (fun flags : Bool × Bool => (if exchange then flags.snd else flags.fst)=flags.fst ∧
      (if exchange then flags.fst else flags.snd)=flags.snd)
  let headers := productListing (equivariantSetPartitionListing vertices permutation) flags
  let labels := electionSPFixedProfileFrameHeaderLabels permutation exchange
  listingFromCover (headers.elements.map labels.backward) (fun frame => List.mem_map.mpr
    ⟨labels.forward frame,headers.complete _,labels.left_inverse frame⟩)
end
section

noncomputable def electionRMTMarkedMPhysicalNativeEvaluator {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((electionSPFixedProfileFrameListing vertices permutation exchange).elements.map
    (fun frame => electionRMTMarkedMNumericFrameCoefficient vertices frame state)).sum
end
section

noncomputable def electionRMTMarkedMNumericNativeEvaluator (profile : NumericCycleProfile)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) : Nat :=
  electionRMTMarkedMPhysicalNativeEvaluator (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) exchange state
end
section

noncomputable def electionRMTMarkedMNumericFixedCount (profile : NumericCycleProfile) (exchange : Bool) : Nat :=
  (electionSPFiniteGeneratedStateListing.elements.map
    (fun state => electionRMTMarkedMNumericNativeEvaluator profile exchange state.val)).sum
end
section

def electionRMTPoleFrameMultiplicity (profile : NumericCycleProfile) (exchange : Bool) : Nat :=
  if exchange then 2*profile.multiplicity 2 else profile.multiplicity 1*(profile.multiplicity 1-1)
end
section

def electionRMTPoleRemovalProfile (profile : NumericCycleProfile) (exchange : Bool) : NumericCycleProfile where
  bound := profile.bound
  multiplicity length := profile.multiplicity length-(if exchange then (if length=2 then 1 else 0) else (if length=1 then 2 else 0))
  zero := by rw [profile.zero];exact Nat.zero_sub _
  outside length above := by rw [profile.outside length above];exact Nat.zero_sub _
end
section

noncomputable def electionRMTGlobalMExplicitPoleProfileCount (profile : NumericCycleProfile) : Nat :=
  (electionRMTPoleFrameMultiplicity profile false*
      electionRMTMarkedMNumericFixedCount (electionRMTPoleRemovalProfile profile false) false+
    electionRMTPoleFrameMultiplicity profile true*
      electionRMTMarkedMNumericFixedCount (electionRMTPoleRemovalProfile profile true) true)/2
end
section

def electionRMTLiteralBareBlockIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound [([1,1],mkRat 1 2),([2],mkRat 1 2)]
end
section
variable {V : Type u}
theorem nat_member_le_list_sum {n : Nat} {values : List Nat} (member : n ∈ values) : n ≤ values.sum := by sorry
end
section

def standaloneUnlabeledWordProfile (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) : NumericCycleProfile where
  bound := word.sum
  multiplicity := word.count
  zero := List.count_eq_zero_of_not_mem (fun present => Nat.lt_irrefl 0 (positive 0 present))
  outside _length beyond := List.count_eq_zero_of_not_mem
    (fun present => Nat.not_le_of_gt beyond (nat_member_le_list_sum present))
end
section

noncomputable def electionRMTNativeIndexWordValue (evaluate : NumericCycleProfile→Nat) (word : List Nat) : Rat :=
  if positive : ∀ length,length∈word→0<length then
    mkRat (evaluate (standaloneUnlabeledWordProfile word positive) : Int)
      (numericCycleCentralizerFactor (standaloneUnlabeledWordProfile word positive)) else 0
end
section

def pythonPartitionsSource (n maxpart : Nat) : List (List Nat) :=
  if n = 0 then [[]] else
    (List.finRange (min n maxpart)).reverse.flatMap (fun index =>
      let first := index.val + 1
      (pythonPartitionsSource (n - first) first).map (fun rest => first :: rest))
termination_by n
decreasing_by
  have bounded := index.isLt
  have within := Nat.min_le_left n maxpart
  omega
end
section

def pythonPartsSource (n : Nat) : List (List Nat) := (pythonPartitionsSource n n).map List.reverse
end
section

def electionRationalCycleCompleteKeys (bound : Nat) : List (List Nat) :=
  (List.range (bound+1)).flatMap pythonPartsSource
end
section

noncomputable def electionRMTNativeIndexComponent (bound : Nat) (evaluate : NumericCycleProfile→Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word => (word,electionRMTNativeIndexWordValue evaluate word)))
end
section

def electionRMTBoundaryIndexPhaseLabels (d : Nat) (positive : 0<d) (phase : Fin d×Bool) : LabelIso (Fin d) (Fin d) :=
  (electionSPFlatPositionAction phase.snd d).trans ((cyclicPermutation d positive).power phase.fst.val)
end
section

def electionRMTPhysicalPhaseNeg {degree : Nat} (phase : Fin degree) : Fin degree :=
  ⟨(degree-phase.val)%degree,Nat.mod_lt _ (by have bound := phase.isLt;omega)⟩
end
section

def electionRMTPhysicalDihedralPhaseInverse {degree : Nat} (phase : Fin degree×Bool) : Fin degree×Bool :=
  (if phase.snd then phase.fst else electionRMTPhysicalPhaseNeg phase.fst,phase.snd)
end
section

def electionRMTBoundaryCompensatedIndexLabels (n : Nat) (phase : Fin (n+2)×Bool) : LabelIso (Fin (n+2)) (Fin (n+2)) :=
  electionRMTBoundaryIndexPhaseLabels (n+2) (by omega) (electionRMTPhysicalDihedralPhaseInverse phase)
end
section

noncomputable def electionRMTNumericBoundaryProfileFactor (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) : Nat :=
  (((finListing (n+3)).elements.map (fun k => electionSPFallingPhysicalChoices (profile.multiplicity k.val)
    (PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k.val))).prod)*
      ((permutationOrbitListing (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase)).elements.map
        (finiteOrbitPeriod (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase))).prod
end
section

noncomputable def electionRMTNumericBoundaryRemovalProfile (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) : NumericCycleProfile where
  bound := profile.bound
  multiplicity k := profile.multiplicity k-
    PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k
  zero := by rw [profile.zero];exact Nat.zero_sub _
  outside k above := by rw [profile.outside k above];exact Nat.zero_sub _
end
section

noncomputable def electionRMTAllPhaseOwnerHistogramListing {U W : Type}
    (vertices : FiniteListing U) (targets : FiniteListing W) (source : LabelIso U U) (target : LabelIso W W) :
    FiniteListing (ElectionSPActualOwnerHistogramMatrix vertices source target) :=
  fiberColorPopulationMatrixListing (permutationOrbitListing vertices source) (finListing (vertices.elements.length+1))
    (electionSPActualOwnerHistogramLengthTag vertices source) (fun _ => PermutationOrbit target)
    (fun _ => permutationOrbitListing targets target)
end
section

noncomputable def electionRMTAllPhaseOwnerDivisorCoefficient {W : Type}
    (targets : FiniteListing W) (target : LabelIso W W) (length : Nat) (color : PermutationOrbit target) : Nat :=
  if finiteOrbitPeriod targets target color ∣ length then finiteOrbitPeriod targets target color else 0
end
section

noncomputable def electionRMTAllPhaseOwnerHistogramMultinomialFactor {U W : Type}
    (vertices : FiniteListing U) (targets : FiniteListing W) (source : LabelIso U U) (target : LabelIso W W)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source target) : Nat :=
  ((finListing (vertices.elements.length+1)).elements.map (fun length =>
    colorPopulationVectorCoefficient
      (tagFiberListing (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source) length)
      (permutationOrbitListing targets target) (matrix length) *
    ((permutationOrbitListing targets target).elements.map (fun color =>
      electionRMTAllPhaseOwnerDivisorCoefficient targets target length.val color ^ (matrix length color).val)).prod)).prod
end
section

def electionRMTNaturalOwnerIndexLabels (n power : Nat) (sign : Bool) : LabelIso (Fin (n+2)) (Fin (n+2)) :=
  (if sign then (electionSPFlatPositionAction true (n+2)).trans (cyclicPermutation (n+2) (by omega))
    else LabelIso.identity _).trans ((cyclicPermutation (n+2) (by omega)).power power)
end
section

abbrev ElectionRMTFiniteOwnerReturnOrbit (n : Nat) {degree : Nat} (phase : Fin degree×Bool) :=
  PermutationOrbit (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd)
end
section

theorem election_rmt_guarded_operator_ENTIRE_source_ZERO_length_row_empty {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) :
    (tagFiberListing (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source)
      ⟨0,by omega⟩).elements.length=0 := by sorry
end
section

noncomputable def electionRMTUnrestrictedOwnerHistogramColumnProfile {U I : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (slots : LabelIso I I)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source slots)
    (color : PermutationOrbit slots) (period : Nat) (positive : 0<period) : NumericCycleProfile where
  bound := vertices.elements.length
  multiplicity q := if within : period*q≤vertices.elements.length then
    (matrix ⟨period*q,Nat.lt_succ_of_le within⟩ color).val else 0
  zero := by
    simp only [Nat.mul_zero,dite_eq_left (Nat.zero_le _)]
    have bound := (matrix ⟨0,by omega⟩ color).isLt
    have empty := election_rmt_guarded_operator_ENTIRE_source_ZERO_length_row_empty vertices source
    omega
  outside q above := by
    have product : q≤period*q := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right q (Nat.succ_le_of_lt positive)
    exact dite_eq_right (by omega)
end
section

noncomputable def electionRMTFiniteOwnerHistogramColumnProfile {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (orbit : ElectionRMTFiniteOwnerReturnOrbit n phase) :=
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  electionRMTUnrestrictedOwnerHistogramColumnProfile vertices source slots matrix
    (permutationOrbitOf slots (permutationOrbitRepresentative slots orbit))
    (finiteOrbitPeriod (finListing (n+2)) slots orbit) (finite_orbit_period_exact (finListing (n+2)) slots orbit).1
end
section

def electionRMTCompleteWordGammaNativeWordResult {n : Nat} (codes : Fin (n+2)→ElectionSPFiniteNetworkState) :
    Option ElectionOriginalBlockFiniteState :=
  (electionSPNativeSeriesWord ((List.finRange (n+1)).map (fun i => (codes ⟨i.val+1,by have bound := i.isLt;omega⟩).val))).map
    (fun inner => electionOriginalExecutableGlueState false inner (codes ⟨0,by omega⟩).val)
end
section

def ElectionRMTCompleteWordGammaNativeAccepted {n : Nat} (codes : Fin (n+2)→ElectionSPFiniteNetworkState) : Prop :=
  ∃ output,electionRMTCompleteWordGammaNativeWordResult codes=some output ∧ electionOriginalExecutableStateAccept output=true
end
section

noncomputable def electionRMTFiniteOwnerPoleMode (n : Nat) {degree : Nat} (phase : Fin degree×Bool) (cell : Fin (n+2)) : Bool :=
  Bool.xor phase.snd (Bool.xor (decide (cell.val=0))
    (decide (((electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd).forward cell).val=0)))
end
section

def electionRMTGammaPowerPoleParity {I : Type} (slots : LabelIso I I) (exchange : I→Bool) : Nat→I→Bool
  | 0,_ => false
  | n+1,i => Bool.xor (electionRMTGammaPowerPoleParity slots exchange n i) (exchange ((slots.power n).forward i))
end
section

noncomputable def electionRMTGammaSlotCycleLabels {I : Type} (indices : FiniteListing I) (slots : LabelIso I I) :=
  (finitePermutationCycleLabels indices slots).symm
end
section

noncomputable def electionRMTGammaReturnedNativeExpansion {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (exchange : I→Bool)
    (codes : PermutationOrbit slots→ElectionSPFiniteNetworkState) : I→ElectionSPFiniteNetworkState :=
  fun i =>
    let point := (electionRMTGammaSlotCycleLabels indices slots).backward i
    electionSPFinitePoleAction
      (electionRMTGammaPowerPoleParity slots exchange point.snd.val (permutationOrbitRepresentative slots point.fst)) (codes point.fst)
end
section

def ElectionRMTFiniteReturnedNativeAccepted (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (codes : ElectionRMTFiniteOwnerReturnOrbit n phase→ElectionSPFiniteNetworkState) : Prop :=
  ElectionRMTCompleteWordGammaNativeAccepted (electionRMTGammaReturnedNativeExpansion (finListing (n+2)) _
    (electionRMTFiniteOwnerPoleMode n phase) codes)
end
section

noncomputable def electionRMTFiniteReturnedNativeListing (n : Nat) {degree : Nat} (phase : Fin degree×Bool) :=
  subtypeListing (generalPiListing (permutationOrbitListing (finListing (n+2))
    (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (fun _ => electionSPFiniteGeneratedStateListing)) (ElectionRMTFiniteReturnedNativeAccepted n phase)
end
section

def electionRMTWordPhasePowerOrientation (sign : Bool) (power : Nat) : Bool :=
  if sign then decide (power%2=1) else false
end
section

noncomputable def electionSPNumericGammaEvaluator : ElectionSPNumericGammaGetter :=
  fun profile mode code => (electionSPNumericRecursiveStage (numericCycleProfileWeight profile)).gamma profile rfl mode code
end
section

noncomputable def electionRMTFiniteHistogramGammaNativeWeight {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)) : Nat :=
  ((electionRMTFiniteReturnedNativeListing n phase).elements.map (fun codes =>
    ((permutationOrbitListing (finListing (n+2)) _).elements.map (fun orbit =>
      electionSPNumericGammaEvaluator (electionRMTFiniteOwnerHistogramColumnProfile vertices source n phase matrix orbit)
        (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (finListing (n+2)) _ orbit)) (codes.val orbit))).prod)).sum
end
section

noncomputable def electionRMTFiniteHistogramGammaOperator {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool) : Nat :=
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  ((electionRMTAllPhaseOwnerHistogramListing vertices (finListing (n+2)) source slots).elements.map (fun matrix =>
    electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices (finListing (n+2)) source slots matrix *
      electionRMTFiniteHistogramGammaNativeWeight vertices source n phase matrix)).sum
end
section

noncomputable def electionRMTNumericHistogramGammaOperator (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) : Nat :=
  electionRMTFiniteHistogramGammaOperator (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) n phase
end
section

noncomputable def electionRMTNumericRPhaseNumerator (profile : NumericCycleProfile) (n : Nat) : Nat :=
  ((productListing (finListing (n+2)) boolListing).elements.map (fun phase =>
    electionRMTNumericBoundaryProfileFactor profile n phase *
      electionRMTNumericHistogramGammaOperator (electionRMTNumericBoundaryRemovalProfile profile n phase) n phase)).sum
end
section

noncomputable def electionRMTNumericOriginalRCount (profile : NumericCycleProfile) (degree : Nat) : Nat :=
  if 3≤degree then electionRMTNumericRPhaseNumerator profile (degree-2)/(2*degree) else 0
end
section

noncomputable def electionRMTNumericGlobalOriginalRCount (profile : NumericCycleProfile) : Nat :=
  ((finListing (numericCycleProfileWeight profile+1)).elements.map (fun degree => electionRMTNumericOriginalRCount profile degree.val)).sum
end
section

abbrev ElectionRMTClosingNativeAcceptedPair :=
  {states : ElectionOriginalBlockFiniteState×ElectionOriginalBlockFiniteState //
    electionOriginalExecutableStateAccept (electionOriginalExecutableGlueState false states.fst states.snd)=true}
end
section
variable {V W A : Type}
noncomputable def electionOriginalBlockFiniteStateListing : FiniteListing ElectionOriginalBlockFiniteState :=
  electionMSOFiniteTypeListing 2 8 8 8
end
section

noncomputable def electionRMTClosingNativeAcceptedPairListing : FiniteListing ElectionRMTClosingNativeAcceptedPair :=
  subtypeListing (productListing electionOriginalBlockFiniteStateListing electionOriginalBlockFiniteStateListing) _
end
section

noncomputable def electionRMTCompleteNumericGammaNativeGetter (profile : NumericCycleProfile)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) : Nat :=
  if generated : ElectionSPGeneratedState state then electionSPNumericGammaEvaluator profile exchange ⟨state,generated⟩ else 0
end
section
variable {U W : Type}
noncomputable def electionSPNumericOrdinaryHistogramCoefficient (gamma : ElectionSPNumericGammaGetter) (profile : NumericCycleProfile) (n : Nat)
    (state : ElectionOriginalBlockFiniteState) : Nat :=
  let vertices := electionSPNumericJointPopulationListing profile n
  let permutation := electionSPNumericJointPermutation profile n
  let joints := electionSPNumericSelectedJoints profile n
  ((electionSPOrdinaryOwnerHistogramListing vertices permutation joints).elements.map (fun matrix =>
    electionSPOrdinaryOwnerHistogramMultinomial vertices permutation joints matrix *
      (if realized : ∃ owners,electionSPOrdinaryOwnerLengthHistogram vertices permutation joints owners=matrix then
        electionSPNumericSeriesWordCoefficient gamma (electionSPOrdinaryHistogramColumnProfile vertices permutation joints matrix realized) state
       else 0))).sum
end
section

noncomputable def electionRMTOpenOrdinaryDegreeNumericHistogram {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((electionSPOrdinaryPositiveJointOrderListing vertices permutation).elements.map (fun order =>
    if order.val.val+2=degree then
      electionSPFallingPhysicalChoices (permutationFixedPointListing vertices permutation).elements.length order.val.val *
        electionSPNumericOrdinaryHistogramCoefficient electionSPNumericGammaEvaluator
          (electionSPAfterOrdinaryJointsProfile vertices permutation order.val.val) order.val.val state
    else 0)).sum
end
section
variable {U W : Type}
noncomputable def electionSPNumericReflectedHistogramCoefficient (gamma : ElectionSPNumericGammaGetter) (profile : NumericCycleProfile) (m : Nat)
    (state : ElectionOriginalBlockFiniteState) : Nat :=
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  ((electionSPReflectedHistogramListing vertices permutation m).elements.map (fun matrix =>
    electionSPReflectedHistogramMultinomialPhaseFactor vertices permutation m matrix *
      ((electionSPReflectedOwnerReturnNativeCodesListing m state).elements.map (fun codes =>
        ((permutationOrbitListing (finListing m) (electionSPFlatPositionAction true m)).elements.map (fun orbit =>
          gamma (electionSPReflectedHistogramColumnProfile vertices permutation m matrix orbit)
            (electionSPReflectedOwnerOrbitReturnExchange m orbit) (codes.val orbit))).prod)).sum)).sum
end
section

noncomputable def electionRMTOpenReversingDegreeNumericHistogram {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((electionSPReversingPositiveJointOrderListing vertices).elements.map (fun order =>
    if order.val.val+2=degree then
      (2^(order.val.val/2) * electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices permutation 2) (order.val.val/2) *
        (if order.val.val%2=1 then (permutationFixedPointListing vertices permutation).elements.length else 1)) *
      electionSPNumericReflectedHistogramCoefficient electionSPNumericGammaEvaluator
        (electionSPAfterReversingJointsProfile vertices permutation order.val.val) (order.val.val+1) state
    else 0)).sum
end
section

noncomputable def electionRMTOpenGammaDegreeNumericHistogram {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) : Nat :=
  match exchange with
  | false => electionRMTOpenOrdinaryDegreeNumericHistogram vertices permutation degree state
  | true => electionRMTOpenReversingDegreeNumericHistogram vertices permutation degree state
end
section

noncomputable def electionRMTOpenDegreeNumericProfileCount (profile : NumericCycleProfile)
    (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) : Nat :=
  electionRMTOpenGammaDegreeNumericHistogram (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) exchange degree state
end
section

noncomputable def electionRMTNativePairProfileWeight (selected remainder : NumericCycleProfile)
    (exchange : Bool) (degree : Nat) : Nat :=
  if 0<numericCycleProfileWeight selected ∧ 0<numericCycleProfileWeight remainder then
    (electionRMTClosingNativeAcceptedPairListing.elements.map (fun states =>
      electionRMTOpenDegreeNumericProfileCount selected exchange degree states.val.fst*
        electionRMTCompleteNumericGammaNativeGetter remainder exchange states.val.snd)).sum
  else 0
end
section

def electionRMTSupportCycleBinomial (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : Nat :=
  ((finListing (profile.bound+1)).elements.map (fun length => Binomial (profile.multiplicity length.val) (selected length).val)).prod
end
section

noncomputable def electionRMTNativeCycleProfileConvolutionCount (profile : NumericCycleProfile) (exchange : Bool) (degree : Nat) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    electionRMTSupportCycleBinomial profile selected*
      electionRMTNativePairProfileWeight (numericCycleSelectedProfile profile selected)
        (numericCycleRemainderProfile profile selected) exchange degree)).sum
end
section

noncomputable def electionRMTGlobalRMExplicitPoleCycleProfileCount (profile : NumericCycleProfile) (degree : Nat) : Nat :=
  (electionRMTPoleFrameMultiplicity profile false*
      electionRMTNativeCycleProfileConvolutionCount (electionRMTPoleRemovalProfile profile false) false degree+
    electionRMTPoleFrameMultiplicity profile true*
      electionRMTNativeCycleProfileConvolutionCount (electionRMTPoleRemovalProfile profile true) true degree)/2
end
section

noncomputable def electionRMTNumericGlobalOriginalRMCount (profile : NumericCycleProfile) : Nat :=
  ((finListing (numericCycleProfileWeight profile+1)).elements.map (fun degree =>
    electionRMTGlobalRMExplicitPoleCycleProfileCount profile degree.val)).sum
end
section

noncomputable def electionRMTNativeBlockIndexProducer (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [
    electionRMTLiteralBareBlockIndex bound,
    electionRMTNativeIndexComponent bound electionRMTNumericGlobalOriginalRCount,
    electionRMTNativeIndexComponent bound electionRMTGlobalMExplicitPoleProfileCount,
    electionRationalCycleScale bound (electionRMTNativeIndexComponent bound electionRMTNumericGlobalOriginalRMCount) (-1)]
end
section

def electionRMTRingFixedPrivateHoleSource (bound : Nat) (original : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound (original.map (fun entry=>
    [(sortedMassList (entry.fst.erase 1),entry.snd*(entry.fst.count 1 : Rat))]))
end
section

noncomputable def electionVallFullStateBlockBodySource (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  if pointed then electionRMTRingFixedPrivateHoleSource bound (electionRMTNativeBlockIndexProducer (bound+1))
  else electionRMTNativeBlockIndexProducer bound
end
section

noncomputable def electionVallFullStateRootedStep (bound : Nat) (rooted : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound electionRationalCycleX (electionRationalCycleMset bound
    (electionRationalCycleCompose bound (electionVallFullStateBlockBodySource true bound) rooted))
end
section

noncomputable def electionVallFullStateRootedIteration (bound : Nat) : Nat→ElectionRationalCycleTable
  | 0=>[]
  | steps+1=>electionVallFullStateRootedStep bound (electionVallFullStateRootedIteration bound steps)
end
section

theorem election_vall_full_state_ENTIRE_actual_uncompressed_N_PLUS_ONE_ITERATIONS_produce_ALL_original_C_BULLET_coefficients (bound : Nat) : ElectionAVNetworkWordSame
    (electionVallFullStateRootedIteration bound (bound+1)) (electionBlockTreeActualRootedArticulationSource bound) := by sorry
end
section

noncomputable def electionVallFullStateCycleIndexProducer (bound : Nat) : ElectionRationalCycleTable :=
  let rooted:=electionVallFullStateRootedIteration bound (bound+1)
  let blocks:=electionRationalCycleCompose bound (electionVallFullStateBlockBodySource false bound) rooted
  let pointed:=electionRationalCycleCompose bound (electionVallFullStateBlockBodySource true bound) rooted
  electionRationalCycleAdd bound [rooted,blocks,
    electionRationalCycleScale bound (electionRationalCycleMul bound rooted pointed) (-1)]
end
section

theorem election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_producer_get_COUNTS_ALL_original_PHYSICAL_graphs (bound : Nat) (profile : NumericCycleProfile) (positive :
    0<numericCycleProfileWeight profile) (within : numericCycleProfileWeight profile≤bound) : electionRationalCycleGet (electionVallFullStateCycleIndexProducer bound)
    (unrestrictedCycleProfileWord profile)= mkRat (electionNumericAllValidStrongCount profile:Int) (numericCycleCentralizerFactor profile) := by sorry
end
section

def electionAVCycleDegreeSeries (table : ElectionRationalCycleTable) : RationalSeries :=
  fun n => electionRationalCycleObservation table (fun word => if word.sum=n then 1 else 0)
end
section
variable {G : Type u} {X : Type v}
structure FiniteGroupAction (G : Type u) (X : Type v) where
  one : G
  multiply : G → G → G
  inverse : G → G
  one_multiply : ∀ g, multiply one g = g
  multiply_one : ∀ g, multiply g one = g
  multiply_assoc : ∀ g h k, multiply (multiply g h) k = multiply g (multiply h k)
  inverse_multiply : ∀ g, multiply (inverse g) g = one
  multiply_inverse : ∀ g, multiply g (inverse g) = one
  act : G → X → X
  one_act : ∀ x, act one x = x
  multiply_act : ∀ g h x, act (multiply g h) x = act g (act h x)
end
section
variable {V : Type u} {W : Type w} {U : Type z}
theorem label_iso_ext {first second : LabelIso V W} (same : ∀ v, first.forward v = second.forward v) : first = second := by sorry
end
section
variable {V : Type u}
def labelIsoPointAction (V : Type u) : FiniteGroupAction (LabelIso V V) V where
  one := LabelIso.identity V
  multiply first second := second.trans first
  inverse := LabelIso.symm
  one_multiply := fun _ => label_iso_ext (fun _ => rfl)
  multiply_one := fun _ => label_iso_ext (fun _ => rfl)
  multiply_assoc := fun _ _ _ => label_iso_ext (fun _ => rfl)
  inverse_multiply := fun labels => label_iso_ext labels.left_inverse
  multiply_inverse := fun labels => label_iso_ext labels.right_inverse
  act := LabelIso.forward
  one_act := fun _ => rfl
  multiply_act := fun _ _ _ => rfl
end
section
variable {V : Type u}
theorem collapse_hu {E : V → V → Prop} {root : V} (collapse : T1T2Collapse E root) : HUreducible E root := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem graph_iso_strong {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) (strong : Strong E) : Strong F := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem iso_hu {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) {root : V} (hu : HUreducible E root) : HUreducible F (iso.forward root) := by sorry
end
section
variable {V : Type u}
theorem subset_iso_backward_selected (iso : LabelIso V V) (P Q : V → Prop) (compatible : ∀ v, Q (iso.forward v) ↔ P v) (v : V) : P (iso.backward v) ↔ Q v := by sorry
end
section
variable {V : Type u} {W : Type w}
def transportedRelationIso (iso : LabelIso V W) (E : V → V → Prop) :
    GraphIso E (transportedRelation iso E) where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
  edge_iff := by
    intro a b
    simp only [transportedRelation, iso.left_inverse]
end
section
variable {V : Type u}
noncomputable def transportRootSubsetGraph (listing : FiniteListing V) (iso : LabelIso V V)
    (P Q : V → Prop) (compatible : ∀ v, Q (iso.forward v) ↔ P v)
    (graph : RootSubsetGraph V P) : RootSubsetGraph V Q := by
  let relation := transportedRelation iso graph.val
  let labels := transportedRelationIso iso graph.val
  have strong : Strong relation := graph_iso_strong labels graph.property.1
  refine ⟨relation, strong, (fun v => graph.property.2.1 (iso.backward v)), ?_⟩
  intro v selected
  have oldSelected := (subset_iso_backward_selected iso P Q compatible v).mpr selected
  have oldValid := graph.property.2.2 (iso.backward v) oldSelected
  have hu := iso_hu labels (collapse_hu oldValid)
  change HUreducible relation (iso.forward (iso.backward v)) at hu
  rw [iso.right_inverse] at hu
  exact (finite_collapse_iff_hu listing.elements listing.complete (strong v)).mpr hu
end
section

noncomputable def electionAVOriginalUnmarkedStrongGraphAction {V : Type} (vertices : FiniteListing V) :
    FiniteGroupAction (LabelIso V V) (RootSubsetGraph V (fun _=>True)) where
  one:=(labelIsoPointAction V).one
  multiply:=(labelIsoPointAction V).multiply
  inverse:=(labelIsoPointAction V).inverse
  one_multiply:=(labelIsoPointAction V).one_multiply
  multiply_one:=(labelIsoPointAction V).multiply_one
  multiply_assoc:=(labelIsoPointAction V).multiply_assoc
  inverse_multiply:=(labelIsoPointAction V).inverse_multiply
  multiply_inverse:=(labelIsoPointAction V).multiply_inverse
  act labels:=transportRootSubsetGraph vertices labels (fun _=>True) (fun _=>True) (fun _=>Iff.rfl)
  one_act:=fun _=>Subtype.ext rfl
  multiply_act:=fun _ _ _=>Subtype.ext rfl
end
section
variable {G : Type u} {X : Type v}
theorem group_action_inverse_act (action : FiniteGroupAction G X) (g : G) (x : X) : action.act (action.inverse g) (action.act g x) = x := by sorry
end
section
variable {G : Type u} {X : Type v}
def groupActionOrbitSetoid (action : FiniteGroupAction G X) : Setoid X where
  r x y := ∃ g, action.act g x = y
  iseqv := {
    refl := fun x => ⟨action.one, action.one_act x⟩
    symm := by
      rintro x y ⟨g, same⟩
      exact ⟨action.inverse g, (congrArg (action.act (action.inverse g)) same).symm.trans
        (group_action_inverse_act action g x)⟩
    trans := by
      rintro x y z ⟨g, first⟩ ⟨h, second⟩
      exact ⟨action.multiply h g, (action.multiply_act h g x).trans
        ((congrArg (action.act h) first).trans second)⟩
  }
end
section
variable {G : Type u} {X : Type v}
abbrev GroupActionOrbit (action : FiniteGroupAction G X) := Quotient (groupActionOrbitSetoid action)
end
section
variable {G : Type u} {X : Type v}
noncomputable def groupActionOrbitListing (action : FiniteGroupAction G X) (objects : FiniteListing X) :
    FiniteListing (GroupActionOrbit action) := quotientListing objects (groupActionOrbitSetoid action)
end
section

noncomputable def electionAVOriginalUnmarkedStrongGraphOrbitCount {V : Type} (vertices : FiniteListing V) : Nat :=
  (groupActionOrbitListing (electionAVOriginalUnmarkedStrongGraphAction vertices) (rootSubsetGraphListing vertices (fun _=>True))).elements.length
end
section

theorem election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_scalar_DEGREE_IS_original_GRAPH_ISOMORPHISM_orbit_count {V : Type} (vertices : FiniteListing V) (root : V) (bound :
    Nat) (within : vertices.elements.length≤bound) : electionAVCycleDegreeSeries (electionVallFullStateCycleIndexProducer bound) vertices.elements.length=
    (electionAVOriginalUnmarkedStrongGraphOrbitCount vertices:Rat) := by sorry
end
section

inductive ElectionOriginalElevenResidual where
  | rap | ras0 | ras1 | ra1 | rbp | rbs0 | rbs1 | rb1 | c | d | e
end
section

def ElectionOriginalElevenResidualQueriesMatch (tag : Nat) (series promoteA promoteB survival : Bool) :
    ElectionOriginalElevenResidual→Prop
  | .rap => tag=2 ∧ promoteA=false ∧ series=false ∧ survival=false
  | .ras0 => tag=2 ∧ promoteA=false ∧ series=true ∧ survival=false
  | .ras1 => tag=2 ∧ promoteA=false ∧ series=true ∧ survival=true
  | .ra1 => tag=2 ∧ promoteA=true
  | .rbp => tag=4 ∧ promoteB=false ∧ series=false ∧ survival=false
  | .rbs0 => tag=4 ∧ promoteB=false ∧ series=true ∧ survival=false
  | .rbs1 => tag=4 ∧ promoteB=false ∧ series=true ∧ survival=true
  | .rb1 => tag=4 ∧ promoteB=true
  | .c => tag=10
  | .d => tag=12
  | .e => tag=14
end
section
variable {V C : Type}
noncomputable def electionOriginalActualClosureSignature (edges : V → V → Prop) (first second : V) : Bool × Bool × Bool := by
  classical
  exact (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second true false)),
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second false true)),
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second true true)))
end
section

def electionOriginalBareEdgePrefix {V : Type} (mode : Fin 3) (network : V→V→Prop) (first : V) :
    Option V→Option V→Prop
  | none,none => False
  | none,some v => v=first ∧ (mode.val=0 ∨ mode.val=2)
  | some v,none => v=first ∧ (mode.val=1 ∨ mode.val=2)
  | some a,some b => network a b
end
section
variable {U : Type}
def ElectionPhysicalTerminalSeparator (edges : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (joint : U) : Prop :=
  ¬ Reach (deleteVertex (UndirectedSupport edges) (Sum.inr joint)) (Sum.inl 0) (Sum.inl 1)
end
section

noncomputable def electionOriginalElevenGraphSeriesBit {U : Type}
    (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) : Bool :=
  decide (∃ joint,ElectionPhysicalTerminalSeparator network joint)
end
section
variable {V C : Type}
def electionOriginalNetworkClosureTag (signature : Bool × Bool × Bool) : Nat :=
  (if signature.1=true then 2 else 0)+(if signature.2.1=true then 4 else 0)+(if signature.2.2=true then 8 else 0)
end
section
variable {V : Type u}
def freshSinkRelation (edges : V → V → Prop) (marks : V → Prop) : Option V → Option V → Prop
  | none, _ => False
  | some a, none => marks a
  | some a, some b => edges a b
end
section

def electionOriginalOppositeDirectedPrefix {V : Type} (network : V→V→Prop) (first : V) :=
  freshSinkRelation network (fun v => v=first)
end
section

noncomputable def ElectionOriginalElevenGraphResidual {U : Type}
    (network : Sum (Fin 2) U→Sum (Fin 2) U→Prop) (residual : ElectionOriginalElevenResidual) : Prop :=
  ElectionOriginalElevenResidualQueriesMatch
    (electionOriginalNetworkClosureTag (electionOriginalActualClosureSignature network (Sum.inl 0) (Sum.inl 1)))
    (electionOriginalElevenGraphSeriesBit network)
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalOppositeDirectedPrefix network (Sum.inl 0)) none (some (Sum.inl 1)) true true)))
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalBareEdgePrefix 0 network (Sum.inl 0)) none (some (Sum.inl 1)) true true)))
    (decide (∃ forward backward : Bool,(forward=true ∨ backward=true) ∧
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalBareEdgePrefix 2 network (Sum.inl 0)) none (some (Sum.inl 1)) forward backward))) residual
end
section
variable {V W A : Type}
noncomputable def electionMSOFiniteEval (poles mobile sets : Nat) : (formula : ElectionMSOFormula) →
    (rank : Nat) → ElectionMSOFiniteType poles mobile sets rank → Bool
  | .truth,_,_ => true
  | .eq first second,rank,code => if fits : first<mobile+poles ∧ second<mobile+poles then
      (electionMSOTypeAtoms poles mobile sets rank code).1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false
  | .edge first second,rank,code => if fits : first<mobile+poles ∧ second<mobile+poles then
      (electionMSOTypeAtoms poles mobile sets rank code).2.1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false
  | .member vertex region,rank,code => if fits : vertex<mobile+poles ∧ region<sets then
      (electionMSOTypeAtoms poles mobile sets rank code).2.2 ⟨vertex,fits.1⟩ ⟨region,fits.2⟩ else false
  | .neg body,rank,code => decide (electionMSOFiniteEval poles mobile sets body rank code≠true)
  | .conj first second,rank,code => decide (electionMSOFiniteEval poles mobile sets first rank code=true ∧
      electionMSOFiniteEval poles mobile sets second rank code=true)
  | .disj first second,rank,code => decide (electionMSOFiniteEval poles mobile sets first rank code=true ∨
      electionMSOFiniteEval poles mobile sets second rank code=true)
  | .impl first second,rank,code => decide (electionMSOFiniteEval poles mobile sets first rank code=true →
      electionMSOFiniteEval poles mobile sets second rank code=true)
  | .allV _ _,0,_ | .someV _ _,0,_ | .allS _ _,0,_ => false
  | .allV slot body,rank+1,code => if fits : slot<mobile then
      (electionMSOFiniteTypeListing poles mobile sets rank).elements.all (fun child =>
        if code.2.1 ⟨slot,fits⟩ child=true then electionMSOFiniteEval poles mobile sets body rank child else true) else false
  | .someV slot body,rank+1,code => if fits : slot<mobile then
      (electionMSOFiniteTypeListing poles mobile sets rank).elements.any (fun child =>
        if code.2.1 ⟨slot,fits⟩ child=true then electionMSOFiniteEval poles mobile sets body rank child else false) else false
  | .allS slot body,rank+1,code => if fits : slot<sets then
      (electionMSOFiniteTypeListing poles mobile sets rank).elements.all (fun child =>
        if code.2.2 ⟨slot,fits⟩ child=true then electionMSOFiniteEval poles mobile sets body rank child else true) else false
end
section
variable {V W A : Type}
noncomputable def electionOriginalBlockFiniteAccept (state : ElectionOriginalBlockFiniteState) : Bool :=
  electionMSOFiniteEval 2 8 8 electionMSOOriginalProperBlockTheta 8 state
end
section
variable {V C : Type}
noncomputable def electionMSOPoleEdgeAtomicMap (poles mobile sets : Nat) (patch : Fin poles → Fin poles → Bool)
    (code : ElectionMSOAtomicBits poles mobile sets) : ElectionMSOAtomicBits poles mobile sets := by
  classical
  exact (code.1,(fun first second => decide (code.2.1 first second=true ∨ ∃ a b : Fin poles,patch a b=true ∧
    code.1 first (electionMSOPoleIndex mobile poles a)=true ∧ code.1 second (electionMSOPoleIndex mobile poles b)=true)),code.2.2)
end
section
variable {V C : Type}
noncomputable def electionMSOTypeRowImage (poles mobile sets rank : Nat)
    (row : ElectionMSOFiniteType poles mobile sets rank → Bool)
    (move : ElectionMSOFiniteType poles mobile sets rank → ElectionMSOFiniteType poles mobile sets rank)
    (target : ElectionMSOFiniteType poles mobile sets rank) : Bool := by
  classical
  exact (electionMSOFiniteTypeListing poles mobile sets rank).elements.any
    (fun source => decide (row source=true ∧ move source=target))
end
section
variable {V C : Type}
noncomputable def electionMSOTypeContextMap (poles mobile sets : Nat)
    (atomic : C → ElectionMSOAtomicBits poles mobile sets → ElectionMSOAtomicBits poles mobile sets)
    (next : C → Fin mobile → C) :
    (rank : Nat) → C → ElectionMSOFiniteType poles mobile sets rank → ElectionMSOFiniteType poles mobile sets rank
  | 0,context,code => atomic context code
  | rank+1,context,code => (atomic context code.1,
      (fun slot target => electionMSOTypeRowImage poles mobile sets rank (code.2.1 slot)
        (electionMSOTypeContextMap poles mobile sets atomic next rank (next context slot)) target),
      fun slot target => electionMSOTypeRowImage poles mobile sets rank (code.2.2 slot)
        (electionMSOTypeContextMap poles mobile sets atomic next rank context) target)
end
section
variable {V C : Type}
noncomputable def electionMSOPoleEdgeTypeMap (poles mobile sets : Nat) (patch : Fin poles → Fin poles → Bool)
    (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets rank) : ElectionMSOFiniteType poles mobile sets rank :=
  electionMSOTypeContextMap poles mobile sets (fun _ : Unit => electionMSOPoleEdgeAtomicMap poles mobile sets patch)
    (fun _ _ => ()) rank () code
end
section
variable {V C : Type}
noncomputable def electionMSOTwoPolePatch (forward backward : Bool) (first second : Fin 2) : Bool := by
  classical
  exact decide ((forward=true ∧ first.val=0 ∧ second.val=1) ∨
    (backward=true ∧ first.val=1 ∧ second.val=0))
end
section
variable {V C : Type}
noncomputable def electionOriginalBlockPoleClosureMap (forward backward : Bool)
    (state : ElectionOriginalBlockFiniteState) : ElectionOriginalBlockFiniteState :=
  electionMSOPoleEdgeTypeMap 2 8 8 (electionMSOTwoPolePatch forward backward) 8 state
end
section
variable {V C : Type}
noncomputable def electionOriginalNetworkClosureSignature (state : ElectionOriginalBlockFiniteState) : Bool × Bool × Bool :=
  (electionOriginalBlockFiniteAccept (electionOriginalBlockPoleClosureMap true false state),
   electionOriginalBlockFiniteAccept (electionOriginalBlockPoleClosureMap false true state),
   electionOriginalBlockFiniteAccept (electionOriginalBlockPoleClosureMap true true state))
end
section

theorem election_eleven_residual_ENTIRE_ALL_original_connected_ACCEPTED_GRAPHS_have_UNIQUE_class {U : Type} (vertices : FiniteListing U) (network : Sum (Fin 2) U→Sum (Fin 2)
    U→Prop) (raw : Strong (UndirectedSupport network)) (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode
    network (Sum.inl 0) (Sum.inl 1)))≠0) : ∃ residual : ElectionOriginalElevenResidual,ElectionOriginalElevenGraphResidual network residual ∧ ∀
    other,ElectionOriginalElevenGraphResidual network other→other=residual := by sorry
end
section
variable {U : Type}
structure ElectionSPCanonicalNodeFrame (U : Type) where
  partition : Setoid U
  forward : Bool
  backward : Bool
  joint : (C : Quotient partition) → PartitionBlock partition C
  left : (C : Quotient partition) → Sum (Fin 2) (PartitionBlock partition C) → Prop
  first_left : ∀ C,left C (Sum.inl 0)
  last_right : ∀ C,¬left C (Sum.inl 1)
  joint_right : ∀ C,¬left C (Sum.inr (joint C))
end
section
variable {U : Type}
abbrev ElectionSPCanonicalFirstInterior (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition) :=
  {v : PartitionBlock frame.partition C // frame.left C (Sum.inr v)}
end
section
variable {U : Type}
abbrev ElectionSPCanonicalSecondInterior (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition) :=
  {v : PartitionBlock frame.partition C // v≠frame.joint C ∧ ¬frame.left C (Sum.inr v)}
end
section
variable {U : Type}
inductive ElectionSPCanonicalPhysicalCode : Type → Type 1 where
  | node {U : Type} (frame : ElectionSPCanonicalNodeFrame U)
      (first : (C : Quotient frame.partition) → ElectionSPCanonicalPhysicalCode (ElectionSPCanonicalFirstInterior frame C))
      (second : (C : Quotient frame.partition) → ElectionSPCanonicalPhysicalCode (ElectionSPCanonicalSecondInterior frame C)) :
      ElectionSPCanonicalPhysicalCode U
end
section
variable {U : Type}
structure ElectionPhysicalSeriesCutData (U : Type) (joint : U) where
  left : Sum (Fin 2) U → Prop
  first_left : left (Sum.inl 0)
  last_right : ¬ left (Sum.inl 1)
  joint_right : ¬ left (Sum.inr joint)
  first : Sum (Fin 2) U → Sum (Fin 2) U → Prop
  second : Sum (Fin 2) U → Sum (Fin 2) U → Prop
  first_supported : ∀ a b,first a b → (left a ∨ a=Sum.inr joint) ∧ (left b ∨ b=Sum.inr joint)
  second_supported : ∀ a b,second a b → ¬left a ∧ ¬left b
  first_loopless : Loopless first
  second_loopless : Loopless second
  left_connected : Strong (inducedRelation (UndirectedSupport first) left)
  right_connected : Strong (inducedRelation (UndirectedSupport second) (fun v => ¬left v ∧ v≠Sum.inr joint))
  first_attached : ∃ v,left v ∧ UndirectedSupport first v (Sum.inr joint)
  second_attached : ∃ v,(¬left v ∧ v≠Sum.inr joint) ∧ UndirectedSupport second v (Sum.inr joint)
end
section
variable {U : Type}
abbrev ElectionPhysicalSeriesLeftInterior {joint : U} (data : ElectionPhysicalSeriesCutData U joint) :=
  {value : U // data.left (Sum.inr value)}
end
section
variable {U : Type}
abbrev ElectionPhysicalSeriesRightInterior {joint : U} (data : ElectionPhysicalSeriesCutData U joint) :=
  {value : U // value≠joint ∧ ¬data.left (Sum.inr value)}
end
section
variable {U : Type}
def ElectionPhysicalLastTerminalSeparator (edges : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (joint : U) : Prop :=
  ElectionPhysicalTerminalSeparator edges joint ∧
    ∀ other,ElectionPhysicalTerminalSeparator edges other →
      Dominates (UndirectedSupport edges) (Sum.inl 0) (Sum.inr other) (Sum.inr joint)
end
section
variable {U : Type}
def ElectionPhysicalParallelAllowed (partition : Setoid U) (anchor : U) :
    Sum (Fin 2) U → Sum (Fin 2) U → Prop
  | Sum.inl _,Sum.inl _ => False
  | Sum.inl _,Sum.inr value => partition.r anchor value
  | Sum.inr value,Sum.inl _ => partition.r anchor value
  | Sum.inr a,Sum.inr b => partition.r anchor a ∧ partition.r anchor b
end
section
variable {U : Type}
def electionPhysicalParallelInterior (edges : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (a b : U) : Prop :=
  edges (Sum.inr a) (Sum.inr b) ∨ edges (Sum.inr b) (Sum.inr a)
end
section
variable {U : Type}
structure ElectionPhysicalParallelData (U : Type) where
  partition : Setoid U
  forward : Bool
  backward : Bool
  branch : U → Sum (Fin 2) U → Sum (Fin 2) U → Prop
  supported : ∀ anchor a b,branch anchor a b → ElectionPhysicalParallelAllowed partition anchor a b
  coherent : ∀ a b,partition.r a b → branch a=branch b
  loopless : ∀ anchor,Loopless (branch anchor)
  connected : ∀ anchor a b,partition.r anchor a → partition.r anchor b →
    Reach (electionPhysicalParallelInterior (branch anchor)) a b
end
section
variable {U : Type}
def ElectionPhysicalTwoTerminalDomain (edges : Sum (Fin 2) U → Sum (Fin 2) U → Prop) : Prop :=
  Loopless edges ∧
  RobustSupport (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true true) (fun _ => True) ∧
  NoK4Minor (UndirectedSupport (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true true))
end
section
variable {U : Type}
def electionPhysicalParallelPoleArcs (forward backward : Bool) :
    Sum (Fin 2) U → Sum (Fin 2) U → Prop
  | Sum.inl a,Sum.inl b => (a=0 ∧ b=1 ∧ forward=true) ∨ (a=1 ∧ b=0 ∧ backward=true)
  | _,_ => False
end
section
variable {U : Type}
def electionPhysicalParallelAssemble (data : ElectionPhysicalParallelData U)
    (a b : Sum (Fin 2) U) : Prop :=
  electionPhysicalParallelPoleArcs data.forward data.backward a b ∨ ∃ anchor,data.branch anchor a b
end
section
variable {U : Type}
def electionPhysicalParallelBranchEmbedding (partition : Setoid U) (C : Quotient partition) :
    Sum (Fin 2) (PartitionBlock partition C) → Sum (Fin 2) U
  | Sum.inl pole => Sum.inl pole
  | Sum.inr value => Sum.inr value.val
end
section
variable {U : Type}
def electionPhysicalParallelClassBranch (data : ElectionPhysicalParallelData U)
    (C : Quotient data.partition) : Sum (Fin 2) U → Sum (Fin 2) U → Prop :=
  Quotient.lift data.branch (fun a b same => data.coherent a b same) C
end
section
variable {U : Type}
def electionPhysicalParallelLocalBranch (data : ElectionPhysicalParallelData U) (C : Quotient data.partition)
    (a b : Sum (Fin 2) (PartitionBlock data.partition C)) : Prop :=
  electionPhysicalParallelClassBranch data C
    (electionPhysicalParallelBranchEmbedding data.partition C a)
    (electionPhysicalParallelBranchEmbedding data.partition C b)
end
section
variable {U : Type}
def electionPhysicalSeriesCutAssemble {joint : U} (data : ElectionPhysicalSeriesCutData U joint)
    (a b : Sum (Fin 2) U) : Prop := data.first a b ∨ data.second a b
end
section
variable {U : Type}
structure ElectionSPCanonicalNodeData (U : Type) where
  parallel : ElectionPhysicalParallelData U
  split : (C : Quotient parallel.partition) →
    Sigma (fun joint : PartitionBlock parallel.partition C => ElectionPhysicalSeriesCutData (PartitionBlock parallel.partition C) joint)
  parent : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble parallel)
  rebuilt : ∀ C,electionPhysicalSeriesCutAssemble (split C).snd=electionPhysicalParallelLocalBranch parallel C
  nearest : ∀ C,ElectionPhysicalLastTerminalSeparator (electionPhysicalSeriesCutAssemble (split C).snd) (split C).fst
end
section
variable {U : Type}
def electionPhysicalSeriesLeftEmbedding {joint : U} (data : ElectionPhysicalSeriesCutData U joint) :
    Sum (Fin 2) (ElectionPhysicalSeriesLeftInterior data) → Sum (Fin 2) U
  | Sum.inl pole => if pole.val=0 then Sum.inl 0 else Sum.inr joint
  | Sum.inr value => Sum.inr value.val
end
section
variable {U : Type}
def electionPhysicalSeriesFirstGraph {joint : U} (data : ElectionPhysicalSeriesCutData U joint)
    (a b : Sum (Fin 2) (ElectionPhysicalSeriesLeftInterior data)) : Prop :=
  data.first (electionPhysicalSeriesLeftEmbedding data a) (electionPhysicalSeriesLeftEmbedding data b)
end
section
variable {U : Type}
def electionPhysicalSeriesRightEmbedding {joint : U} (data : ElectionPhysicalSeriesCutData U joint) :
    Sum (Fin 2) (ElectionPhysicalSeriesRightInterior data) → Sum (Fin 2) U
  | Sum.inl pole => if pole.val=0 then Sum.inr joint else Sum.inl 1
  | Sum.inr value => Sum.inr value.val
end
section
variable {U : Type}
def electionPhysicalSeriesSecondGraph {joint : U} (data : ElectionPhysicalSeriesCutData U joint)
    (a b : Sum (Fin 2) (ElectionPhysicalSeriesRightInterior data)) : Prop :=
  data.second (electionPhysicalSeriesRightEmbedding data a) (electionPhysicalSeriesRightEmbedding data b)
end
section
variable {U : Type}
def electionSPCanonicalNodeFrame (data : ElectionSPCanonicalNodeData U) : ElectionSPCanonicalNodeFrame U where
  partition := data.parallel.partition
  forward := data.parallel.forward
  backward := data.parallel.backward
  joint C := (data.split C).fst
  left C := (data.split C).snd.left
  first_left C := (data.split C).snd.first_left
  last_right C := (data.split C).snd.last_right
  joint_right C := (data.split C).snd.joint_right
end
section
variable {U : Type}
def electionSPCanonicalFirstEmbedding (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition) :
    Sum (Fin 2) (ElectionSPCanonicalFirstInterior frame C) → Sum (Fin 2) (PartitionBlock frame.partition C)
  | Sum.inl pole => if pole.val=0 then Sum.inl 0 else Sum.inr (frame.joint C)
  | Sum.inr v => Sum.inr v.val
end
section
variable {U : Type}
def electionSPCanonicalSecondEmbedding (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition) :
    Sum (Fin 2) (ElectionSPCanonicalSecondInterior frame C) → Sum (Fin 2) (PartitionBlock frame.partition C)
  | Sum.inl pole => if pole.val=0 then Sum.inr (frame.joint C) else Sum.inl 1
  | Sum.inr v => Sum.inr v.val
end
section
variable {U : Type}
def electionSPCanonicalSeriesAssemble (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition)
    (first : Sum (Fin 2) (ElectionSPCanonicalFirstInterior frame C) → Sum (Fin 2) (ElectionSPCanonicalFirstInterior frame C) → Prop)
    (second : Sum (Fin 2) (ElectionSPCanonicalSecondInterior frame C) → Sum (Fin 2) (ElectionSPCanonicalSecondInterior frame C) → Prop)
    (a b : Sum (Fin 2) (PartitionBlock frame.partition C)) : Prop :=
  (∃ x y,electionSPCanonicalFirstEmbedding frame C x=a ∧ electionSPCanonicalFirstEmbedding frame C y=b ∧ first x y) ∨
  (∃ x y,electionSPCanonicalSecondEmbedding frame C x=a ∧ electionSPCanonicalSecondEmbedding frame C y=b ∧ second x y)
end
section
variable {U : Type}
def electionSPCanonicalRootAssemble (frame : ElectionSPCanonicalNodeFrame U)
    (first : (C : Quotient frame.partition) → Sum (Fin 2) (ElectionSPCanonicalFirstInterior frame C) →
      Sum (Fin 2) (ElectionSPCanonicalFirstInterior frame C) → Prop)
    (second : (C : Quotient frame.partition) → Sum (Fin 2) (ElectionSPCanonicalSecondInterior frame C) →
      Sum (Fin 2) (ElectionSPCanonicalSecondInterior frame C) → Prop)
    (a b : Sum (Fin 2) U) : Prop :=
  electionPhysicalParallelPoleArcs frame.forward frame.backward a b ∨
  ∃ C,∃ x y,electionPhysicalParallelBranchEmbedding frame.partition C x=a ∧
    electionPhysicalParallelBranchEmbedding frame.partition C y=b ∧
    electionSPCanonicalSeriesAssemble frame C (first C) (second C) x y
end
section
variable {U : Type}
def electionSPCanonicalPhysicalEvaluate : {U : Type} → ElectionSPCanonicalPhysicalCode U →
    Sum (Fin 2) U → Sum (Fin 2) U → Prop
  | _,.node frame first second => electionSPCanonicalRootAssemble frame
      (fun C => electionSPCanonicalPhysicalEvaluate (first C))
      (fun C => electionSPCanonicalPhysicalEvaluate (second C))
end
section
variable {U : Type}
inductive ElectionSPCanonicalPhysicalValid : {U : Type} → ElectionSPCanonicalPhysicalCode U → Prop where
  | node {U : Type} (data : ElectionSPCanonicalNodeData U)
      (first : (C : Quotient data.parallel.partition) →
        ElectionSPCanonicalPhysicalCode (ElectionPhysicalSeriesLeftInterior (data.split C).snd))
      (second : (C : Quotient data.parallel.partition) →
        ElectionSPCanonicalPhysicalCode (ElectionPhysicalSeriesRightInterior (data.split C).snd))
      (firstValid : ∀ C,ElectionSPCanonicalPhysicalValid (first C))
      (secondValid : ∀ C,ElectionSPCanonicalPhysicalValid (second C))
      (firstGraph : ∀ C,electionSPCanonicalPhysicalEvaluate (first C)=electionPhysicalSeriesFirstGraph (data.split C).snd)
      (secondGraph : ∀ C,electionSPCanonicalPhysicalEvaluate (second C)=electionPhysicalSeriesSecondGraph (data.split C).snd) :
      ElectionSPCanonicalPhysicalValid (.node (electionSPCanonicalNodeFrame data) first second)
end
section

def electionSPCanonicalAllOriginalFactorTags : {U : Type}→ElectionSPCanonicalPhysicalCode U→Prop
  | _,.node frame first second => ∀ C,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionSPCanonicalSeriesAssemble frame C
        (electionSPCanonicalPhysicalEvaluate (first C)) (electionSPCanonicalPhysicalEvaluate (second C))) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] ∧
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionSPCanonicalPhysicalEvaluate (first C)) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] ∧
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionSPCanonicalPhysicalEvaluate (second C)) (Sum.inl 0) (Sum.inl 1)))∈[2,4,10,12,14] ∧
    electionSPCanonicalAllOriginalFactorTags (first C) ∧ electionSPCanonicalAllOriginalFactorTags (second C)
end
section

theorem election_factor_ENTIRE_ALL_original_canonical_RECURSIVE_factors_DERIVED_ACCEPTED {U : Type} (vertices : FiniteListing U) (code : ElectionSPCanonicalPhysicalCode U) (valid :
    ElectionSPCanonicalPhysicalValid code) (accepted : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode
    (electionSPCanonicalPhysicalEvaluate code) (Sum.inl 0) (Sum.inl 1)))≠0) : electionSPCanonicalAllOriginalFactorTags code := by sorry
end
section

def electionOriginalElevenResidualListing : FiniteListing ElectionOriginalElevenResidual where
  elements := [.rap,.ras0,.ras1,.ra1,.rbp,.rbs0,.rbs1,.rb1,.c,.d,.e]
  nodup := by simp
  complete residual := by cases residual <;> simp
end
section
variable {V : Type}
def electionOriginalSourceLiteralSeriesTarget : ElectionOriginalElevenResidual→ElectionOriginalElevenResidual→Option ElectionOriginalElevenResidual
  | .c,.c | .c,.ra1=>some .c
  | .c,.e | .c,.rap | .c,.ras0 | .c,.ras1=>some .ras1
  | .d,.d | .d,.rb1=>some .d
  | .d,.e | .d,.rbp | .d,.rbs0 | .d,.rbs1=>some .rbs1
  | .e,.c | .rap,.c=>some .ra1
  | .e,.d | .rbp,.d=>some .rb1
  | .e,.ras1 | .rap,.ras1=>some .ras0
  | .e,.rbs1 | .rbp,.rbs1=>some .rbs0
  | _,_=>none
end
section
variable {L R : Type}
def electionOriginalSourceSeriesFourLeftSourceAcceptedPairs : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual) :=
  [(.c,.rap),(.c,.ras0),(.c,.ra1),(.c,.e)]
end
section
variable {L R : Type}
def electionOriginalSourceSeriesSixRightSinkAcceptedPairs : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual) :=
  [(.rap,.c),(.rap,.ras1),(.c,.c),(.c,.ras1),(.e,.c),(.e,.ras1)]
end
section
variable {L R : Type}
def electionOriginalSourceSeriesTenBackwardAcceptedPairs : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual) :=
  [(.d,.d),(.d,.rb1),(.d,.e),(.d,.rbp),(.d,.rbs0),(.d,.rbs1),(.e,.d),(.rbp,.d),(.e,.rbs1),(.rbp,.rbs1)]
end
section
variable {L R : Type}
def electionOriginalSourceSeriesAllTwentyAcceptedPairs : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual) :=
  electionOriginalSourceSeriesSixRightSinkAcceptedPairs ++
    electionOriginalSourceSeriesFourLeftSourceAcceptedPairs ++ electionOriginalSourceSeriesTenBackwardAcceptedPairs
end
section
variable {V : Type}
theorem election_series_literal_ENTIRE_ALL_FIFTY_FIVE_cells_TWENTY_accepted_THIRTY_FIVE_rejected : electionOriginalSourceSeriesAllTwentyAcceptedPairs.length=20 ∧
    (([.rap,.rbp,.c,.d,.e] : List ElectionOriginalElevenResidual).flatMap (fun left=>electionOriginalElevenResidualListing.elements.map (fun right=>(left,right)))).length=55 ∧
    ((([.rap,.rbp,.c,.d,.e] : List ElectionOriginalElevenResidual).flatMap (fun left=>electionOriginalElevenResidualListing.elements.map (fun right=>(left,right)))).filter (fun
    pair=>(electionOriginalSourceLiteralSeriesTarget pair.fst pair.snd).isSome)).length=20 ∧ ((([.rap,.rbp,.c,.d,.e] : List ElectionOriginalElevenResidual).flatMap (fun
    left=>electionOriginalElevenResidualListing.elements.map (fun right=>(left,right)))).filter (fun pair=>!(electionOriginalSourceLiteralSeriesTarget pair.fst
    pair.snd).isSome)).length=35 := by sorry
end
section

inductive ElectionNetworkOriginalRootedBodyKind where
  | series (residual : ElectionOriginalElevenResidual)
  | dAssembly
  | pointedSD
  | pointedD
end
section
variable {U : Type}
structure ElectionSPSeriesSpineFrame (U : Type) where
  joint : U
  left : Sum (Fin 2) U → Prop
  first_left : left (Sum.inl 0)
  last_right : ¬left (Sum.inl 1)
  joint_right : ¬left (Sum.inr joint)
end
section
variable {U : Type}
abbrev ElectionSPSeriesSpineFinalInterior (frame : ElectionSPSeriesSpineFrame U) :=
  {v : U // v≠frame.joint ∧ ¬frame.left (Sum.inr v)}
end
section
variable {U : Type}
abbrev ElectionSPSeriesSpinePrefixInterior (frame : ElectionSPSeriesSpineFrame U) :=
  {v : U // frame.left (Sum.inr v)}
end
section
variable {U : Type}
abbrev ElectionSPTerminalIrreducibleFactor (U : Type) :=
  {E : Sum (Fin 2) U → Sum (Fin 2) U → Prop // ElectionPhysicalTwoTerminalDomain E ∧
    Strong (UndirectedSupport E) ∧ ∀ joint,¬ElectionPhysicalTerminalSeparator E joint}
end
section
variable {U : Type}
inductive ElectionSPPhysicalSeriesSpine : Type → Type 1 where
  | atom {U : Type} (factor : ElectionSPTerminalIrreducibleFactor U) : ElectionSPPhysicalSeriesSpine U
  | snoc {U : Type} (frame : ElectionSPSeriesSpineFrame U)
      (initial : ElectionSPPhysicalSeriesSpine (ElectionSPSeriesSpinePrefixInterior frame))
      (last : ElectionSPTerminalIrreducibleFactor (ElectionSPSeriesSpineFinalInterior frame)) : ElectionSPPhysicalSeriesSpine U
end
section
variable {U : Type}
noncomputable def electionSPSeriesSpineFactorWord : {U : Type} → ElectionSPPhysicalSeriesSpine U → List ElectionOriginalBlockFiniteState
  | _,.atom factor => [electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)]
  | _,.snoc _ initial last => electionSPSeriesSpineFactorWord initial ++ [electionOriginalBlockFiniteCode last.val (Sum.inl 0) (Sum.inl 1)]
end
section
variable {U : Type}
abbrev ElectionSPBranchSpineFiber (partition : Setoid U) (C : Quotient partition) :=
  {spine : ElectionSPPhysicalSeriesSpine (PartitionBlock partition C) // 2≤(electionSPSeriesSpineFactorWord spine).length}
end
section
variable {U : Type}
def electionPhysicalParallelInteriorLabels {W : Type} (labels : LabelIso U W) :
    LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W) where
  forward vertex := match vertex with
    | Sum.inl pole => Sum.inl pole
    | Sum.inr value => Sum.inr (labels.forward value)
  backward vertex := match vertex with
    | Sum.inl pole => Sum.inl pole
    | Sum.inr value => Sum.inr (labels.backward value)
  left_inverse vertex := by cases vertex <;> simp only [labels.left_inverse]
  right_inverse vertex := by cases vertex <;> simp only [labels.right_inverse]
end
section
variable {V : Type u} {W : Type w}
theorem iso_injective {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) {a b : V} (eq : iso.forward a = iso.forward b) : a = b := by sorry
end
section
variable {U W A B : Type}
def electionSPRelabelSupportIso {E : A → A → Prop} {F : B → B → Prop} (iso : GraphIso E F) :
    GraphIso (UndirectedSupport E) (UndirectedSupport F) where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
  edge_iff a b := and_congr
    ⟨fun different same => different (iso_injective iso same),fun different same => different (congrArg iso.forward same)⟩
    (or_congr (iso.edge_iff a b) (iso.edge_iff b a))
end
section
variable {U W A B : Type}
theorem election_sp_concat_ENTIRE_separator_relabel_iff (labels : LabelIso U W) (E : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (q : U) : ElectionPhysicalTerminalSeparator E q ↔
    ElectionPhysicalTerminalSeparator (transportedRelation (electionPhysicalParallelInteriorLabels labels) E) (labels.forward q) := by sorry
end
section
variable {U W A B : Type}
theorem election_sp_relabel_ENTIRE_full_domain {E : Sum (Fin 2) U → Sum (Fin 2) U → Prop} {F : Sum (Fin 2) W → Sum (Fin 2) W → Prop} (iso : GraphIso E F) (pins : ∀ pole,iso.forward
    (Sum.inl pole)=Sum.inl pole) (domain : ElectionPhysicalTwoTerminalDomain E) : ElectionPhysicalTwoTerminalDomain F := by sorry
end
section
variable {U W A B : Type}
def electionSPSeriesFactorRelabel (labels : LabelIso U W) (factor : ElectionSPTerminalIrreducibleFactor U) :
    ElectionSPTerminalIrreducibleFactor W := by
  let full := electionPhysicalParallelInteriorLabels labels
  refine ⟨transportedRelation full factor.val,
    election_sp_relabel_ENTIRE_full_domain (transportedRelationIso full factor.val) (fun _ => rfl) factor.property.1,
    graph_iso_strong (electionSPRelabelSupportIso (transportedRelationIso full factor.val)) factor.property.2.1,?_⟩
  intro q separated
  have original := (election_sp_concat_ENTIRE_separator_relabel_iff labels factor.val (labels.backward q)).mpr
    (Eq.mpr (congrArg (fun v => ElectionPhysicalTerminalSeparator (transportedRelation full factor.val) v) (labels.right_inverse q)) separated)
  exact factor.property.2.2 (labels.backward q) original
end
section
variable {U W A B : Type}
def electionSPCanonicalSubsetLabels (labels : LabelIso A B) (P : A → Prop) (Q : B → Prop)
    (same : ∀ a,P a ↔ Q (labels.forward a)) : LabelIso {a // P a} {b // Q b} where
  forward a := ⟨labels.forward a.val,(same a.val).mp a.property⟩
  backward b := ⟨labels.backward b.val,(same (labels.backward b.val)).mpr
    (Eq.mpr (congrArg Q (labels.right_inverse b.val)) b.property)⟩
  left_inverse a := Subtype.ext (labels.left_inverse a.val)
  right_inverse b := Subtype.ext (labels.right_inverse b.val)
end
section
variable {U W A B : Type}
def electionSPSeriesFrameRelabel (labels : LabelIso U W) (frame : ElectionSPSeriesSpineFrame U) : ElectionSPSeriesSpineFrame W where
  joint := labels.forward frame.joint
  left v := frame.left ((electionPhysicalParallelInteriorLabels labels).backward v)
  first_left := frame.first_left
  last_right := frame.last_right
  joint_right := by
    change ¬frame.left (Sum.inr (labels.backward (labels.forward frame.joint)))
    rw [labels.left_inverse]
    exact frame.joint_right
end
section
variable {U W A B : Type}
def electionSPSeriesFirstProfileLabels (labels : LabelIso U W) (frame : ElectionSPSeriesSpineFrame U) :
    LabelIso (ElectionSPSeriesSpinePrefixInterior frame) (ElectionSPSeriesSpinePrefixInterior (electionSPSeriesFrameRelabel labels frame)) :=
  electionSPCanonicalSubsetLabels labels _ _ (by
    intro v
    change frame.left (Sum.inr v) ↔ frame.left (Sum.inr (labels.backward (labels.forward v)))
    rw [labels.left_inverse])
end
section
variable {U W A B : Type}
def electionSPSeriesLastProfileLabels (labels : LabelIso U W) (frame : ElectionSPSeriesSpineFrame U) :
    LabelIso (ElectionSPSeriesSpineFinalInterior frame) (ElectionSPSeriesSpineFinalInterior (electionSPSeriesFrameRelabel labels frame)) :=
  electionSPCanonicalSubsetLabels labels _ _ (by
    intro v
    change (v≠frame.joint ∧ ¬frame.left (Sum.inr v)) ↔
      (labels.forward v≠labels.forward frame.joint ∧ ¬frame.left (Sum.inr (labels.backward (labels.forward v))))
    rw [labels.left_inverse]
    exact and_congr ⟨fun different same => different (label_iso_injective labels same),
      fun different same => different (congrArg labels.forward same)⟩ Iff.rfl)
end
section
variable {U W A B : Type}
def electionSPPhysicalSeriesSpineRelabel : {U : Type} → ElectionSPPhysicalSeriesSpine U →
    {W : Type} → LabelIso U W → ElectionSPPhysicalSeriesSpine W
  | _,.atom factor,_,labels => .atom (electionSPSeriesFactorRelabel labels factor)
  | _,.snoc frame initial last,_,labels => .snoc (electionSPSeriesFrameRelabel labels frame)
      (electionSPPhysicalSeriesSpineRelabel initial (electionSPSeriesFirstProfileLabels labels frame))
      (electionSPSeriesFactorRelabel (electionSPSeriesLastProfileLabels labels frame) last)
end
section
variable {U W A B : Type}
def electionSPSeriesRotateOuter (first : ElectionSPSeriesSpineFrame U)
    (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) : ElectionSPSeriesSpineFrame U where
  joint := second.joint.val
  left v := first.left v ∨ v=Sum.inr first.joint ∨
    ∃ x : ElectionSPSeriesSpineFinalInterior first,v=Sum.inr x.val ∧ second.left (Sum.inr x)
  first_left := Or.inl first.first_left
  last_right := by
    rintro (member | impossible | ⟨x,impossible,_⟩)
    · exact first.last_right member
    · cases impossible
    · cases impossible
  joint_right := by
    rintro (member | same | ⟨x,same,member⟩)
    · exact second.joint.property.2 member
    · exact second.joint.property.1 (Sum.inr.inj same)
    · have equal : second.joint=x := Subtype.ext (Sum.inr.inj same)
      exact second.joint_right (Eq.mpr (congrArg (fun v => second.left (Sum.inr v)) equal) member)
end
section
variable {U W A B : Type}
def electionSPSeriesRotateInner (first : ElectionSPSeriesSpineFrame U)
    (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) :
    ElectionSPSeriesSpineFrame (ElectionSPSeriesSpinePrefixInterior (electionSPSeriesRotateOuter first second)) where
  joint := ⟨first.joint,Or.inr (Or.inl rfl)⟩
  left v := match v with
    | Sum.inl pole => pole=0
    | Sum.inr value => first.left (Sum.inr value.val)
  first_left := rfl
  last_right := by intro same;have values := congrArg Fin.val same;omega
  joint_right := first.joint_right
end
section
variable {U W A B : Type}
def electionSPSeriesRotateFirstLabels (first : ElectionSPSeriesSpineFrame U)
    (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) :
    LabelIso (ElectionSPSeriesSpinePrefixInterior first)
      (ElectionSPSeriesSpinePrefixInterior (electionSPSeriesRotateInner first second)) where
  forward v := ⟨⟨v.val,Or.inl v.property⟩,v.property⟩
  backward v := ⟨v.val.val,v.property⟩
  left_inverse _v := rfl
  right_inverse _v := Subtype.ext (Subtype.ext rfl)
end
section
variable {U W A B : Type}
def electionSPSeriesRotateLastLabels (first : ElectionSPSeriesSpineFrame U)
    (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) :
    LabelIso (ElectionSPSeriesSpineFinalInterior second)
      (ElectionSPSeriesSpineFinalInterior (electionSPSeriesRotateOuter first second)) where
  forward v := ⟨v.val.val,
    (fun same => v.property.1 (Subtype.ext same)),by
      rintro (member | same | ⟨x,same,member⟩)
      · exact v.val.property.2 member
      · exact v.val.property.1 (Sum.inr.inj same)
      · have equal : v.val=x := Subtype.ext (Sum.inr.inj same)
        exact v.property.2 (Eq.mpr (congrArg (fun z => second.left (Sum.inr z)) equal) member)⟩
  backward v := by
    have different : v.val≠first.joint := fun same => v.property.2 (Or.inr (Or.inl (congrArg Sum.inr same)))
    have outside : ¬first.left (Sum.inr v.val) := fun member => v.property.2 (Or.inl member)
    let x : ElectionSPSeriesSpineFinalInterior first := ⟨v.val,different,outside⟩
    exact ⟨x,(fun same => v.property.1 (congrArg Subtype.val same)),
      fun member => v.property.2 (Or.inr (Or.inr ⟨x,rfl,member⟩))⟩
  left_inverse _v := Subtype.ext (Subtype.ext rfl)
  right_inverse _v := Subtype.ext rfl
end
section
variable {U W A B : Type}
def electionSPSeriesRotateMiddleLabels (first : ElectionSPSeriesSpineFrame U)
    (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) :
    LabelIso (ElectionSPSeriesSpinePrefixInterior second)
      (ElectionSPSeriesSpineFinalInterior (electionSPSeriesRotateInner first second)) where
  forward v := ⟨⟨v.val.val,Or.inr (Or.inr ⟨v.val,rfl,v.property⟩)⟩,
    (fun same => v.val.property.1 (congrArg Subtype.val same)),v.val.property.2⟩
  backward v := by
    have different : v.val.val≠first.joint := fun same => v.property.1 (Subtype.ext same)
    let x : ElectionSPSeriesSpineFinalInterior first := ⟨v.val.val,different,v.property.2⟩
    have selected : second.left (Sum.inr x) := by
      rcases v.val.property with member | same | ⟨y,same,member⟩
      · exact False.elim (v.property.2 member)
      · exact False.elim (different (Sum.inr.inj same))
      · have equal : x=y := Subtype.ext (Sum.inr.inj same)
        exact Eq.mpr (congrArg (fun z => second.left (Sum.inr z)) equal) member
    exact ⟨x,selected⟩
  left_inverse _v := Subtype.ext (Subtype.ext rfl)
  right_inverse _v := Subtype.ext (Subtype.ext rfl)
end
section
variable {U W A B : Type}
def electionSPPhysicalSpineConcat : {B : Type} → ElectionSPPhysicalSeriesSpine B →
    {A U : Type} → (frame : ElectionSPSeriesSpineFrame U) → ElectionSPPhysicalSeriesSpine A →
    LabelIso A (ElectionSPSeriesSpinePrefixInterior frame) → LabelIso B (ElectionSPSeriesSpineFinalInterior frame) →
    ElectionSPPhysicalSeriesSpine U
  | _,.atom factor,_,_,frame,initial,firstLabels,lastLabels =>
    .snoc frame (electionSPPhysicalSeriesSpineRelabel initial firstLabels) (electionSPSeriesFactorRelabel lastLabels factor)
  | _,.snoc inside before last,_,_,frame,initial,firstLabels,lastLabels =>
    let moved := electionSPSeriesFrameRelabel lastLabels inside
    let outer := electionSPSeriesRotateOuter frame moved
    let inner := electionSPSeriesRotateInner frame moved
    .snoc outer
      (electionSPPhysicalSpineConcat before inner initial
        (firstLabels.trans (electionSPSeriesRotateFirstLabels frame moved))
        ((electionSPSeriesFirstProfileLabels lastLabels inside).trans (electionSPSeriesRotateMiddleLabels frame moved)))
      (electionSPSeriesFactorRelabel
        ((electionSPSeriesLastProfileLabels lastLabels inside).trans (electionSPSeriesRotateLastLabels frame moved)) last)
end
section
variable {U W A B : Type}
theorem election_sp_reverse_ENTIRE_actual_support_domain (E : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (domain : ElectionPhysicalTwoTerminalDomain E) :
    ElectionPhysicalTwoTerminalDomain (transportedRelation (electionSPPoleSwapLabels U) E) := by sorry
end
section
variable {U W A B : Type}
theorem election_sp_reverse_ENTIRE_terminal_separator_iff (E : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (q : U) : ElectionPhysicalTerminalSeparator E q ↔
    ElectionPhysicalTerminalSeparator (transportedRelation (electionSPPoleSwapLabels U) E) q := by sorry
end
section
variable {U W A B : Type}
def electionSPSeriesFactorPoleSwap (factor : ElectionSPTerminalIrreducibleFactor U) : ElectionSPTerminalIrreducibleFactor U :=
  ⟨transportedRelation (electionSPPoleSwapLabels U) factor.val,
    election_sp_reverse_ENTIRE_actual_support_domain factor.val factor.property.1,
    graph_iso_strong (electionSPRelabelSupportIso (transportedRelationIso (electionSPPoleSwapLabels U) factor.val)) factor.property.2.1,
    fun q separated => factor.property.2.2 q ((election_sp_reverse_ENTIRE_terminal_separator_iff factor.val q).mpr separated)⟩
end
section
variable {U W A B : Type}
def electionSPSeriesReverseFrame (frame : ElectionSPSeriesSpineFrame U) : ElectionSPSeriesSpineFrame U where
  joint := frame.joint
  left v := match v with
    | Sum.inl pole => pole=0
    | Sum.inr value => value≠frame.joint ∧ ¬frame.left (Sum.inr value)
  first_left := rfl
  last_right := by change ¬(1 : Fin 2)=0; decide
  joint_right := fun outside => outside.1 rfl
end
section
variable {U W A B : Type}
def electionSPSeriesReverseFirstLabels (frame : ElectionSPSeriesSpineFrame U) :
    LabelIso (ElectionSPSeriesSpineFinalInterior frame) (ElectionSPSeriesSpinePrefixInterior (electionSPSeriesReverseFrame frame)) :=
  ⟨id,id,fun _ => rfl,fun _ => rfl⟩
end
section
variable {U W A B : Type}

end
end PublicationFinalAllValid
end PublicationInitialUniverses
end ReducibleFlow.Formal
end
