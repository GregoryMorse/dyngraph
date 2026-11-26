module
public import Init.Data.Rat.Lemmas
public import Init.Data.List.Sort.Basic
/-!
# Independent graph-enumeration interfaces (whole-paper coverage still partial)
Only canonical Lean core is imported. Reviewed implementation holes have
complete selected defining equations; Solution supplies admission-free values.
T1/T2 is literal, and graph populations
are explicit. Every claim is all-order, with its stated boundary hypotheses.
Basic path/SEM coverage lists may contain duplicates; counted FiniteListings
are complete and duplicate-free. Selected population-enumerator order is
irrelevant by the permutation/observation theorems. See INTERFACE_COVERAGE.json
for the exact remaining scope; compilation alone does not close that gate.
-/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Formal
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

end ReducibleFlow.Formal
end
