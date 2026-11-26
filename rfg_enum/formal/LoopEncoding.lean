module
public import GraphIso

@[expose] public section

/-! The loop/entry-edge encoding is an exact equivariant bijection.
The maps below operate on graph relations and do not rely on counts. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root

theorem deleted_withoutLoops_eq (E : V → V → Prop) (x : V) :
    deleteVertex (withoutLoops E) x = withoutLoops (deleteVertex E x) := by
  funext a b
  apply propext
  simp only [deleteVertex, withoutLoops, and_comm, and_left_comm, and_assoc]

theorem dominates_withoutLoops_iff {E : V → V → Prop} {root x v : V} :
    Dominates (withoutLoops E) root x v ↔ Dominates E root x v := by
  unfold Dominates
  rw [deleted_withoutLoops_eq]
  simp only [reach_withoutLoops]

theorem hu_withoutLoops_iff {E : V → V → Prop} {root : V} :
    HUreducible (withoutLoops E) root ↔ HUreducible E root := by
  constructor
  · intro ⟨F, subset, acyclic, back⟩
    refine ⟨F, fun _ _ edge => (subset _ _ edge).2, acyclic, ?_⟩
    intro u v edge missing
    classical
    by_cases same : u = v
    · exact Or.inr (Or.inl same.symm)
    · exact dominates_withoutLoops_iff.mp (back u v ⟨same, edge⟩ missing)
  · exact hu_under_deletion (fun _ _ edge => edge.2)

def encodeEntryLoops (E : V → V → Prop) (root a b : V) : Prop :=
  b ≠ root ∧ ((a = b ∧ E a root) ∨ (a ≠ b ∧ E a b))

def decodeEntryLoops (F : V → V → Prop) (root a b : V) : Prop :=
  a ≠ b ∧ ((b = root ∧ F a a) ∨ (b ≠ root ∧ F a b))

theorem encoded_source (E : V → V → Prop) (root : V) : Source (encodeEntryLoops E root) root :=
  fun _ edge => edge.1 rfl

theorem decoded_loopless (F : V → V → Prop) (root : V) : Loopless (decodeEntryLoops F root) :=
  fun _ edge => edge.1 rfl

theorem decode_encode {E : V → V → Prop} {root : V} (loopless : Loopless E) :
    decodeEntryLoops (encodeEntryLoops E root) root = E := by
  funext a b
  apply propext
  constructor
  · intro ⟨ne, cases⟩
    rcases cases with ⟨eq, _, ⟨_, edge⟩ | ⟨no, _⟩⟩ | ⟨_, _, ⟨eq, _⟩ | ⟨_, edge⟩⟩
    · simpa only [eq] using edge
    · exact False.elim (no rfl)
    · exact False.elim (ne eq)
    · exact edge
  · intro edge
    have ne : a ≠ b := by
      intro eq
      subst b
      exact loopless a edge
    refine ⟨ne, ?_⟩
    classical
    by_cases eq : b = root
    · left
      exact ⟨eq, fun ar => ne (ar.trans eq.symm), Or.inl ⟨rfl, by simpa only [eq] using edge⟩⟩
    · right
      exact ⟨eq, eq, Or.inr ⟨ne, edge⟩⟩

theorem encode_decode {F : V → V → Prop} {root : V} (source : Source F root) :
    encodeEntryLoops (decodeEntryLoops F root) root = F := by
  funext a b
  apply propext
  constructor
  · intro ⟨br, cases⟩
    rcases cases with ⟨eq, _, ⟨_, edge⟩ | ⟨ne, _⟩⟩ | ⟨_, _, ⟨eq, _⟩ | ⟨_, edge⟩⟩
    · simpa only [eq] using edge
    · exact False.elim (ne rfl)
    · exact False.elim (br eq)
    · exact edge
  · intro edge
    have br : b ≠ root := by
      intro eq
      subst b
      exact source a edge
    refine ⟨br, ?_⟩
    classical
    by_cases eq : a = b
    · left
      exact ⟨eq, fun ar => br (eq.symm.trans ar), Or.inl ⟨rfl, by simpa only [eq] using edge⟩⟩
    · right
      exact ⟨eq, eq, Or.inr ⟨br, edge⟩⟩

theorem encoded_withoutLoops {E : V → V → Prop} {root : V} (loopless : Loopless E) :
    withoutLoops (encodeEntryLoops E root) = eraseIncoming E root := by
  funext a b
  apply propext
  constructor
  · intro ⟨ne, br, cases⟩
    rcases cases with ⟨eq, _⟩ | ⟨_, edge⟩
    · exact False.elim (ne eq)
    · exact ⟨br, edge⟩
  · intro ⟨br, edge⟩
    have ne : a ≠ b := by
      intro eq
      subst b
      exact loopless a edge
    exact ⟨ne, br, Or.inr ⟨ne, edge⟩⟩

theorem encoded_hu_iff {E : V → V → Prop} {root : V} (loopless : Loopless E) :
    HUreducible (encodeEntryLoops E root) root ↔ HUreducible E root := by
  rw [← hu_withoutLoops_iff, encoded_withoutLoops loopless]
  exact hu_eraseIncoming_iff

theorem encoded_flow_iff {E : V → V → Prop} {root : V} (loopless : Loopless E) :
    Flow (encodeEntryLoops E root) root ↔ Flow E root := by
  have paths : ∀ v, Reach (encodeEntryLoops E root) root v ↔ Reach E root v := by
    intro v
    rw [← reach_withoutLoops, encoded_withoutLoops loopless]
    exact reach_root_eraseIncoming_iff
  exact ⟨fun h v => (paths v).mp (h v), fun h v => (paths v).mpr (h v)⟩

theorem encoded_collapse_iff {E : V → V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (loopless : Loopless E) (flow : Flow E root) :
    T1T2Collapse (encodeEntryLoops E root) root ↔ T1T2Collapse E root := by
  constructor
  · intro reduction
    exact hu_collapse_bounded vertices.length V E root vertices (Nat.le_refl _) complete flow
      ((encoded_hu_iff loopless).mp (collapse_hu reduction))
  · intro reduction
    exact hu_collapse_bounded vertices.length V (encodeEntryLoops E root) root vertices
      (Nat.le_refl _) complete ((encoded_flow_iff loopless).mpr flow)
      ((encoded_hu_iff loopless).mpr (collapse_hu reduction))

/-- The transformation commutes with every rooted graph isomorphism;
this is the required equivariance, not just equality of labeled counts. -/
def GraphIso.encodeLoops {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (root : V) :
    GraphIso (encodeEntryLoops E root) (encodeEntryLoops F (iso.forward root)) where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
  edge_iff := by
    intro a b
    constructor
    · intro ⟨br, cases⟩
      refine ⟨fun eq => br (iso_injective iso eq), ?_⟩
      rcases cases with ⟨eq, edge⟩ | ⟨ne, edge⟩
      · exact Or.inl ⟨congrArg iso.forward eq, (iso.edge_iff a root).mp edge⟩
      · exact Or.inr ⟨fun eq => ne (iso_injective iso eq), (iso.edge_iff a b).mp edge⟩
    · intro ⟨br, cases⟩
      refine ⟨fun eq => br (congrArg iso.forward eq), ?_⟩
      rcases cases with ⟨eq, edge⟩ | ⟨ne, edge⟩
      · exact Or.inl ⟨iso_injective iso eq, (iso.edge_iff a root).mpr edge⟩
      · exact Or.inr ⟨fun eq => ne (congrArg iso.forward eq), (iso.edge_iff a b).mpr edge⟩

def GraphIso.decodeLoops {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (root : V) :
    GraphIso (decodeEntryLoops E root) (decodeEntryLoops F (iso.forward root)) where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
  edge_iff := by
    intro a b
    constructor
    · intro ⟨ne, cases⟩
      refine ⟨fun eq => ne (iso_injective iso eq), ?_⟩
      rcases cases with ⟨eq, edge⟩ | ⟨br, edge⟩
      · exact Or.inl ⟨congrArg iso.forward eq, (iso.edge_iff a a).mp edge⟩
      · exact Or.inr ⟨fun eq => br (iso_injective iso eq), (iso.edge_iff a b).mp edge⟩
    · intro ⟨ne, cases⟩
      refine ⟨fun eq => ne (congrArg iso.forward eq), ?_⟩
      rcases cases with ⟨eq, edge⟩ | ⟨br, edge⟩
      · exact Or.inl ⟨iso_injective iso eq, (iso.edge_iff a a).mpr edge⟩
      · exact Or.inr ⟨fun eq => br (congrArg iso.forward eq), (iso.edge_iff a b).mpr edge⟩

abbrev SimpleReducible (root : V) :=
  {E : V → V → Prop // Loopless E ∧ Flow E root ∧ T1T2Collapse E root}

abbrev LoopySourceReducible (root : V) :=
  {F : V → V → Prop // Source F root ∧ Flow F root ∧ T1T2Collapse F root}

def encodeFamily (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V)
    (graph : SimpleReducible root) : LoopySourceReducible root :=
  ⟨encodeEntryLoops graph.val root, encoded_source _ _,
    (encoded_flow_iff graph.property.1).mpr graph.property.2.1,
    (encoded_collapse_iff vertices complete graph.property.1 graph.property.2.1).mpr
      graph.property.2.2⟩

def decodeFamily (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V)
    (graph : LoopySourceReducible root) : SimpleReducible root := by
  have loopless := decoded_loopless graph.val root
  have equality := encode_decode graph.property.1
  have encodedFlow : Flow (encodeEntryLoops (decodeEntryLoops graph.val root) root) root := by
    rw [equality]
    exact graph.property.2.1
  have flow := (encoded_flow_iff loopless).mp encodedFlow
  have collapse : T1T2Collapse (encodeEntryLoops (decodeEntryLoops graph.val root) root) root := by
    rw [equality]
    exact graph.property.2.2
  exact ⟨decodeEntryLoops graph.val root, loopless, flow,
    (encoded_collapse_iff vertices complete loopless flow).mp collapse⟩

theorem family_decode_encode (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V)
    (graph : SimpleReducible root) :
    decodeFamily vertices complete root (encodeFamily vertices complete root graph) = graph := by
  apply Subtype.ext
  exact decode_encode graph.property.1

theorem family_encode_decode (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V)
    (graph : LoopySourceReducible root) :
    encodeFamily vertices complete root (decodeFamily vertices complete root graph) = graph := by
  apply Subtype.ext
  exact encode_decode graph.property.1

def RootedIsomorphic (root : V) (E F : V → V → Prop) : Prop :=
  ∃ iso : GraphIso E F, iso.forward root = root

theorem rooted_iso_refl (root : V) (E : V → V → Prop) : RootedIsomorphic root E E :=
  ⟨GraphIso.refl E, rfl⟩

theorem rooted_iso_symm {root : V} {E F : V → V → Prop}
    (isomorphic : RootedIsomorphic root E F) : RootedIsomorphic root F E := by
  obtain ⟨iso, fixed⟩ := isomorphic
  refine ⟨iso.symm, ?_⟩
  change iso.backward root = root
  have eq := congrArg iso.backward fixed
  simpa only [iso.left_inverse] using eq.symm

theorem rooted_iso_trans {root : V} {E F G : V → V → Prop}
    (first : RootedIsomorphic root E F) (second : RootedIsomorphic root F G) :
    RootedIsomorphic root E G := by
  obtain ⟨a, af⟩ := first
  obtain ⟨b, bf⟩ := second
  refine ⟨a.trans b, ?_⟩
  change b.forward (a.forward root) = root
  rw [af, bf]

def rootedFamilySetoid (root : V) (P : (V → V → Prop) → Prop) : Setoid {E // P E} where
  r := fun a b => RootedIsomorphic root a.val b.val
  iseqv := ⟨fun a => rooted_iso_refl root a.val, rooted_iso_symm, rooted_iso_trans⟩

def SimpleReducibleOrbits (root : V) := Quotient (rootedFamilySetoid root
  (fun E => Loopless E ∧ Flow E root ∧ T1T2Collapse E root))

def LoopySourceOrbits (root : V) := Quotient (rootedFamilySetoid root
  (fun F => Source F root ∧ Flow F root ∧ T1T2Collapse F root))

theorem encoding_respects_iso {root : V} {E F : V → V → Prop}
    (isomorphic : RootedIsomorphic root E F) :
    RootedIsomorphic root (encodeEntryLoops E root) (encodeEntryLoops F root) := by
  obtain ⟨iso, fixed⟩ := isomorphic
  let new : GraphIso (encodeEntryLoops E root) (encodeEntryLoops F root) :=
    { forward := iso.forward, backward := iso.backward,
      left_inverse := iso.left_inverse, right_inverse := iso.right_inverse,
      edge_iff := by
        intro a b
        simpa only [GraphIso.encodeLoops, fixed] using (iso.encodeLoops root).edge_iff a b }
  exact ⟨new, fixed⟩

theorem decoding_respects_iso {root : V} {E F : V → V → Prop}
    (isomorphic : RootedIsomorphic root E F) :
    RootedIsomorphic root (decodeEntryLoops E root) (decodeEntryLoops F root) := by
  obtain ⟨iso, fixed⟩ := isomorphic
  let new : GraphIso (decodeEntryLoops E root) (decodeEntryLoops F root) :=
    { forward := iso.forward, backward := iso.backward,
      left_inverse := iso.left_inverse, right_inverse := iso.right_inverse,
      edge_iff := by
        intro a b
        simpa only [GraphIso.decodeLoops, fixed] using (iso.decodeLoops root).edge_iff a b }
  exact ⟨new, fixed⟩

def encodeOrbit (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V) :
    SimpleReducibleOrbits root → LoopySourceOrbits root :=
  Quotient.lift (fun graph => Quotient.mk _ (encodeFamily vertices complete root graph))
    (fun _ _ same => Quotient.sound (encoding_respects_iso same))

def decodeOrbit (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V) :
    LoopySourceOrbits root → SimpleReducibleOrbits root :=
  Quotient.lift (fun graph => Quotient.mk _ (decodeFamily vertices complete root graph))
    (fun _ _ same => Quotient.sound (decoding_respects_iso same))

theorem orbit_decode_encode (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V)
    (orbit : SimpleReducibleOrbits root) :
    decodeOrbit vertices complete root (encodeOrbit vertices complete root orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph =>
      change Quotient.mk _ (decodeFamily vertices complete root
        (encodeFamily vertices complete root graph)) = Quotient.mk _ graph
      rw [family_decode_encode]

theorem orbit_encode_decode (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V)
    (orbit : LoopySourceOrbits root) :
    encodeOrbit vertices complete root (decodeOrbit vertices complete root orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph =>
      change Quotient.mk _ (encodeFamily vertices complete root
        (decodeFamily vertices complete root graph)) = Quotient.mk _ graph
      rw [family_encode_decode]

theorem loop_encoding_orbit_bijection (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (root : V) : ∃ (f : SimpleReducibleOrbits root → LoopySourceOrbits root)
      (g : LoopySourceOrbits root → SimpleReducibleOrbits root),
      (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b) :=
  ⟨encodeOrbit vertices complete root, decodeOrbit vertices complete root,
    orbit_decode_encode vertices complete root, orbit_encode_decode vertices complete root⟩

end ReducibleFlow.Formal

