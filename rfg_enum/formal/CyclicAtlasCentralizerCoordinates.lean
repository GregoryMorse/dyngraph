module
public import CycleInventoryConjugacy
public import EquivariantSingleOrbitRelabeling

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

universe u
variable {I : Type u}

abbrev CyclicAtlasCentralizer (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :=
  {labels : LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex sizes) //
    ∀ v, labels.forward ((cyclicAtlasPermutation sizes positive).forward v) =
      (cyclicAtlasPermutation sizes positive).forward (labels.forward v)}

def cyclicAtlasCentralizerIndices (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (centralizer : CyclicAtlasCentralizer sizes positive) : LabelIso I I :=
  (cyclicAtlasOrbitIndexLabels sizes positive).symm.trans
    ((permutationOrbitRelabelLabels centralizer.val (cyclicAtlasPermutation sizes positive)
      (cyclicAtlasPermutation sizes positive) centralizer.property).trans
      (cyclicAtlasOrbitIndexLabels sizes positive))

theorem cyclic_atlas_centralizer_index (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (centralizer : CyclicAtlasCentralizer sizes positive) (v : CyclicAtlasVertex sizes) :
    (cyclicAtlasCentralizerIndices sizes positive centralizer).forward v.fst =
      (centralizer.val.forward v).fst := by
  have same : permutationOrbitOf (cyclicAtlasPermutation sizes positive)
      (cyclicAtlasOrigin sizes positive v.fst) =
      permutationOrbitOf (cyclicAtlasPermutation sizes positive) v :=
    Quotient.sound ((cyclic_atlas_orbit_iff_index sizes positive _ v).mpr rfl)
  exact congrArg (fun orbit => (cyclicAtlasOrbitIndexLabels sizes positive).forward
    ((permutationOrbitRelabelLabels centralizer.val (cyclicAtlasPermutation sizes positive)
      (cyclicAtlasPermutation sizes positive) centralizer.property).forward orbit)) same

theorem cyclic_atlas_centralizer_preserves_length (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (centralizer : CyclicAtlasCentralizer sizes positive) (i : I) :
    sizes ((cyclicAtlasCentralizerIndices sizes positive centralizer).forward i) = sizes i := by
  let atlas : PermutationCycleAtlas (cyclicAtlasPermutation sizes positive) sizes positive :=
    ⟨LabelIso.identity _, fun _ => rfl⟩
  have original := cycle_atlas_exact_period atlas (cyclicAtlasOrigin sizes positive i)
  have transported := (equivariant_exact_period_iff centralizer.val
    (cyclicAtlasPermutation sizes positive) (cyclicAtlasPermutation sizes positive)
    centralizer.property (sizes i) (cyclicAtlasOrigin sizes positive i)).mpr original
  have actual := cycle_atlas_exact_period atlas
    (centralizer.val.forward (cyclicAtlasOrigin sizes positive i))
  have period := exact_permutation_period_unique (cyclicAtlasPermutation sizes positive)
    (centralizer.val.forward (cyclicAtlasOrigin sizes positive i)) _ _ actual transported
  exact (congrArg sizes
    (cyclic_atlas_centralizer_index sizes positive centralizer (cyclicAtlasOrigin sizes positive i))).trans period

def cyclicAtlasCentralizerPhase (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (centralizer : CyclicAtlasCentralizer sizes positive) (i : I) : Fin (sizes i) :=
  ⟨(centralizer.val.forward (cyclicAtlasOrigin sizes positive i)).snd.val, by
    have lengths : sizes (centralizer.val.forward (cyclicAtlasOrigin sizes positive i)).fst = sizes i :=
      (congrArg sizes
        (cyclic_atlas_centralizer_index sizes positive centralizer (cyclicAtlasOrigin sizes positive i))).symm.trans
        (cyclic_atlas_centralizer_preserves_length sizes positive centralizer i)
    exact Nat.lt_of_lt_of_eq
      (centralizer.val.forward (cyclicAtlasOrigin sizes positive i)).snd.isLt lengths⟩

theorem cyclic_atlas_centralizer_origin_ext (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (first second : CyclicAtlasCentralizer sizes positive)
    (same : ∀ i, first.val.forward (cyclicAtlasOrigin sizes positive i) =
      second.val.forward (cyclicAtlasOrigin sizes positive i)) : first = second := by
  apply Subtype.ext
  apply label_iso_ext
  rintro ⟨i, j⟩
  have represented := cyclic_atlas_from_origin sizes positive i j
  rw [← represented]
  rw [equivariant_labels_power first.val (cyclicAtlasPermutation sizes positive)
    (cyclicAtlasPermutation sizes positive) first.property,
    equivariant_labels_power second.val (cyclicAtlasPermutation sizes positive)
    (cyclicAtlasPermutation sizes positive) second.property, same i]

def cyclicPhaseLabels (size : Nat) (positive : 0 < size) (phase : Fin size) :
    LabelIso (Fin size) (Fin size) := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  exact {
    forward := fun v => v + phase
    backward := fun v => v - phase
    left_inverse := fun v => by grind
    right_inverse := fun v => by grind }

theorem cyclic_phase_labels_commutes (size : Nat) (positive : 0 < size)
    (phase v : Fin size) :
    (cyclicPhaseLabels size positive phase).forward ((cyclicPermutation size positive).forward v) =
      (cyclicPermutation size positive).forward ((cyclicPhaseLabels size positive phase).forward v) := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  change (v + 1) + phase = (v + phase) + 1
  grind

def cyclicAtlasPhaseLabels (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (phase : ∀ i, Fin (sizes i)) : LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex sizes) :=
  fiberwiseLabelIso (fun i => cyclicPhaseLabels (sizes i) (positive i) (phase i))

theorem cyclic_atlas_phase_labels_commutes (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (phase : ∀ i, Fin (sizes i)) (v : CyclicAtlasVertex sizes) :
    (cyclicAtlasPhaseLabels sizes positive phase).forward ((cyclicAtlasPermutation sizes positive).forward v) =
      (cyclicAtlasPermutation sizes positive).forward ((cyclicAtlasPhaseLabels sizes positive phase).forward v) :=
  congrArg (Sigma.mk v.fst) (cyclic_phase_labels_commutes (sizes v.fst) (positive v.fst) (phase v.fst) v.snd)

abbrev CyclicAtlasCentralizerCode (sizes : I → Nat) :=
  {indices : LabelIso I I // ∀ i, sizes (indices.forward i) = sizes i} × (∀ i, Fin (sizes i))

def cyclicAtlasCentralizerEncode (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (centralizer : CyclicAtlasCentralizer sizes positive) : CyclicAtlasCentralizerCode sizes :=
  (⟨cyclicAtlasCentralizerIndices sizes positive centralizer,
    cyclic_atlas_centralizer_preserves_length sizes positive centralizer⟩,
    cyclicAtlasCentralizerPhase sizes positive centralizer)

def cyclicAtlasCentralizerDecode (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (code : CyclicAtlasCentralizerCode sizes) : CyclicAtlasCentralizer sizes positive :=
  ⟨(cyclicAtlasPhaseLabels sizes positive code.snd).trans
    (cyclicAtlasReindexLabels sizes code.fst.val code.fst.property), fun v =>
    (congrArg (cyclicAtlasReindexLabels sizes code.fst.val code.fst.property).forward
      (cyclic_atlas_phase_labels_commutes sizes positive code.snd v)).trans
      (cyclic_atlas_reindex_commutes sizes positive code.fst.val code.fst.property
        ((cyclicAtlasPhaseLabels sizes positive code.snd).forward v))⟩

theorem cyclic_atlas_centralizer_decode_origin (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (code : CyclicAtlasCentralizerCode sizes) (i : I) :
    (cyclicAtlasCentralizerDecode sizes positive code).val.forward (cyclicAtlasOrigin sizes positive i) =
      ⟨code.fst.val.forward i, ⟨(code.snd i).val, (code.fst.property i).symm ▸ (code.snd i).isLt⟩⟩ := by
  letI : NeZero (sizes i) := ⟨Nat.ne_of_gt (positive i)⟩
  apply cyclic_atlas_vertex_ext
  · rfl
  · change ((0 : Fin (sizes i)) + code.snd i).val = (code.snd i).val
    rw [Fin.zero_add]

theorem cyclic_atlas_centralizer_decode_encode (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (centralizer : CyclicAtlasCentralizer sizes positive) :
    cyclicAtlasCentralizerDecode sizes positive (cyclicAtlasCentralizerEncode sizes positive centralizer) = centralizer := by
  apply cyclic_atlas_centralizer_origin_ext sizes positive
  intro i
  rw [cyclic_atlas_centralizer_decode_origin]
  apply cyclic_atlas_vertex_ext
  · exact cyclic_atlas_centralizer_index sizes positive centralizer (cyclicAtlasOrigin sizes positive i)
  · rfl

theorem cyclic_atlas_centralizer_encode_decode (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (code : CyclicAtlasCentralizerCode sizes) :
    cyclicAtlasCentralizerEncode sizes positive (cyclicAtlasCentralizerDecode sizes positive code) = code := by
  apply Prod.ext
  · apply Subtype.ext
    apply label_iso_ext
    intro i
    have index := cyclic_atlas_centralizer_index sizes positive
      (cyclicAtlasCentralizerDecode sizes positive code) (cyclicAtlasOrigin sizes positive i)
    rw [cyclic_atlas_centralizer_decode_origin] at index
    exact index
  · funext i
    apply Fin.ext
    change ((cyclicAtlasCentralizerDecode sizes positive code).val.forward
      (cyclicAtlasOrigin sizes positive i)).snd.val = (code.snd i).val
    rw [cyclic_atlas_centralizer_decode_origin]

def cyclicAtlasCentralizerLabels (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (CyclicAtlasCentralizer sizes positive) (CyclicAtlasCentralizerCode sizes) where
  forward := cyclicAtlasCentralizerEncode sizes positive
  backward := cyclicAtlasCentralizerDecode sizes positive
  left_inverse := cyclic_atlas_centralizer_decode_encode sizes positive
  right_inverse := cyclic_atlas_centralizer_encode_decode sizes positive

end ReducibleFlow.Formal

