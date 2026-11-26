module
public import MarkedShootingMatrices

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

abbrev MarkedShootingStratum (rows : FiniteListing A) (B : Type w) (required : B → Prop) (d o : Nat) :=
  {edges : MarkedRequiredMatrix A B required //
    selectionSize rows.elements (markedMatrixHit edges) = d ∧ selectionSize rows.elements (markedMatrixOnly edges) = o}

abbrev MarkedShootingStratumData (rows : FiniteListing A) (B : Type w) (required : B → Prop) (d o : Nat) :=
  Sigma (fun hit : {hit : A → Prop // selectionSize rows.elements hit = d} =>
    Sigma (fun only : ContainedSubset rows hit.val o => FixedIsolatedMatrix A B required only.val))

def markedShootingStratumEncode (rows : FiniteListing A) (required : B → Prop) (d o : Nat)
    (edges : MarkedShootingStratum rows B required d o) : MarkedShootingStratumData rows B required d o :=
  ⟨⟨markedMatrixHit edges.val, edges.property.1⟩,
    ⟨markedMatrixOnly edges.val, marked_matrix_only_hits edges.val, edges.property.2⟩,
    (markedShootingEncode edges.val).snd.snd⟩

noncomputable def markedShootingStratumDecode (rows : FiniteListing A) (required : B → Prop) (d o : Nat)
    (data : MarkedShootingStratumData rows B required d o) : MarkedShootingStratum rows B required d o := by
  let raw : MarkedShootingData A B required :=
    ⟨data.fst.val, ⟨data.snd.fst.val, data.snd.fst.property.1⟩, data.snd.snd⟩
  have only : markedMatrixOnly (markedShootingDecode raw) = data.snd.fst.val := by
    funext a
    exact propext (data.snd.snd.property a)
  exact ⟨markedShootingDecode raw, data.fst.property, by rw [only]; exact data.snd.fst.property.2⟩

theorem marked_shooting_stratum_decode_encode (rows : FiniteListing A) (required : B → Prop) (d o : Nat)
    (edges : MarkedShootingStratum rows B required d o) :
    markedShootingStratumDecode rows required d o (markedShootingStratumEncode rows required d o edges) = edges := by
  apply Subtype.ext
  exact marked_shooting_decode_encode edges.val

theorem marked_shooting_stratum_encode_decode (rows : FiniteListing A) (required : B → Prop) (d o : Nat)
    (data : MarkedShootingStratumData rows B required d o) :
    markedShootingStratumEncode rows required d o (markedShootingStratumDecode rows required d o data) = data := by
  rcases data with ⟨⟨hit, hitSize⟩, ⟨only, contained, onlySize⟩, ⟨⟨ordinary, covered⟩, isolated⟩⟩
  have same : (fun a => ∀ b, ¬ ordinary a b) = only := by
    funext a
    exact propext (isolated a)
  cases same
  rfl

noncomputable def markedShootingStratumLabels (rows : FiniteListing A) (required : B → Prop) (d o : Nat) :
    LabelIso (MarkedShootingStratum rows B required d o) (MarkedShootingStratumData rows B required d o) where
  forward := markedShootingStratumEncode rows required d o
  backward := markedShootingStratumDecode rows required d o
  left_inverse := marked_shooting_stratum_decode_encode rows required d o
  right_inverse := marked_shooting_stratum_encode_decode rows required d o

noncomputable def markedShootingStratumListing (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (d o : Nat) : FiniteListing (MarkedShootingStratum rows B required d o) :=
  subtypeListing (markedRequiredMatrixListing rows targets required) _

noncomputable def markedShootingStratumDataListing (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (d o : Nat) : FiniteListing (MarkedShootingStratumData rows B required d o) :=
  sigmaListing (subsetSizeListing rows d) (fun hit =>
    sigmaListing (containedSubsetListing rows hit.val o) (fun only => fixedIsolatedMatrixListing rows targets required only.val))

theorem marked_shooting_stratum_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (d o : Nat) :
    finiteCardinality ⟨markedShootingStratumListing rows targets required d o⟩ =
      finiteCardinality ⟨markedShootingStratumDataListing rows targets required d o⟩ :=
  cardinality_bijection _ _ (markedShootingStratumEncode rows required d o) (markedShootingStratumDecode rows required d o)
    (marked_shooting_stratum_decode_encode rows required d o) (marked_shooting_stratum_encode_decode rows required d o)

end ReducibleFlow.Formal

