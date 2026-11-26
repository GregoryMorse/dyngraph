module
public import SingleSourceArithmetic

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

abbrev MarkedRequiredMatrix (A : Type u) (B : Type w) (required : B → Prop) :=
  {edges : A → Option B → Prop //
    (∀ a, ∃ target, edges a target) ∧ (∀ b, required b → ∃ a, edges a (.some b))}

def markedMatrixHit {required : B → Prop} (edges : MarkedRequiredMatrix A B required) : A → Prop :=
  fun a => edges.val a none

def markedMatrixOnly {required : B → Prop} (edges : MarkedRequiredMatrix A B required) : A → Prop :=
  fun a => ∀ b, ¬ edges.val a (.some b)

theorem marked_matrix_only_hits {required : B → Prop} (edges : MarkedRequiredMatrix A B required)
    (a : A) (only : markedMatrixOnly edges a) : markedMatrixHit edges a := by
  obtain ⟨target, hit⟩ := edges.property.1 a
  cases target with
  | none => exact hit
  | some b => exact False.elim (only b hit)

abbrev MarkedShootingData (A : Type u) (B : Type w) (required : B → Prop) :=
  Sigma (fun hit : A → Prop => Sigma (fun only : {only : A → Prop // ∀ a, only a → hit a} =>
    FixedIsolatedMatrix A B required only.val))

def markedShootingEncode {required : B → Prop} (edges : MarkedRequiredMatrix A B required) :
    MarkedShootingData A B required :=
  ⟨markedMatrixHit edges, ⟨markedMatrixOnly edges, marked_matrix_only_hits edges⟩,
    ⟨⟨fun a b => edges.val a (.some b), edges.property.2⟩, fun _ => Iff.rfl⟩⟩

noncomputable def markedShootingDecode {required : B → Prop} (data : MarkedShootingData A B required) :
    MarkedRequiredMatrix A B required :=
  ⟨(fun a target => match target with
    | none => data.fst a
    | some b => data.snd.snd.val.val a b), by
    intro a
    by_cases only : data.snd.fst.val a
    · exact ⟨none, data.snd.fst.property a only⟩
    · have ordinary : ∃ b, data.snd.snd.val.val a b := by
        apply Classical.byContradiction
        intro missed
        exact only ((data.snd.snd.property a).mp (fun b edge => missed ⟨b, edge⟩))
      obtain ⟨b, hit⟩ := ordinary
      exact ⟨some b, hit⟩,
    data.snd.snd.val.property⟩

theorem marked_shooting_decode_encode {required : B → Prop} (edges : MarkedRequiredMatrix A B required) :
    markedShootingDecode (markedShootingEncode edges) = edges := by
  apply Subtype.ext
  funext a target
  cases target <;> rfl

theorem marked_shooting_encode_decode {required : B → Prop} (data : MarkedShootingData A B required) :
    markedShootingEncode (markedShootingDecode data) = data := by
  rcases data with ⟨hit, ⟨only, contained⟩, ⟨⟨ordinary, covered⟩, isolated⟩⟩
  have same : (fun a => ∀ b, ¬ ordinary a b) = only := by
    funext a
    exact propext (isolated a)
  cases same
  rfl

noncomputable def markedShootingLabels (required : B → Prop) :
    LabelIso (MarkedRequiredMatrix A B required) (MarkedShootingData A B required) where
  forward := markedShootingEncode
  backward := markedShootingDecode
  left_inverse := marked_shooting_decode_encode
  right_inverse := marked_shooting_encode_decode

noncomputable def markedRequiredMatrixListing (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) : FiniteListing (MarkedRequiredMatrix A B required) :=
  subtypeListing (matrixListing rows (optionListing targets)) _

noncomputable def markedShootingDataListing (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) : FiniteListing (MarkedShootingData A B required) :=
  sigmaListing (predicateListing rows.elements rows.complete) (fun hit =>
    sigmaListing (subtypeListing (predicateListing rows.elements rows.complete)
      (fun only => ∀ a, only a → hit a)) (fun only => fixedIsolatedMatrixListing rows targets required only.val))

theorem marked_shooting_matrix_count (rows : FiniteListing A) (targets : FiniteListing B) (required : B → Prop) :
    finiteCardinality ⟨markedRequiredMatrixListing rows targets required⟩ =
      finiteCardinality ⟨markedShootingDataListing rows targets required⟩ :=
  cardinality_bijection _ _ markedShootingEncode markedShootingDecode
    marked_shooting_decode_encode marked_shooting_encode_decode

end ReducibleFlow.Formal

