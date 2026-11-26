module
public import FlatMarkedP2WholeNativeCount
public import FlatMarkedShellReturnSave

@[expose] public section

/-! Actual last-cone return deletion: only-return obstructions are EXACT cone
vertices, and Strong after deletion is equivalent to their shooter bits. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

public theorem lastConeOnlyReturn {portal r : C} {entry : P}
    (data : FlatMarkedShellData C L P portal entry entry) (different : portal ≠ r)
    (a : Sum C (Sum L P)) :
    OnlyOutputNeighbor (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))) (.inl r) a ↔
      ∃ c, a = .inl c ∧ OnlyOutputNeighbor data.cone.fst.val.val r c := by
  rcases a with c | (l | p)
  · constructor
    · intro only
      refine ⟨c,rfl,only.1.2.2,?_⟩
      intro b edge
      exact Sum.inl.inj (only.2 (.inl b) ⟨(by intro same; cases same), (by intro same; cases same), edge⟩)
    · rintro ⟨b,same,only⟩
      have point : c = b := Sum.inl.inj same
      subst b
      refine ⟨⟨(by intro same; cases same),(by intro same; cases same),only.1⟩,?_⟩
      intro a edge
      rcases a with b | (l | p)
      · exact congrArg Sum.inl (only.2 b edge.2.2)
      · exact False.elim edge.2.2
      · exact False.elim (edge.2.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) edge.2.2.1))
  · constructor
    · intro only
      exact False.elim (different only.1.2.2.1.symm)
    · rintro ⟨c,same,_⟩; cases same
  · constructor
    · intro only
      exact False.elim (different only.1.2.2.1.symm)
    · rintro ⟨c,same,_⟩; cases same

theorem flat_marked_last_cone_return_remaining_Strong_iff_forced_shooters
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal r : C} {entry : P} (data : FlatMarkedShellData C L P portal entry entry)
    (different : portal ≠ r) (sink : Sink data.cone.fst.val.val r) :
    Strong (inducedRelation (flatMarkedShellRelation data) (fun v => v ≠ .inl r)) ↔
      ∀ c, OnlyOutputNeighbor data.cone.fst.val.val r c → data.cone.snd.val c := by
  let graph : FlatStrongGraph (Sum C (Sum L P)) (.inr (.inr entry)) :=
    ⟨flatMarkedShellRelation data, flat_marked_shell_assembly_strong cones limbos data,
      flat_marked_shell_assembly_flat data, flat_marked_shell_assembly_loopless data⟩
  have onlyEntry : ∀ b, graph.val (.inl r) b → b = .inr (.inr entry) := by
    intro b edge
    rcases b with c | (l | p)
    · exact False.elim (sink c edge)
    · exact False.elim edge
    · exact congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) edge.1
  rw [flat_marked_arbitrary_physical_return_remaining_strong_iff
    (sumListing cones (sumListing limbos cores)) graph (by intro same; cases same) onlyEntry]
  constructor
  · intro saved c only
    have obstruction := (lastConeOnlyReturn data different (.inl c)).mpr ⟨c,rfl,only⟩
    exact (saved (.inl c) obstruction).2
  · intro shooters a only
    obtain ⟨c,same,inside⟩ := (lastConeOnlyReturn data different a).mp only
    rw [same]
    exact ⟨rfl,shooters c inside⟩

theorem flat_marked_last_cone_return_only_entry {portal r : C} {entry : P}
    (data : FlatMarkedShellData C L P portal entry entry) (sink : Sink data.cone.fst.val.val r)
    (b : Sum C (Sum L P)) :
    flatMarkedShellRelation data (.inl r) b → b = .inr (.inr entry) := by
  intro edge
  rcases b with c | (l | p)
  · exact False.elim (sink c edge)
  · exact False.elim edge
  · exact congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) edge.1

theorem flat_marked_last_cone_return_FULL_indegree
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal r : C} {entry : P} (data : FlatMarkedShellData C L P portal entry entry)
    (different : portal ≠ r) :
    graphInDegree (sumListing cones (sumListing limbos cores)) (flatMarkedShellRelation data) (.inl r) =
      graphInDegree cones data.cone.fst.val.val r := by
  have flags : (fun v => flatMarkedShellRelation data v (.inl r)) =
      Sum.elim (fun c => data.cone.fst.val.val c r) (fun _ : Sum L P => False) := by
    funext v
    apply propext
    rcases v with c | (l | p)
    · exact Iff.rfl
    · change (r = portal ∧ data.limbo.snd.fst.val l) ↔ False
      exact ⟨fun edge => different edge.1.symm, False.elim⟩
    · change (r = portal ∧ data.portalHits p) ↔ False
      exact ⟨fun edge => different edge.1.symm, False.elim⟩
  unfold graphInDegree
  rw [flags, selection_size_marked_sum]
  have zero : selectionSize (sumListing limbos cores).elements (fun _ => False) = 0 :=
    (selection_size_zero_iff_absent (sumListing limbos cores) _).mpr (fun _ impossible => impossible)
  rw [zero,Nat.add_zero]

abbrev FlatMarkedP2SavedConeData {V : Type u} (r : V) :=
  {cone : FlatMarkedConeData (Sum Unit V) (.inl ()) //
    Sink cone.fst.val.val (.inr r) ∧ ∀ a, OnlyOutputNeighbor cone.fst.val.val (.inr r) a → cone.snd.val a}

abbrev FlatMarkedP2IndependentConeCode {V : Type u} (r : V) :=
  (graph : FixedSourceMarkedSinkDAG V r) ×
    CoverPredicate (fun v => Sink graph.val.val.val v ∨ OnlyOutputNeighbor graph.val.val.val (.inr r) v)

noncomputable def flatMarkedP2SavedConeCodeLabels {V : Type u} (r : V) :
    LabelIso (FlatMarkedP2IndependentConeCode r) (FlatMarkedP2SavedConeData r) where
  forward code := ⟨⟨code.1.val,⟨code.2.val,fun a sink => code.2.property a (Or.inl sink)⟩⟩,
    code.1.property,fun a only => code.2.property a (Or.inr only)⟩
  backward cone := ⟨⟨cone.val.fst,cone.property.1⟩,⟨cone.val.snd.val,fun a needed =>
    needed.elim (cone.val.snd.property a) (cone.property.2 a)⟩⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem flat_marked_P2_saved_cone_code_graph_and_shooters_preserved {V : Type u}
    (r : V) (code : FlatMarkedP2IndependentConeCode r) :
    ((flatMarkedP2SavedConeCodeLabels r).forward code).val.fst.val.val = code.1.val.val.val ∧
    ((flatMarkedP2SavedConeCodeLabels r).forward code).val.snd.val = code.2.val := ⟨rfl,rfl⟩

end ReducibleFlow.Formal

