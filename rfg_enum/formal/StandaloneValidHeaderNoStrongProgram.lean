module
public import OeisStrongNoHeaderFamilies
public import OeisStrongHeaderSelectors

@[expose] public section

/-! The literal NO callback: ACTUAL Strong BEFORE ACTUAL SOME, with
ALL ELEVEN distinct live caches retained. No new own cache or count oracle.
Public SOME's n0unit gives raw residual0; the entry offset remains1. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderNoStrongCaches :=
  StandaloneValidHeaderStrongRobinsonCaches × StandaloneValidHeaderStrongSomeCaches

def StandaloneValidHeaderNoStrongModels (caches : StandaloneValidHeaderNoStrongCaches) : Prop :=
  StandaloneValidHeaderStrongRobinsonModels caches.fst ∧ StandaloneValidHeaderStrongSomeCachesModels caches.snd

noncomputable def standaloneValidHeaderNoStrongValue (n : Nat) : Int :=
  standaloneValidHeaderStrongRobinsonValue n - standaloneValidHeaderStrongSomePublicValue n

def standaloneValidHeaderNoStrongQuery (n : Nat) (caches : StandaloneValidHeaderNoStrongCaches) :
    Option Int × StandaloneValidHeaderNoStrongCaches :=
  let strong := standaloneValidHeaderStrongRobinsonQuery n caches.fst
  let some := standaloneValidHeaderStrongSomeCachedQuery n caches.snd
  (some.fst.map (fun value => strong.fst - value), (strong.snd, some.snd))

theorem standalone_valid_header_no_strong_empty_models :
    StandaloneValidHeaderNoStrongModels (([], [], []), ([], [], [], [], [], [], [], [])) :=
  ⟨standalone_valid_header_strong_robinson_empty_models, standalone_valid_header_strong_some_caches_empty_models⟩

theorem standalone_valid_header_no_strong_query_models (n : Nat) (caches : StandaloneValidHeaderNoStrongCaches)
    (models : StandaloneValidHeaderNoStrongModels caches) :
    (standaloneValidHeaderNoStrongQuery n caches).fst = some (standaloneValidHeaderNoStrongValue n) ∧
      StandaloneValidHeaderNoStrongModels (standaloneValidHeaderNoStrongQuery n caches).snd := by
  have strong := standalone_valid_header_strong_robinson_query_models n caches.fst models.1
  have someCount := standalone_valid_header_strong_some_cached_query_models n caches.snd models.2
  constructor
  · change (standaloneValidHeaderStrongSomeCachedQuery n caches.snd).fst.map
        (fun value => (standaloneValidHeaderStrongRobinsonQuery n caches.fst).fst - value) = _
    rw [someCount.1, Option.map_some, strong.1]
    rfl
  · exact ⟨strong.2, someCount.2⟩

theorem standalone_valid_header_no_strong_positive_literal (n : Nat) (positive : 0 < n)
    (caches : StandaloneValidHeaderNoStrongCaches) (models : StandaloneValidHeaderNoStrongModels caches) :
    (standaloneValidHeaderNoStrongQuery n caches).fst = some (OeisStrongNoHeaderNumber n : Int) := by
  rw [(standalone_valid_header_no_strong_query_models n caches models).1,
    standaloneValidHeaderNoStrongValue, standaloneValidHeaderStrongRobinsonValue,
    standaloneValidHeaderStrongSomePublicValue, ite_eq_right (by omega), ← oeis_strong_no_signed_count]

theorem standalone_valid_header_no_strong_positive_signed_native (n : Nat) (positive : 0 < n)
    (caches : StandaloneValidHeaderNoStrongCaches) (models : StandaloneValidHeaderNoStrongModels caches) :
    (standaloneValidHeaderNoStrongQuery n caches).fst =
      some (robinsonStrongEvaluate n - (OeisStrongSomeHeaderNative n)) := by
  rw [standalone_valid_header_no_strong_positive_literal n positive caches models,
    oeis_strong_some_native_export n positive, oeis_strong_some_literal_count,
    robinson_strong_evaluate_model, oeis_strong_no_signed_count]


def StandaloneValidHeaderNoStrongRetains (before after : StandaloneValidHeaderNoStrongCaches) : Prop :=
  StandaloneValidHeaderStrongRobinsonRetains before.fst after.fst ∧
    StandaloneValidHeaderStrongFrontendExtends before.snd after.snd

theorem standalone_valid_header_no_strong_query_retains (n : Nat) (caches : StandaloneValidHeaderNoStrongCaches) :
    StandaloneValidHeaderNoStrongRetains caches (standaloneValidHeaderNoStrongQuery n caches).snd :=
  ⟨standalone_valid_header_strong_robinson_query_retains n caches.fst,
    standalone_valid_header_strong_some_cached_extends n caches.snd⟩

theorem standalone_valid_header_no_strong_query_repeat (n : Nat) (caches : StandaloneValidHeaderNoStrongCaches)
    (models : StandaloneValidHeaderNoStrongModels caches) :
    standaloneValidHeaderNoStrongQuery n (standaloneValidHeaderNoStrongQuery n caches).snd =
      standaloneValidHeaderNoStrongQuery n caches := by
  simp only [standaloneValidHeaderNoStrongQuery]
  rw [standalone_valid_header_strong_robinson_query_repeat, standalone_valid_header_strong_some_cached_repeat n caches.snd models.2]

theorem standalone_valid_header_no_strong_zero_cold :
    standaloneValidHeaderNoStrongQuery 0 (([], [], []), ([], [], [], [], [], [], [], [])) =
      (some 0, (([(0, 1)], [], []), ([((0, "some"), 1)], [], [], [], [], [], [], []))) := rfl

end ReducibleFlow.Formal

