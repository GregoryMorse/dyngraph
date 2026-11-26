module
public import StandaloneValidHeaderRobinsonHistories

@[expose] public section

/-! Literal THREE unbounded helper caches and the actual Strong row:
pooled-lambda runs BEFORE the recursive Strong child, on live state. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderStrongRobinsonMemo := StandaloneValidHeaderScalarMemo Nat
abbrev StandaloneValidHeaderStrongRobinsonCaches :=
  StandaloneValidHeaderStrongRobinsonMemo × StandaloneValidHeaderItildaMemo × StandaloneValidHeaderLambdaMemo

noncomputable def standaloneValidHeaderStrongRobinsonValue (n : Nat) : Int := (StrongSimpleNumber n : Int)

def StandaloneValidHeaderStrongRobinsonModels (caches : StandaloneValidHeaderStrongRobinsonCaches) : Prop :=
  StandaloneValidHeaderScalarModels standaloneValidHeaderStrongRobinsonValue caches.fst ∧
    StandaloneValidHeaderItildaModels caches.snd.fst ∧ StandaloneValidHeaderLambdaModels caches.snd.snd

def StandaloneValidHeaderStrongRobinsonRetains (before after : StandaloneValidHeaderStrongRobinsonCaches) : Prop :=
  StandaloneValidHeaderScalarRetains before.fst after.fst ∧
    StandaloneValidHeaderScalarRetains before.snd.fst after.snd.fst ∧
      StandaloneValidHeaderScalarRetains before.snd.snd after.snd.snd

theorem standalone_valid_header_strong_robinson_empty_models :
    StandaloneValidHeaderStrongRobinsonModels ([], [], []) :=
  ⟨standalone_valid_header_scalar_empty_models _, standalone_valid_header_scalar_empty_models _,
    standalone_valid_header_scalar_empty_models _⟩

theorem standalone_valid_header_strong_robinson_retains_refl (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    StandaloneValidHeaderStrongRobinsonRetains caches caches :=
  ⟨standalone_valid_header_scalar_retains_refl _, standalone_valid_header_scalar_retains_refl _,
    standalone_valid_header_scalar_retains_refl _⟩

theorem standalone_valid_header_strong_robinson_retains_trans (before middle after : StandaloneValidHeaderStrongRobinsonCaches)
    (first : StandaloneValidHeaderStrongRobinsonRetains before middle) (later : StandaloneValidHeaderStrongRobinsonRetains middle after) :
    StandaloneValidHeaderStrongRobinsonRetains before after :=
  ⟨standalone_valid_header_scalar_retains_trans _ _ _ first.1 later.1,
    standalone_valid_header_scalar_retains_trans _ _ _ first.2.1 later.2.1,
    standalone_valid_header_scalar_retains_trans _ _ _ first.2.2 later.2.2⟩

def standaloneValidHeaderStrongRobinsonRow (n : Nat)
    (child : Nat → StandaloneValidHeaderStrongRobinsonCaches → Int × StandaloneValidHeaderStrongRobinsonCaches)
    (j : Nat) (caches : StandaloneValidHeaderStrongRobinsonCaches) : Int × StandaloneValidHeaderStrongRobinsonCaches :=
  let lam := standaloneValidHeaderLambdaQuery j (n - j) caches.snd.snd
  let strong := child j (caches.fst, caches.snd.fst, lam.snd)
  ((Binomial (n - 1) (j - 1) : Int) * lam.fst * strong.fst, strong.snd)

theorem standalone_valid_header_strong_robinson_row_models (n j : Nat) (positive : 0 < j) (proper : j < n)
    (child : Nat → StandaloneValidHeaderStrongRobinsonCaches → Int × StandaloneValidHeaderStrongRobinsonCaches)
    (callback : ∀ k, 0 < k → k < n → ∀ state, StandaloneValidHeaderStrongRobinsonModels state →
      (child k state).fst = standaloneValidHeaderStrongRobinsonValue k ∧ StandaloneValidHeaderStrongRobinsonModels (child k state).snd)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (models : StandaloneValidHeaderStrongRobinsonModels caches) :
    (standaloneValidHeaderStrongRobinsonRow n child j caches).fst =
        (Binomial (n - 1) (j - 1) : Int) * (GeneralPooledCfgNumber j (n - j) : Int) * (StrongSimpleNumber j : Int) ∧
      StandaloneValidHeaderStrongRobinsonModels (standaloneValidHeaderStrongRobinsonRow n child j caches).snd := by
  have lam := standalone_valid_header_lambda_query_models j (n - j) caches.snd.snd models.2.2
  have strong := callback j positive proper (caches.fst, caches.snd.fst, (standaloneValidHeaderLambdaQuery j (n - j) caches.snd.snd).snd)
    ⟨models.1, models.2.1, lam.2⟩
  constructor
  · change (Binomial (n - 1) (j - 1) : Int) * (standaloneValidHeaderLambdaQuery j (n - j) caches.snd.snd).fst *
        (child j _).fst = _
    rw [lam.1, strong.1]
    rfl
  · exact strong.2

theorem standalone_valid_header_strong_robinson_row_congr (n j : Nat)
    (left right : Nat → StandaloneValidHeaderStrongRobinsonCaches → Int × StandaloneValidHeaderStrongRobinsonCaches)
    (same : ∀ state, left j state = right j state) (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    standaloneValidHeaderStrongRobinsonRow n left j caches = standaloneValidHeaderStrongRobinsonRow n right j caches := by
  simp only [standaloneValidHeaderStrongRobinsonRow, same]

theorem standalone_valid_header_strong_robinson_row_retains (n j : Nat)
    (child : Nat → StandaloneValidHeaderStrongRobinsonCaches → Int × StandaloneValidHeaderStrongRobinsonCaches)
    (keeps : ∀ state, StandaloneValidHeaderStrongRobinsonRetains state (child j state).snd)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    StandaloneValidHeaderStrongRobinsonRetains caches (standaloneValidHeaderStrongRobinsonRow n child j caches).snd := by
  have lam := standalone_valid_header_lambda_query_retains j (n - j) caches.snd.snd
  exact standalone_valid_header_strong_robinson_retains_trans caches
    (caches.fst, caches.snd.fst, (standaloneValidHeaderLambdaQuery j (n - j) caches.snd.snd).snd) _
    ⟨standalone_valid_header_scalar_retains_refl _, standalone_valid_header_scalar_retains_refl _, lam⟩ (keeps _)

theorem standalone_valid_header_strong_robinson_row_sum (n : Nat) :
    ((List.range' 1 (n - 1)).map (fun j => (Binomial (n - 1) (j - 1) : Int) *
      (GeneralPooledCfgNumber j (n - j) : Int) * (StrongSimpleNumber j : Int))).sum =
      IntPrefixSum (n - 1) (fun m => (Binomial (n - 1) m : Int) *
        ((GeneralPooledCfgNumber (m + 1) (n - (m + 1)) : Int) * (StrongSimpleNumber (m + 1) : Int))) := by
  rw [List.range'_eq_map_range, List.map_map, standalone_cfg_prefix_as_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_def, Nat.add_comm 1, Nat.add_sub_cancel, Int.mul_assoc]

end ReducibleFlow.Formal

