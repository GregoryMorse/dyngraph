"""Complete recurrence contracts for the independent series-program ports."""

SERIES_PROGRAMS = {
    'sShift': ('SeriesShiftOutput', 'series_shift_output', '''∀ f n, candidate f n = Nat.casesOn n 0 f'''),
    'sPower': ('SeriesPowerOutput', 'series_power_output', '''∀ f, candidate f = Nat.rec sOne (fun _ previous => sProduct previous f)'''),
    'sExp': ('SeriesExpOutput', 'series_exp_output', '''∀ f, candidate f 0 = 1 ∧ ∀ n, candidate f (n+1) =
    mkRat 1 (n+1) * ((List.finRange (n+1)).map (fun i =>
      (i.val+1 : Nat)*f (i.val+1)*candidate f (n-i.val))).sum'''),
    'sQuotient': ('SeriesQuotientOutput', 'series_quotient_output', '''∀ den num, candidate den num 0 = num 0 ∧ ∀ n, candidate den num (n+1) =
    num (n+1)-((List.finRange (n+1)).map (fun i => den (i.val+1)*candidate den num (n-i.val))).sum'''),
    'sLog': ('SeriesLogOutput', 'series_log_output', '''∀ content, candidate content 0 = 0 ∧ ∀ n, candidate content (n+1) =
    content (n+1)-mkRat 1 (n+1)*((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*candidate content (i.val+1)*content (n-i.val))).sum'''),
}

# The native modules choose the semiring-derived zero for these rational
# sums. Make that argument explicit in both sides of the independent contract.
for _name, (_predicate, _prefix, _condition) in list(SERIES_PROGRAMS.items()):
    if '.sum' not in _condition:
        continue
    _finish = _condition.index('.sum')
    _depth = 0
    for _start in range(_finish-1, -1, -1):
        if _condition[_start] == ')':
            _depth += 1
        elif _condition[_start] == '(':
            _depth -= 1
            if _depth == 0:
                break
    assert _depth == 0
    _condition = _condition[:_start] + \
        '(@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ' + \
        _condition[_start:_finish] + ')' + _condition[_finish+4:]
    SERIES_PROGRAMS[_name] = (_predicate, _prefix, _condition)


def series_contract():
    return 'theorem series_programs :\n  ' + ' ∧\n  '.join(
        '(' + condition.replace('candidate', name) + ')'
        for name, (_, _, condition) in SERIES_PROGRAMS.items())


def series_native():
    text = ''
    for name, (predicate, _, condition) in SERIES_PROGRAMS.items():
        arity = 'RationalSeries → RationalSeries → RationalSeries' if name == 'sQuotient' else \
                'RationalSeries → Nat → RationalSeries' if name == 'sPower' else \
                'RationalSeries → RationalSeries'
        text += f'def {predicate} (candidate : {arity}) : Prop :=\n  {condition}\n\n'
    text += '''theorem series_shift_output_native : SeriesShiftOutput sShift := by
  intro f n
  cases n <;> rfl

theorem series_shift_output_unique (candidate : RationalSeries → RationalSeries)
    (specified : SeriesShiftOutput candidate) : candidate = sShift := by
  funext f n
  exact (specified f n).trans (series_shift_output_native f n).symm

theorem series_power_output_native : SeriesPowerOutput sPower := by
  intro f
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    change sProduct (sPower f n) f = sProduct (Nat.rec sOne (fun _ previous => sProduct previous f) n) f
    rw [ih]

theorem series_power_output_unique (candidate : RationalSeries → Nat → RationalSeries)
    (specified : SeriesPowerOutput candidate) : candidate = sPower := by
  funext f
  exact (specified f).trans (series_power_output_native f).symm

theorem series_exp_output_native : SeriesExpOutput sExp := by
  intro f
  refine ⟨?_, ?_⟩
  · rw [sExp]
  · intro n
    rw [sExp]

theorem series_exp_output_unique (candidate : RationalSeries → RationalSeries)
    (specified : SeriesExpOutput candidate) : candidate = sExp := by
  funext f n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact (specified f).1.trans (series_exp_output_native f).1.symm
    | succ n =>
      rw [(specified f).2 n, (series_exp_output_native f).2 n]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (n-i.val) (by omega)]

theorem series_quotient_output_native : SeriesQuotientOutput sQuotient := by
  intro den num
  refine ⟨?_, ?_⟩
  · rw [sQuotient]
  · intro n
    rw [sQuotient]

theorem series_quotient_output_unique (candidate : RationalSeries → RationalSeries → RationalSeries)
    (specified : SeriesQuotientOutput candidate) : candidate = sQuotient := by
  funext den num n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact (specified den num).1.trans (series_quotient_output_native den num).1.symm
    | succ n =>
      rw [(specified den num).2 n, (series_quotient_output_native den num).2 n]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (n-i.val) (by omega)]

theorem series_log_output_native : SeriesLogOutput sLog := by
  intro content
  refine ⟨?_, ?_⟩
  · rw [sLog]
  · intro n
    rw [sLog]

theorem series_log_output_unique (candidate : RationalSeries → RationalSeries)
    (specified : SeriesLogOutput candidate) : candidate = sLog := by
  funext content n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact (specified content).1.trans (series_log_output_native content).1.symm
    | succ n =>
      rw [(specified content).2 n, (series_log_output_native content).2 n]
      congr 1
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (i.val+1) (by have := i.isLt; omega)]

'''
    text += series_contract() + ' := ⟨series_shift_output_native, series_power_output_native,\n'
    text += '  series_exp_output_native, series_quotient_output_native, series_log_output_native⟩\n\n'
    return text
