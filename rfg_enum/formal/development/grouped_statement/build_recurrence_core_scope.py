"""Separate internal fuel laws; retain every recurrence and counting conclusion.

The author authorized cache/fuel implementation laws as verified support.
This split preserves all mathematical kernels, all terminal/fan conclusions,
all program-count equalities and all twelve original fields by reconstruction.
It additionally exposes the protected-root inverse recurrence explicitly.
"""
from pathlib import Path
import json
import hashlib
import build_implementation_boundary as source

ROOT = Path(__file__).resolve().parent
KEEP = ('normalForm', 'someComponents', 'everyComponents', 'moments',
        'labeledElections', 'massRecurrence', 'gamma', 'determinant',
        'someProducer', 'everyProducer')
EXPOSE = {
    'massKernel': ('GroupedMassEvaluation', 'GroupedMassEvaluationSpecification', 'kernel', 'massEvaluation.kernel'),
    'massCount': ('GroupedMassEvaluation', 'GroupedMassEvaluationSpecification', 'count', 'massEvaluation.count'),
    'massUnit': ('GroupedMassEvaluation', 'GroupedMassEvaluationSpecification', 'unit', 'massEvaluation.unit'),
    'terminalStructure': ('ClosedFanEvaluation', 'ClosedFanSpecification', 'structureAndCount', 'twoProtectedRoots.terminal.structureAndCount'),
    'terminalFans': ('ClosedFanEvaluation', 'ClosedFanSpecification', 'fan', 'twoProtectedRoots.terminal.fan'),
    'terminalCount': ('ClosedFanEvaluation', 'ClosedFanSpecification', 'total', 'twoProtectedRoots.terminal.total'),
    'twoCount': ('ClosedTwoHeaderMass', 'ClosedTwoHeaderSpecification', 'count', 'twoProtectedRoots.count'),
    'twoAllLabels': ('ClosedTwoHeaderMass', 'ClosedTwoHeaderSpecification', 'allLabels', 'twoProtectedRoots.allLabels'),
    'twoSecondMoment': ('ClosedTwoHeaderMass', 'ClosedTwoHeaderSpecification', 'secondMoment', 'twoProtectedRoots.secondMoment'),
}
FUEL = {
    'massFuel': ('GroupedMassEvaluation', 'GroupedMassEvaluationSpecification', 'fuel', 'massEvaluation.fuel'),
    'massNonnegative': ('GroupedMassEvaluation', 'GroupedMassEvaluationSpecification', 'nonnegative', 'massEvaluation.nonnegative'),
    'terminalFuel': ('ClosedFanEvaluation', 'ClosedFanSpecification', 'fuel', 'twoProtectedRoots.terminal.fuel'),
    'protectedRootOnly': ('ClosedTwoHeaderMass', 'ClosedTwoHeaderSpecification', 'protectedRootOnly', 'twoProtectedRoots.protectedRootOnly'),
    'twoFuel': ('ClosedTwoHeaderMass', 'ClosedTwoHeaderSpecification', 'fuel', 'twoProtectedRoots.fuel'),
    'twoNonnegative': ('ClosedTwoHeaderMass', 'ClosedTwoHeaderSpecification', 'nonnegative', 'twoProtectedRoots.nonnegative'),
}


def field(name, row):
    module, structure, old, _ = row
    return source.fields(module, structure)[old].replace('  ' + old + ' :', '  ' + name + ' :', 1)


def render():
    old = source.fields('AuthorScopeModels', 'RecurrenceElectionSpecification')
    assert set(old) == set(KEEP) | {'massEvaluation', 'twoProtectedRoots'}
    header = ('module\npublic import AuthorScopePackages\npublic import ProtectedPackages\n\n'
        '@[expose] public section\nnamespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal\n\n')
    model = header + (
        '/-- Mathematical kernels, strict contraction, terminal combinatorics,\n'
        'and every original program-count conclusion; no fuel bookkeeping. -/\n'
        'structure RecurrenceCoreSpecification : Prop where\n' +
        ''.join(old[name] for name in KEEP) +
        ''.join(field(name, row) for name, row in EXPOSE.items()) +
        '  twoRootRecurrence : ProtectedSpecification\n\n'
        '/-- Only internal fuel/boundary laws separated under the explicit\n'
        'implementation-law authorization. All six remain proved. -/\n'
        'structure RecurrenceFuelLaws : Prop where\n' +
        ''.join(field(name, row) for name, row in FUEL.items()) +
        '\nend ReducibleFlow.Statement\n')
    proof = header.replace('public import AuthorScopePackages\npublic import ProtectedPackages',
        'public import RecurrenceCoreModels')
    proof += ('theorem recurrence_core_scope_iff : RecurrenceElectionSpecification ↔\n'
        '    RecurrenceCoreSpecification ∧ RecurrenceFuelLaws := by\n'
        '  constructor\n  · intro h\n    constructor\n    · exact {\n' +
        ''.join('        ' + name + ' := h.' + name + '\n' for name in KEEP) +
        ''.join('        ' + name + ' := h.' + row[3] + '\n' for name, row in EXPOSE.items()) +
        '        twoRootRecurrence := protected_package\n      }\n    · exact {\n' +
        ''.join('        ' + name + ' := h.' + row[3] + '\n' for name, row in FUEL.items()) +
        '      }\n  · rintro ⟨p, s⟩\n    exact {\n' +
        ''.join('      ' + name + ' := p.' + name + '\n' for name in KEEP) +
        '      massEvaluation := ⟨p.massKernel, s.massFuel, p.massCount, s.massNonnegative, p.massUnit⟩\n'
        '      twoProtectedRoots := {\n'
        '        terminal := ⟨p.terminalStructure, p.terminalFans, s.terminalFuel, p.terminalCount⟩\n'
        '        protectedRootOnly := s.protectedRootOnly\n'
        '        fuel := s.twoFuel\n        count := p.twoCount\n'
        '        allLabels := p.twoAllLabels\n        nonnegative := s.twoNonnegative\n'
        '        secondMoment := p.twoSecondMoment\n      }\n    }\n\n'
        'theorem recurrence_core_package : RecurrenceCoreSpecification :=\n'
        '  (recurrence_core_scope_iff.mp recurrence_election_package).1\n\n'
        'theorem recurrence_fuel_laws : RecurrenceFuelLaws :=\n'
        '  (recurrence_core_scope_iff.mp recurrence_election_package).2\n\n'
        'end ReducibleFlow.Statement\n')
    return {'RecurrenceCoreModels.lean': model, 'RecurrenceCorePackages.lean': proof}


if __name__ == '__main__':
    outputs = render()
    for name, text in outputs.items():
        (ROOT / name).write_bytes(text.encode())
    report = dict(unchanged_top_level_fields=list(KEEP),
        mathematical_fields_retained={name: row[3] for name, row in EXPOSE.items()},
        additional_principal_mathematical_recurrence='ProtectedSpecification',
        implementation_fields_separated={name: row[3] for name, row in FUEL.items()},
        original_field_reconstruction_proved=False,
        outputs={name: hashlib.sha256(text.encode()).hexdigest() for name, text in outputs.items()})
    (ROOT / 'RECURRENCE_CORE_SCOPE_BUILD.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
    print(json.dumps(report, indent=2))
