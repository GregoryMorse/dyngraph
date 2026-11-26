"""Keep the two passing originals; build revised companion entries separately.

Normal forms are principal in the rooted companion, literal self-core counts
in the structural companion. No claim is demoted and no proof is removed.
The arithmetic-record entry carries the remaining contraction/election claims.
All three revised sources require new independent and official verification.
"""
from pathlib import Path
import hashlib
import json
import re

from build_let_elections import fields, source_parser
from measure_signature_layout import layout
from prune_proof_slot_helpers import spans

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'rebalanced_companions'
S, F = 'ReducibleFlow.Statement.', 'ReducibleFlow.Formal.'


def reflow(text):
    for _, (begin, end, value) in sorted(spans(text).items(), key=lambda row: row[1][0], reverse=True):
        text = text[:begin] + layout(value) + text[end:]
    return text


def main():
    OUT.mkdir(exist_ok=True)
    parser = source_parser()
    pool_source = (ROOT / 'family_elections/FamilyElectionChallenge.lean').read_text(encoding='utf-8')
    pool = spans(pool_source)
    contract = parser((ROOT / 'UnifiedRecurrenceModels.lean').read_text(encoding='utf-8'))
    normal = dict(fields(contract['UnifiedRecurrenceSpecification']['text'])[1])['normalForm']
    short = {name: name.removeprefix(F).removeprefix(S) for name in pool}

    def refs(text):
        tokens = set(re.findall(r'[\w.]+', text))
        return {name for name, tail in short.items() if name in tokens or tail in tokens}

    selected, pending = set(), refs(normal)
    while pending:
        name = pending.pop()
        if name in selected:
            continue
        selected.add(name)
        pending.update(refs(pool[name][2]) - selected)
    first = reflow((ROOT / 'registry_rooted/RegistryRootedChallenge.lean').read_text(encoding='utf-8'))
    existing = set(spans(first))
    native_merge = (ROOT.parent.parent / 'MergePartitions.lean').read_text(encoding='utf-8')
    merge_begin = native_merge.index('theorem merge_group_equiv ')
    merge_end = native_merge.index('\ntheorem merge_partition_old ', merge_begin)
    merge_code = native_merge[merge_begin:merge_end].strip()
    merge_code = merge_code.replace('theorem merge_group_equiv {R :',
                                    'theorem merge_group_equiv {V : Type u} {R :')
    merge_code = merge_code.replace('def mergePartition (R :',
                                    'def mergePartition {V : Type u} (R :')
    additions = [merge_code if name == F + 'mergePartition' else layout(pool[name][2].strip())
                 for name in pool if name in selected - existing]
    assert all(name.startswith(F) for name in selected - existing)
    first = first.replace('end ReducibleFlow.Formal\n',
        '\n\n'.join(additions) + '\n\nend ReducibleFlow.Formal\n', 1)
    normal_spec = ('structure RootedNormalFormSpecification : Prop where\n' +
                   '  normalForm : ' + normal + '\n')
    first = first.replace('end ReducibleFlow.Statement\n', normal_spec +
        '\ntheorem rooted_normal_form_package : RootedNormalFormSpecification := by sorry\n\n'
        'end ReducibleFlow.Statement\n', 1)
    (OUT / 'RebalancedRootedChallenge.lean').write_bytes(first.encode())
    second = reflow((ROOT / 'explicit_structural_ports/StructuralPortsChallenge.lean').read_text(encoding='utf-8'))
    models = parser((ROOT / 'SelfcoreFamilyModels.lean').read_text(encoding='utf-8'))
    additions = []
    for name, declaration in models.items():
        value = declaration['text'].strip()
        if name == 'selfcoreCount':
            value = 'def selfcoreCount (n : Nat) : Nat := by sorry'
        additions.append(layout(value))
    second = second.replace('end ReducibleFlow.Statement\n', '\n\n'.join(additions) +
        '\n\ntheorem selfcore_family_package : SelfcoreFamilySpecification := by sorry\n\n'
        'end ReducibleFlow.Statement\n', 1)
    # User confirmed standard `sorry` placeholders in UNTRUSTED Challenge
    # statements on 2026-11-07. These are not Solution proofs. The complete
    # native flat-strong implementation, count theorem and uniqueness proof
    # already pass Lean and the typed permitted-axiom audit; no native_decide
    # or proof admission is added. Both new targets are mandatory below.
    flat_models = parser((ROOT / 'FlatStrongFamilyModels.lean').read_text(encoding='utf-8'))
    flat = layout(flat_models['FlatStrongNumberOutput']['text'].strip())
    flat += '\n\ndef flatStrongNumber (n : Nat) : Nat := by sorry\n\n'
    flat += 'theorem flat_strong_family_package : FlatStrongNumberOutput flatStrongNumber := by sorry\n\n'
    second = second.replace('end ReducibleFlow.Statement\n', flat + 'end ReducibleFlow.Statement\n', 1)
    (OUT / 'RebalancedStructureChallenge.lean').write_bytes(second.encode())
    native = ('module\npublic import RootedEnumerationSolutionRoot\n'
        'public import StructuralDataPackages\npublic import SelfcoreFamilyPackages\n\n'
        '@[expose] public section\nnamespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal\n\n' +
        normal_spec + '\ntheorem rooted_normal_form_package : RootedNormalFormSpecification := by\n'
        '  constructor\n  intro n E loopless connected\n'
        '  exact unpointed_contraction_theorem (finListing n) E loopless connected\n\n'
        '#print axioms rooted_normal_form_package\nend ReducibleFlow.Statement\n')
    (OUT / 'RebalancedCompanionPackages.lean').write_bytes(native.encode())
    for subject, old_path, extra_theorems, extra_values in [
        ('Rooted', 'registry_rooted/comparator.json', [S + 'rooted_normal_form_package'], []),
        ('Structure', 'explicit_structural_ports/comparator.json',
            [S + 'selfcore_family_package', S + 'flat_strong_family_package'],
            [S + 'selfcoreCount', S + 'flatStrongNumber'])]:
        config = json.loads((ROOT / old_path).read_text())
        config.update(challenge_module='Rebalanced' + subject + 'Challenge',
                      solution_module='Rebalanced' + subject + 'Solution')
        config['theorem_names'] += extra_theorems
        config['definition_names'] += extra_values
        (OUT / (subject.lower() + '-comparator.json')).write_bytes((json.dumps(config, indent=2) + '\n').encode())
        (OUT / ('Rebalanced' + subject + 'Solution.lean')).write_bytes(
            b'module\npublic import RebalancedCompanionPackages\n' +
            (b'public import FlatStrongFamilyPackages\n' if subject == 'Structure' else b''))
    report = dict(prototype=True, originals_unchanged=True, moved_without_demotion=['normalForm', 'selfcore'],
                  native_pass=False, official_pass=False, sources={})
    for name, text in [('RebalancedRootedChallenge', first), ('RebalancedStructureChallenge', second)]:
        report['sources'][name] = dict(lines=len(text.splitlines()), bytes=len(text.encode()),
            sha256=hashlib.sha256(text.encode()).hexdigest(),
            within_caps=len(text.splitlines()) <= 1000 and len(text.encode()) <= 102400)
    (OUT / 'BUILD_REPORT.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
    print(json.dumps(report['sources'], indent=2))


if __name__ == '__main__':
    main()
