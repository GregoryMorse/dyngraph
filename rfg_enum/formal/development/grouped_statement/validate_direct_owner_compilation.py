"""Validate literal ownership compile/axiom evidence, not release eligibility."""
from pathlib import Path
import argparse
import hashlib
import json
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('directory', type=Path)
parser.add_argument('--output', type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent
directory = args.directory.resolve()
report = json.loads((directory/'COMPILATION.json').read_text(encoding='utf-8'))
audit = json.loads((directory/'STATEMENT_DEPENDENCIES.json').read_text(encoding='utf-8'))
build = json.loads((directory/'BUILD_REPORT.json').read_text(encoding='utf-8'))
modules = ['NetworkOwnerModels', 'NetworkOwnerPackages', 'NetworkOwnerReturnPackages',
    'BlockTreeModels', 'BlockTreePackages', 'DirectOwnerSolutionRoot', 'InspectDirectOwner']
assert report['success'] is True and report['modules'] == modules
assert 'Lean (version 4.35.0-rc3,' in report['toolchain']
assert len(report['checks']) == len(modules)
for module, row in zip(modules, report['checks'], strict=True):
    assert row['module'] == module and row['exit_code'] == 0
    source = root/(module+'.lean')
    assert row['sha256'] == hashlib.sha256(source.read_bytes()).hexdigest()
    text = source.read_text(encoding='utf-8')
    assert text.startswith('module\n') and len(text.splitlines()) <= 10000
limits = report['limits']
assert 0 < int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max'] == '0' and 0 < int(limits['pids.max']) <= 64
assert 0 < int(report['memory_peak']) <= int(limits['memory.max'])
expected = set(re.findall(r'(?m)^\s+(ReducibleFlow\.[\w.]+),?\s*$',
    (root/'InspectDirectOwner.lean').read_text(encoding='utf-8')))
assert 'ReducibleFlow.Statement.direct_finite_algebra_unpointed_counting_package' in expected
assert audit['whole_paper_complete'] is False and audit['permitted_axioms_only'] is True
assert set(audit['roots']) == expected
assert {row['name'] for row in audit['root_axioms']} == expected
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
assert all(set(row['axioms']) <= allowed for row in audit['root_axioms'])
printed = (directory/'AXIOMS.txt').read_text(encoding='utf-8')
match = re.search(r"'ReducibleFlow.Statement.network_owner_weight_physical' depends on axioms: \[([^]]*)\]", printed)
assert match and {item.strip() for item in match[1].split(',')} <= allowed
assert 'Statement/data closure and full proof-axiom audit passed.' in printed
assert 'sorryAx' not in printed and 'Lean.ofReduceBool' not in printed
assert build['unconstrained_computational_definition_holes'] == 0
for relative, digest in build['inputs'].items():
    path = root/relative
    if not path.is_file():
        path = root.parent.parent/relative
    assert path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == digest, relative
assert (build['lines'], build['bytes']) == (2721, 121849)
assert build['sha256'] == 'fb4723ffeaa2bd6d7f50b66022ce06b16a352e98125a17ae882ccda936c9a64e'
result = dict(success=True, kind='source_bound_compilation_and_axiom_audit',
    all_slot_actions_and_whole_family_gates_physical_correctness_compiled=True,
    complete_R_phase_histogram_equivalence_compiled=True,
    full_unpointed_substitution_compiled=True,
    whole_paper_complete=False, independent_Challenge_compared=False,
    nanoda_replayed=False, clean_release_build=False, size_compliant=False,
    independent_lines=build['lines'], independent_bytes=build['bytes'],
    reduction_from_previous_full_unpointed_lines=11,
    modules=len(modules), memory_peak=int(report['memory_peak']))
text = json.dumps(result, indent=2)+'\n'
if args.output:
    args.output.write_text(text, encoding='utf-8')
print(text, end='')
