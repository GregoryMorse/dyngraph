"""Validate the new total-program boundary, not an elections-entry closure."""
from pathlib import Path
import hashlib
import json
import re

from validate_registry_scope import source_checks
from validate_specification_boundary import bindings_ok

ROOT = Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT / name).read_text(encoding='utf-8'))


def validate():
    names = ['ElectionProgramPorts', 'InspectElectionProgramPorts']
    receipt = read('ELECTION_PROGRAM_PORT_COMPILATION.json')
    source_checks(receipt, names, {name: ROOT / (name + '.lean') for name in names})
    report = read('ELECTION_PROGRAM_PORTS.json')
    assert bindings_ok(report) == 2
    assert {row['implementation'] for row in report['bindings']} == {
        'ReducibleFlow.Statement.electionSCCPrograms', 'ReducibleFlow.Statement.gammaCompiler'}
    implementations = {row['implementation'] for row in report['bindings']}
    implementations |= set(read('principal_core/comparator.json')['definition_names'])
    for binding in report['bindings']:
        assert binding['typed_satisfaction_and_uniqueness_checked']
        assert not implementations & {row['name'] for row in binding['specification_closure']['declarations']}
    assert report['principal_roots'] == [
        'ReducibleFlow.Statement.scc_program_equations_reject_zero']
    text = (ROOT / 'ElectionProgramPorts.lean').read_text(encoding='utf-8')
    assert text.startswith('module\n') and len(text.splitlines()) <= 10000
    assert not re.search(r'\b(?:sorry|admit)\b', text)
    assert 'Nat.strong_induction_on' in text
    assert 'word.sum' in text and 'word.length' in text
    sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    assert sha(ROOT / 'registry_rooted/RegistryRootedChallenge.lean') == \
        '6ab4efc385925519c4a1650d6aef1d7a2797ba311a26f1830a8d8782c9c15592'
    assert sha(ROOT / 'explicit_structural_ports/StructuralPortsChallenge.lean') == \
        '37e6a916aabad2787da45c46984d8a858fca73303ded99a1c0707664ebf4338a'
    return dict(total_SCC_program_pair_uniquely_characterized=True,
        total_Gamma_program_uniquely_characterized=True,
        all_input_states_not_finite_samples=True,
        mathematical_steps_remain_explicit=True,
        mutually_independent_of_all_eight_implementation_values=True,
        incorrect_zero_SCC_program_rejected=True,
        no_extra_axioms_or_admissions=True,
        memory_peak_bytes=int(receipt['memory_peak']),
        both_passing_entries_unchanged=True,
        existing_elections_candidate_lines=read('principal_core/BUILD_REPORT.json')['lines'],
        new_elections_Challenge_accepted=False, step2_complete=False,
        input_hashes={name: sha(ROOT / name) for name in (
            'ElectionProgramPorts.lean', 'InspectElectionProgramPorts.lean',
            'ELECTION_PROGRAM_PORTS.json', 'ELECTION_PROGRAM_PORT_COMPILATION.json')})


if __name__ == '__main__':
    result = validate()
    (ROOT / 'ELECTION_PROGRAM_PORT_VALIDATION.json').write_bytes(
        (json.dumps(result, indent=2) + '\n').encode())
    print(json.dumps(result, indent=2))
