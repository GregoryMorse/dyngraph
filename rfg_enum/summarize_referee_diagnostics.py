"""Index exact-source candidate compiler receipts without upgrading their scope."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent/'formal/development/referee_revision'


def diagnostic_index():
    receipts = {}
    for path in sorted((ROOT/'evidence').glob('CANDIDATE_COMPILER_REPORT*.json')):
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        data = json.loads(path.read_text())
        assert data['diagnostic_only'] is True and data['clean_build'] is False
        assert data['official_Comparator_or_NanoDa_pass'] is False
        for row in data['commands']:
            proof_ok = row.get('admission_free_solution',False)
            if not row['module'].endswith('Solution'):
                proof_ok = True
            elif 'admission_free_solution' not in row and row['module']=='RefereeRootedSolution':
                # The first receipt predates this Boolean field; preserve it
                # unchanged and inspect its five explicit axiom printouts.
                axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",row['output'])
                expected = {'rooted_identities','rooted_labeled_counts','rooted_exit_counts',
                    'rooted_unlabeled_counts','rooted_normal_form'}
                proof_ok = {name.rsplit('.',1)[-1] for name,_ in axioms} == expected and all(
                    {item.strip() for item in values.split(',')} <=
                    {'propext','Classical.choice','Quot.sound'} for _,values in axioms)
            if row['exit_code'] == 0 and proof_ok:
                receipts[row['module'],row['source_sha256']] = dict(
                    report=path.relative_to(ROOT).as_posix(),report_sha256=digest,
                    seconds=row['seconds'],compiler=data['compiler'],limits=data['limits'])
    rows = []
    for subject in ('Rooted','Arithmetic','Structure'):
        for role in ('Challenge','Solution'):
            module = 'Referee'+subject+role
            path = ROOT/(module+'.lean')
            source = path.read_bytes()
            digest = hashlib.sha256(source).hexdigest()
            rows.append(dict(module=module,source_sha256=digest,lines=len(source.splitlines()),
                bytes=len(source),receipt=receipts.get((module,digest)),
                current_source_has_historical_diagnostic=(module,digest) in receipts))
    return dict(all_six_exact_source_compiler_diagnostics_pass=all(
            row['current_source_has_historical_diagnostic'] for row in rows),rows=rows,
        all_Challenge_caps_pass=all(row['lines']<=1000 and row['bytes']<=102400
            for row in rows if row['module'].endswith('Challenge')),
        official_Comparator_or_NanoDa_pass=False,fresh_layout_build=False,
        selfcore_explicit_construction_complete=False,registry_ready=False,
        scope='Compiler diagnostics using cached proof dependencies only. This is neither a full type/data-port audit nor an official registry comparison or a clean build.')


def main():
    report = diagnostic_index()
    (ROOT/'CANDIDATE_DIAGNOSTIC_INDEX.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({key:value for key,value in report.items() if key!='rows'},indent=2))


if __name__ == '__main__':
    main()
