"""Source-bound packaging gate, distinct from fresh CI and kernel checking."""
from pathlib import Path
import argparse
import json
import sys
import tomllib

from prepare_linked_release import ROOT, GS, read, sha, row_mapping, source_layout, profiles


def validate(coverage=None, release=None):
    from validate_rebalanced_official import validate as official_validation
    official = official_validation()
    assert official['all_three_official_interfaces_pass']
    coverage = read(ROOT/'INTERFACE_COVERAGE.json') if coverage is None else coverage
    release = read(ROOT/'palomar/LINKED_RELEASE.json') if release is None else release
    inventory = read(ROOT/'evidence/STATEMENT_INVENTORY.json')
    proofs = read(ROOT/'evidence/proof_map.json')
    expected = row_mapping()
    assert coverage['schema_version'] == 2 and coverage['whole_paper_interface_complete']
    assert coverage['baseline_inventory_sha256'] == sha(ROOT/'evidence/STATEMENT_INVENTORY.json')
    assert coverage['preserved_proof_map_sha256'] == sha(ROOT/'evidence/proof_map.json')
    assert coverage['entries'] == release['entries'] == profiles()
    rows = coverage['rows']
    assert len(rows) == len(inventory) == len(proofs) == len(expected) == 74
    assert len({row['id'] for row in rows}) == 74
    indexed = {row['id']: row for row in inventory}
    for row in rows:
        identifier = row['id']
        assert identifier in expected and indexed[identifier]['status'] == proofs[identifier]['status'] == 'closed'
        assert row['original_statement_sha256'] == indexed[identifier]['statement_sha256']
        assert row['preserved_proof_roots'] == proofs[identifier]['lean_theorems'] and row['preserved_proof_roots']
        assert all(row.get(key) == value for key, value in expected[identifier].items()), identifier
        if row['role'] == 'principal':
            config = read(ROOT/release['entries'][row['entry']]['comparator'])
            selected = set(config['theorem_names']) | set(config['definition_names'])
            assert set(row['compared_declarations']) <= selected, identifier
    assert coverage['principal_rows'] == sum(row['role'] == 'principal' for row in rows)
    assert coverage['supporting_rows'] == sum(row['role'] == 'verified_support' for row in rows)
    assert coverage['final_scope_source_sha256'] == sha(GS/'FinalPublicationScope.lean')
    assert coverage['final_scope_audit_sha256'] == sha(GS/'rebalanced_companions/evidence/FINAL_PUBLICATION_SCOPE.json')
    selected, groups, external = source_layout()
    actual = {name: dict(path=path.relative_to(ROOT).as_posix(), sha256=sha(path))
              for name, path in sorted(selected.items())}
    assert release['source_closure'] == actual and release['external_imports'] == external
    assert release['lakefile_sha256'] == sha(ROOT/'lakefile.toml')
    lake = tomllib.loads((ROOT/'lakefile.toml').read_text(encoding='utf-8'))
    configured = {library['srcDir']: set(library['roots']) for library in lake['lean_lib'] if 'srcDir' in library}
    assert all(configured.get(folder) == set(modules) for folder, modules in groups.items())
    dependency = next(item for item in lake['require'] if item['name'] == 'mathlib')
    assert dependency['rev'] == release['mathlib_commit'] == 'c55e6e786f49471c72fbddbec5415808896aec1e'
    assert release['dependency_lock_sha256'] == sha(ROOT/'lake-manifest.json')
    lock = read(ROOT/'lake-manifest.json')
    assert len(lock['packages']) == len({entry['name'] for entry in lock['packages']}) == 9
    assert all(entry['type'] == 'git' and len(entry['rev']) == 40 for entry in lock['packages'])
    assert next(entry for entry in lock['packages'] if entry['name'] == 'mathlib')['rev'] == dependency['rev']
    config_audit = read(ROOT/'palomar/LAKE_CONFIGURATION_REPORT.json')
    assert config_audit['success'] and config_audit['canonical_Lake_configuration_load_pass']
    assert all(sha(ROOT/name) == value for name,value in config_audit['inputs'].items())
    assert {entry['name']:entry['rev'] for entry in lock['packages']} == config_audit['dependency_revisions']
    for subject, entry in release['entries'].items():
        assert entry['lines'] <= 1000 and entry['bytes'] <= 102400
        assert sha(ROOT/entry['metadata']) == entry['metadata_sha256'], subject
    return dict(whole_paper_interface_complete=True, original_obligations=74,
        principal_rows=coverage['principal_rows'], author_approved_supporting_rows=coverage['supporting_rows'],
        principal_families=14, extra_selfcore_family_principal=True,
        all_three_source_bound_Comparator_Lean_NanoDa_pass=True,
        release_source_layout_complete=True, source_closure_modules=len(selected),
        source_directory_libraries=len(groups),
        canonical_Lake_configuration_load_pass=True,
        clean_Lake_build_pass=False, public_CI_pass=False, submission_performed=False,
        warning='Local interface/profile validation is not a fresh checkout build, public CI pass or registry acceptance.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = validate()
    if args.output:
        args.output.write_bytes((json.dumps(result, indent=2)+'\n').encode())
    print(json.dumps(result, indent=2))
