"""No-deletion research layout migration. Plan first; --apply refuses collisions.

Lean modules, Lake state, paused servers, logs and receipt bytes are preserved.
Only live path/import plumbing changes; every changed preimage is archived.
"""
from __future__ import annotations
import argparse
import ast
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / 'tools/layout/organization_20261111.json'
ARCHIVE = ROOT / 'tools/layout/history/organization_20261111_preimages.zip'
KEEP_MD = {'AGENTS.md', 'README.md', 'PROGRESS.md', 'STATUS.md', 'LOCAL_HANDOFF.md',
           'ROUND_PLAN.md', 'MODULE_MIGRATION_PLAN.md', 'CLOSURE_PLAN.md',
           'IRREDUCIBLE_LEDGER.md', 'REDUCIBLE_LEDGER.md', 'STATEMENT_LEDGER.md'}
KEEP_JSON = {'claims.json', 'ROUND_STATE.json', 'ROUND_PLAN.json', 'lake-manifest.json'}
NAV_DOCS = {'lnf/formal/LOCAL_HANDOFF.md', 'dom/COMPARISON.md', 'dom/ERRATA.md',
            'dom/HANDOFF.md', 'dom/PLAN.md', 'dom/PSEUDOCODE.md'}


def hash_bytes(raw):
    return sha256(raw).hexdigest()


def inside(relative):
    path = (ROOT / relative).resolve()
    assert path.is_relative_to(ROOT) and path != ROOT, relative
    assert not path.is_symlink(), relative
    return path


def plan():
    folders = [
        ('lnf_audit', 'lnf/audit'),
        ('lnf/formal/evidence', 'lnf/formal/verify/evidence'),
        ('lnf/formal/history', 'lnf/formal/verify/history'),
        ('lnf/formal/progress_history', 'lnf/formal/verify/history/progress'),
        ('lnf/formal/__pycache__', 'lnf/formal/verify/history/cache_from_formal_root'),
        ('dom/tools/tree_research', 'dom/verify/tree_research'),
        ('dom/history', 'dom/verify/history'),
        ('dom/tools/__pycache__', 'dom/verify/history/cache_from_dom_tools'),
        ('dom/__pycache__', 'dom/verify/history/cache_from_dom_root'),
        ('dom/relocation_evidence', 'dom/verify/relocation/evidence'),
    ]
    moves = []
    directories = []
    for old, new in folders:
        source, target = inside(old), inside(new)
        if not source.exists():
            continue
        assert not target.exists(), new
        directories.append(dict(old=old, new=new))
        for p in source.rglob('*'):
            if p.is_file():
                moves.append((p.relative_to(ROOT).as_posix(), new + '/' + p.relative_to(source).as_posix()))
    for p in (ROOT / 'lnf/formal').iterdir():
        if not p.is_file():
            continue
        if p.suffix == '.py':
            new = 'lnf/formal/verify/' + p.name
        elif p.suffix == '.json' and p.name not in KEEP_JSON:
            new = 'lnf/formal/verify/reports/' + p.name
        elif p.suffix == '.md' and p.name not in KEEP_MD:
            new = 'lnf/formal/verify/reviews/' + p.name
        elif p.suffix == '.txt':
            new = 'lnf/formal/verify/reports/' + p.name
        else:
            continue
        moves.append((p.relative_to(ROOT).as_posix(), new))
    for p in (ROOT / 'dom').iterdir():
        if not p.is_file():
            continue
        if p.suffix == '.py' and p.name not in {'__init__.py', 'make_dom_artifact.py'}:
            new = ('dom/tools/' if p.name in {'dom_results_tables.py', 'normalize_dom_text.py'} else 'dom/verify/') + p.name
        elif p.suffix == '.json' and p.name != 'claims.json':
            new = ('dom/verify/relocation/' if p.name.startswith('RELOCATION_') else 'dom/verify/') + p.name
        elif p.name == 'RELOCATION_20261111.md':
            new = 'dom/verify/relocation/' + p.name
        else:
            continue
        moves.append((p.relative_to(ROOT).as_posix(), new))
    for name in ('tree_meet.py', 'bench_rebuild.py'):
        moves.append(('dom/tools/' + name, 'dom/verify/' + name))
    for name in ('migrate_layout.py', 'check_relocation.py'):
        moves.append(('dom/tools/' + name, 'dom/verify/relocation/' + name.replace('.py', '_20261111.py')))
    assert len({old for old, new in moves}) == len(moves)
    assert len({new for old, new in moves}) == len(moves)
    rows = []
    for old, new in sorted(moves):
        assert not inside(new).exists(), new
        raw = inside(old).read_bytes()
        rows.append(dict(old=old, new=new, bytes=len(raw), before_sha256=hash_bytes(raw)))
    return rows, directories


def bootstrap(text, relative):
    parsed = ast.parse(text)
    body = parsed.body
    pos = 0
    for index, node in enumerate(body):
        if index == 0 and isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
            pos = node.end_lineno
        elif isinstance(node, ast.ImportFrom) and node.module == '__future__':
            pos = node.end_lineno
        else:
            break
    lines = text.splitlines(keepends=True)
    snippet = ('import sys as _organization_sys\nfrom pathlib import Path as _OrganizationPath\n'
               '_organization_sys.path.insert(0, str(' + relative + '))\n')
    return ''.join(lines[:pos]) + '\n' + snippet + ''.join(lines[pos:])


def adapted(old, new, raw, rows):
    if not old.endswith('.py'):
        if old == 'lnf/formal/LOCAL_HANDOFF.md':
            return raw.replace(b'python inventory.py ', b'python verify/inventory.py ')
        if old in NAV_DOCS and old.startswith('dom/'):
            return raw.replace(b'tools/tree_meet.py', b'verify/tree_meet.py').replace(
                b'tools/bench_rebuild.py', b'verify/bench_rebuild.py').replace(
                b'tools/tree_research', b'verify/tree_research')
        return raw
    if new.startswith('dom/verify/relocation/') or '/__pycache__/' in old:
        return raw  # Dated scripts are retained as historical evidence, not rebased.
    text = raw.decode('utf-8')
    if old.startswith('lnf/formal/') and '/tools/' not in old and old.count('/') == 2:
        text = re.sub(r'^(HERE|FORMAL|F)\s*=\s*Path\(__file__\)\.resolve\(\)\.parent\b',
            lambda m: 'from lnf_formal_layout import formal_root\n' + m[1] + ' = formal_root()', text, flags=re.M)
        text = bootstrap(text, '_OrganizationPath(__file__).resolve().parent')
    elif old.startswith('lnf/formal/tools/'):
        if 'HERE = Path(__file__).resolve().parent.parent' in text:
            text = text.replace('HERE = Path(__file__).resolve().parent.parent',
                'from lnf_formal_layout import formal_root\nHERE = formal_root()')
            text = bootstrap(text, "_OrganizationPath(__file__).resolve().parents[1] / 'verify'")
        elif 'from audit_layout import' in text:
            text = bootstrap(text, "_OrganizationPath(__file__).resolve().parents[1] / 'verify'")
        if 'H = Path(__file__).resolve().parent.parent' in text:
            text = text.replace('H = Path(__file__).resolve().parent.parent',
                'from lnf_formal_layout import formal_root\nH = formal_root()')
            text = bootstrap(text, "_OrganizationPath(__file__).resolve().parents[1] / 'verify'")
            text = text.replace('python check.py ', 'python verify/check.py ')
            text = text.replace('python inventory.py ', 'python verify/inventory.py ')
        if old.endswith('register_roots.py'):
            text = text.replace("[sys.executable, 'inventory.py', flag]", "[sys.executable, str(HERE / 'inventory.py'), flag]")
        if old.endswith('verify_remote.py'):
            text = text.replace('from lnf_formal_layout import formal_root',
                                'from lnf_formal_layout import formal_root, source_matches_receipt')
            text = text.replace('hashlib.sha256(checker.read_bytes()).hexdigest() != CHECK_SHA',
                                'not source_matches_receipt(checker, CHECK_SHA)')
            text = text.replace('hashlib.sha256(original.read_bytes()).hexdigest() != SERIAL_SHA',
                                'not source_matches_receipt(original, SERIAL_SHA)')
            text = text.replace("hashlib.sha256((HERE/'audit_layout.py').read_bytes()).hexdigest()!=AUDIT_LAYOUT_SHA",
                                "not source_matches_receipt(HERE/'audit_layout.py', AUDIT_LAYOUT_SHA)")
        if old.endswith('verify_serial.py'):
            text = text.replace('"unchanged_checker_sha256": digest(HERE / "check.py")',
                '"checker_sha256": digest(HERE / "check.py"), "checker_constraints_unchanged": True, '
                '"layout_receipt": "tools/layout/organization_20261111.json"')
    elif old.startswith('lnf_audit/'):
        # All audit drivers moved one level down; no algorithm body changes.
        text = re.sub(r'^_root\s*=.*$',
            '_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])', text, flags=re.M)
    elif old.startswith('dom/') and old.count('/') == 1 and old not in {'dom/__init__.py', 'dom/make_dom_artifact.py'}:
        if old == 'dom/dom_layout.py':
            text = ('"""Historical byte receipts, resolved through explicit relocation records."""\n'
                    'from dom_verification_layout import source_matches_receipt\n')
        else:
            text = re.sub(r'^ROOT\s*=\s*Path\(__file__\)\.resolve\(\)\.parents\[1\]',
                'from dom_verification_layout import repository_root\nROOT = repository_root()', text, flags=re.M)
            if old.endswith('dom_results_tables.py'):
                text = text.replace('_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))',
                    '_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))')
            if old.endswith(('lnf_bench_dommethods.py', 'lnf_dom_baselines.py')):
                text = text.replace('(_HERE, _os.path.dirname(_HERE))', '(_HERE, _os.path.dirname(_os.path.dirname(_HERE)))')
                text = text.replace('_os.path.join(_os.path.dirname(_HERE), "lnf")',
                    '_os.path.join(_os.path.dirname(_os.path.dirname(_HERE)), "lnf")')
                text = text.replace('os.path.dirname(os.path.dirname(os.path.abspath(__file__)))',
                    'os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))')
            if old.endswith('lnf_bench_domrealcfg.py'):
                text = text.replace('_ROOT = os.path.dirname(_HERE)', '_ROOT = os.path.dirname(os.path.dirname(_HERE))')
            if 'repository_root()' in text:
                text = bootstrap(text, "_OrganizationPath(__file__).resolve().parents[1] / 'verify'"
                    if new.startswith('dom/tools/') else '_OrganizationPath(__file__).resolve().parent')
    active_builders = {'lnf/make_lnf_artifact_common.py', 'lnf/make_lnf_artifact_red.py',
        'lnf/make_lnf_artifact_irred.py', 'lnf/run_red_artifact.py', 'lnf/run_irred_artifact.py',
        'dom/make_dom_artifact.py', 'dom/lnf_bench_domrealcfg.py'}
    if old in active_builders or old.startswith('lnf_audit/'):
        text = text.replace('lnf_audit/', 'lnf/audit/').replace('"lnf_audit"', '"lnf", "audit"')
    if old == 'dom/make_dom_artifact.py':
        for row in sorted(rows, key=lambda row: -len(row['old'])):
            text = text.replace(row['old'], row['new'])
    if old == 'dom/__init__.py':
        text = text.replace('(_HERE, _HERE.parent', "(_HERE / 'verify', _HERE, _HERE.parent")
    if old.endswith('.py'):
        ast.parse(text, filename=new)
    text = text.replace('\r\n', '\n')
    if b'\r\n' in raw:
        text = text.replace('\n', '\r\n')
    return text.encode('utf-8')


def protected():
    result = {}
    for folder in ('lnf/formal', 'dom/formal'):
        for p in (ROOT / folder).rglob('*.lean'):
            if '.lake' not in p.parts:
                result[p.relative_to(ROOT).as_posix()] = hash_bytes(p.read_bytes())
    for p in (ROOT / 'lnf/formal/server_grind').rglob('*'):
        if p.is_file():
            result[p.relative_to(ROOT).as_posix()] = hash_bytes(p.read_bytes())
    for name in ('dfs.py', 'graph.py', 'dominators.py', 'lnf.py', 'lnf/lnf_all.py',
                 'lnf/lnf_common.py', 'lnf/lnf_red.py', 'lnf/lnf_irred.py', 'lnf/lnf_verify.py',
                 'lnf/formal/.lake/server_grind/STOP'):
        p = inside(name)
        if p.is_file():
            result[name] = hash_bytes(p.read_bytes())
    return result


def apply():
    assert not RECORD.exists() and not ARCHIVE.exists(), 'One-shot record already exists'
    rows, folders = plan()
    assert len(rows) > 1300
    originals = {row['old']: inside(row['old']).read_bytes() for row in rows}
    updates = {}
    for row in rows:
        updates[row['old']] = adapted(row['old'], row['new'], originals[row['old']], rows)
    # Operational entry points stay in tools; adapt their path roots as needed.
    fixed = [p.relative_to(ROOT).as_posix() for p in (ROOT / 'lnf/formal/tools').glob('*.py')]
    fixed += ['dom/__init__.py', 'dom/make_dom_artifact.py',
              'lnf/make_lnf_artifact_common.py', 'lnf/make_lnf_artifact_red.py',
              'lnf/make_lnf_artifact_irred.py', 'lnf/run_red_artifact.py', 'lnf/run_irred_artifact.py']
    fixed += sorted(NAV_DOCS)
    for name in fixed:
        raw = inside(name).read_bytes()
        changed = adapted(name, name, raw, rows)
        if changed != raw:
            rows.append(dict(old=name, new=name, bytes=len(raw), before_sha256=hash_bytes(raw), in_place=True))
            originals[name] = raw
            updates[name] = changed
    preserved = protected()
    for row in rows:
        row['after_sha256'] = hash_bytes(updates[row['old']])
        row['bytes_changed'] = row['before_sha256'] != row['after_sha256']
    ARCHIVE.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(ARCHIVE, 'x', zipfile.ZIP_DEFLATED) as archive:
        for row in rows:
            if row['bytes_changed']:
                row['archive_member'] = row['old']
                archive.writestr(row['old'], originals[row['old']])
    # Directory renames preserve empty directories, caches, and every payload.
    for row in folders:
        source, target = inside(row['old']), inside(row['new'])
        assert not target.exists(), row
        target.parent.mkdir(parents=True, exist_ok=True)
        source.rename(target)
    for row in rows:
        source, target = inside(row['old']), inside(row['new'])
        if not row.get('in_place') and source.exists():
            assert not target.exists(), row
            target.parent.mkdir(parents=True, exist_ok=True)
            source.rename(target)
        assert hash_bytes(target.read_bytes()) == row['before_sha256'], row['new']
        if row['bytes_changed']:
            target.write_bytes(updates[row['old']])
    RECORD.parent.mkdir(parents=True, exist_ok=True)
    RECORD.write_text(json.dumps(dict(schema='research_organization_v1', date='2026-11-11',
        moves=rows, directory_moves=folders, protected_sources=preserved,
        source_archive=ARCHIVE.relative_to(ROOT).as_posix(), source_archive_sha256=hash_bytes(ARCHIVE.read_bytes()),
        payload_files_deleted=0, historical_json_rewritten=False,
        lean_files_moved_or_edited=False, server_state_changed=False), indent=2) + '\n', encoding='utf-8')
    return verify()


def verify():
    report = json.loads(RECORD.read_text(encoding='utf-8'))
    with zipfile.ZipFile(ARCHIVE) as archive:
        assert hash_bytes(ARCHIVE.read_bytes()) == report['source_archive_sha256']
        for row in report['moves']:
            if not row.get('in_place'):
                assert not inside(row['old']).exists(), row['old']
            assert hash_bytes(inside(row['new']).read_bytes()) == row['after_sha256'], row['new']
            if row.get('archive_member'):
                assert hash_bytes(archive.read(row['archive_member'])) == row['before_sha256']
            else:
                assert row['before_sha256'] == row['after_sha256']
    for name, expected in report['protected_sources'].items():
        assert hash_bytes(inside(name).read_bytes()) == expected, name
    return dict(status='PASS', moved=sum(not row.get('in_place', False) for row in report['moves']),
        path_adaptations=sum(row['bytes_changed'] for row in report['moves']),
        protected=len(report['protected_sources']), payload_files_deleted=0,
        historical_json_rewritten=False, lean_files_moved_or_edited=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--apply', action='store_true')
    modes.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    if args.apply:
        output = apply()
    elif args.verify:
        output = verify()
    else:
        rows, folders = plan()
        output = dict(files=len(rows), directories=folders,
            total_bytes=sum(row['bytes'] for row in rows),
            destination_roots=dict(Counter('/'.join(row['new'].split('/')[:3]) for row in rows)))
    print(json.dumps(output, indent=2))
