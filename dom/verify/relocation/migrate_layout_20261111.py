"""One-shot, collision-refusing dominator relocation; --verify is read-only.

Only enumerated single files move. Original Python preimages are preserved
for historical hash receipts. Bulk edits change paths/import plumbing only.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[2]
REPORT = ROOT / 'dom/RELOCATION_20261111.json'
ARCHIVE = ROOT / 'dom/history/relocation_20261111_sources.zip'
EXTRA = {
    'lnf_bench_dommethods.py', 'lnf_bench_domrealcfg.py',
    'lnf_dom_baselines.py', 'lnf_probe_lazy_parking.py',
    'make_dom_artifact.py', 'normalize_dom_text.py',
    'README_dom.md', 'RESEARCH_LOG_dom.md',
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked(relative):
    path = (ROOT / relative).resolve()
    if not path.is_relative_to(ROOT) or path == ROOT:
        raise ValueError('Outside the named repository: ' + relative)
    return path


def plan():
    moves = []
    for p in sorted((ROOT / 'lnf').iterdir()):
        if p.is_file() and (p.name.lower().startswith('dom_') or p.name in EXTRA):
            moves.append((p.relative_to(ROOT).as_posix(), 'dom/' + p.name, 'research'))
    for p in sorted((ROOT / 'lnf_paper').iterdir()):
        if not p.is_file():
            continue
        name = p.name
        if name in {'dom_bench_results.csv', 'dom_realcfg_results.csv'}:
            moves.append(('lnf_paper/' + name, 'dom/data/' + name, 'public_data'))
        elif (name.startswith(('dom_', 'dynamicdominators')) or name == 'biblio-dom.bib'
              or name.startswith(('pass1', 'pass2', 'r278-tex', 'r279-tex', 'r280-tex'))):
            moves.append(('lnf_paper/' + name, 'dom_paper/' + name, 'private_paper'))
    patch = ROOT / 'dom/dissertation/appendix_patch.tex'
    if patch.is_file():
        moves.append(('dom/dissertation/appendix_patch.tex',
                      'dom_paper/dissertation/appendix_patch.tex', 'private_paper'))
    assert len({new for old, new, scope in moves}) == len(moves)
    rows = []
    for old, new, scope in moves:
        source, destination = checked(old), checked(new)
        if destination.exists():
            raise FileExistsError('Refusing to replace ' + new)
        data = source.read_bytes()
        rows.append(dict(old=old, new=new, scope=scope, bytes=len(data),
                         before_sha256=digest(data)))
    return rows


def protected_sources(moves):
    moved = {r['old'] for r in moves}
    result = {}
    for folder in ('lnf', 'dom/formal'):
        for p in (ROOT / folder).rglob('*'):
            if any(x in p.parts for x in ('.lake', '__pycache__', '.git', '.venv')):
                continue
            rel = p.relative_to(ROOT).as_posix()
            if p.is_file() and p.suffix in {'.lean', '.py', '.toml'} and rel not in moved:
                result[rel] = digest(p.read_bytes())
    return result


def adapt(data, row, rows):
    if row['new'].endswith('.json') or row['scope'] != 'research':
        return data
    name = Path(row['new']).name
    # History stays literal; active instructions and code get working paths.
    if name == 'RESEARCH_LOG_dom.md' or '_ARCHIVE_' in name:
        return data
    text = data.decode('utf-8')
    for item in sorted(rows, key=lambda r: -len(r['old'])):
        text = text.replace(item['old'], item['new'])
    text = text.replace('lnf_paper/', 'dom_paper/')
    if name.endswith('.py'):
        # Preserve shared LNF import paths; change only record/paper locations.
        for variable in ('ROOT', '_ROOT'):
            for quote in ('"', "'"):
                text = text.replace(variable + ' / ' + quote + 'lnf_paper' + quote,
                                    variable + ' / ' + quote + 'dom_paper' + quote)
                for member in ('name', 'f'):
                    text = re.sub(r'\b' + variable + r'\s*/\s*' + quote + 'lnf' + quote
                                  + r'\s*/\s*' + member + r'\b',
                                  variable + "/'dom'/" + member, text)
                for filename in EXTRA:
                    text = text.replace(quote + 'lnf' + quote + ' / ' + quote + filename + quote,
                                        quote + 'dom' + quote + ' / ' + quote + filename + quote)
        text = text.replace('"lnf_paper", "dom_bench_results.csv"',
                            '"dom", "data", "dom_bench_results.csv"')
        text = text.replace('"lnf_paper", "dom_realcfg_results.csv"',
                            '"dom", "data", "dom_realcfg_results.csv"')
        text = text.replace('"lnf_paper"', '"dom_paper"').replace("'lnf_paper'", "'dom_paper'")
        text, receipt_count = re.subn(
            r'hashlib\.sha256\(\(HERE/f\)\.read_bytes\(\)\)\.hexdigest\(\)==(digest|h)\b',
            r'source_matches_receipt(HERE/f,\1)', text)
        if receipt_count:
            text, inserted = re.subn(r'(sys\.path\.insert\(0,\s*str\(HERE\)\)\s*\n)',
                r'\1from dom_layout import source_matches_receipt\n', text, count=1)
            assert inserted == 1, row['new']
        if name == 'lnf_bench_dommethods.py':
            text = text.replace('del _os, _sys, _HERE, _p',
                '_sys.path.append(_os.path.join(_os.path.dirname(_HERE), "lnf"))\n'
                'del _os, _sys, _HERE, _p', 1)
        if name == 'lnf_bench_domrealcfg.py':
            text = text.replace('import dominators\n',
                'sys.path.append(os.path.join(_ROOT, "lnf"))\nimport dominators\n', 1)
        if name == 'make_dom_artifact.py':
            text = text.replace('from make_lnf_artifact_common import git_commit, HERE, ROOT',
                'HERE = os.path.dirname(os.path.abspath(__file__))\n'
                'ROOT = os.path.dirname(HERE)\n'
                'sys.path.append(os.path.join(ROOT, "lnf"))\n'
                'from make_lnf_artifact_common import git_commit')
            text = text.replace('("lnf/" + README_NAME,', '("dom/" + README_NAME,')
        ast.parse(text, filename=row['new'])
    # Keep the original per-file line-ending convention during the bulk edit.
    if b'\r\n' in data:
        text = text.replace('\r\n', '\n').replace('\n', '\r\n')
    return text.encode('utf-8')


def apply():
    if REPORT.exists() or ARCHIVE.exists():
        raise FileExistsError('One-shot relocation evidence already exists; use --verify')
    rows = plan()
    assert len(rows) >= 170, 'Unexpectedly small inventory; inspect before moving'
    protected = protected_sources(rows)
    converted = {}
    for row in rows:
        original = checked(row['old']).read_bytes()
        converted[row['old']] = adapt(original, row, rows)
        row['after_sha256'] = digest(converted[row['old']])
        row['bytes_changed'] = row['after_sha256'] != row['before_sha256']
    ARCHIVE.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(ARCHIVE, 'x', zipfile.ZIP_DEFLATED) as saved:
        for row in rows:
            if row['bytes_changed'] and row['new'].endswith('.py'):
                row['archive_member'] = row['old']
                saved.writestr(row['old'], checked(row['old']).read_bytes())
    for row in rows:
        source, destination = checked(row['old']), checked(row['new'])
        assert digest(source.read_bytes()) == row['before_sha256'], row['old']
        assert not destination.exists(), row['new']
        destination.parent.mkdir(parents=True, exist_ok=True)
        source.rename(destination)
        if row['bytes_changed']:
            destination.write_bytes(converted[row['old']])
    report = dict(schema='dom_layout_relocation_v1', date='2026-11-11',
        moves=rows, protected_sources=protected,
        source_archive=ARCHIVE.relative_to(ROOT).as_posix(),
        source_archive_sha256=digest(ARCHIVE.read_bytes()),
        historical_receipts_rewritten=False, lean_sources_edited=False,
        mathematical_claims_changed=False,
        note='Path/import/provenance edits only; prior verification is historical, not rerun Lean evidence.')
    REPORT.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    return verify()


def verify():
    report = json.loads(REPORT.read_text(encoding='utf-8'))
    assert digest(ARCHIVE.read_bytes()) == report['source_archive_sha256']
    with zipfile.ZipFile(ARCHIVE) as saved:
        for row in report['moves']:
            assert not checked(row['old']).exists(), row['old']
            assert digest(checked(row['new']).read_bytes()) == row['after_sha256'], row['new']
            if row.get('archive_member'):
                assert digest(saved.read(row['archive_member'])) == row['before_sha256'], row['old']
            elif row['new'].endswith('.json') or row['scope'] != 'research':
                assert row['before_sha256'] == row['after_sha256'], row['new']
    for name, expected in report['protected_sources'].items():
        assert digest(checked(name).read_bytes()) == expected, name
    return dict(status='PASS', moved=len(report['moves']),
        changed=sum(row['bytes_changed'] for row in report['moves']),
        protected=len(report['protected_sources']), historical_receipts_unchanged=True,
        lean_sources_unchanged=True, full_lean_reverification=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--apply', action='store_true')
    mode.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    result = apply() if args.apply else verify() if args.verify else plan()
    print(json.dumps(result, indent=2))
