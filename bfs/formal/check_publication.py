"""Read-only BFS publication inventory; no Lean job or network is started.

Check every physical Lean source (including untracked/generated/audit files),
every committed BFS Lean source, and the members of committed ZIP/TAR archives.
Compare proof bytes with the frozen pre-cleanup inventory without editing it.
This is a publication/storage check, not a new kernel verification receipt.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import io
import json
import subprocess
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parents[2]
PAPER_SUFFIXES = {'.tex', '.bib', '.bbl', '.pdf', '.doc', '.docx', '.odt'}
MANUSCRIPT_NAMES = {
    'arxiv_2604_12370v1.html', 'arxiv_2604_12370v1_source.tar',
    'arxiv_manuscript_corrections.patch',
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def lines(data):
    # Physical lines, including a final unterminated line; no source parsing.
    return len(data.splitlines())


def inspect(revision):
    from resource_limits import require_memory_budget
    limits = require_memory_budget(history=False)
    commit = subprocess.check_output(
        ['git', 'rev-parse', '--verify', revision + '^{commit}'],
        cwd=ROOT, text=True).strip()
    tree = subprocess.check_output(
        ['git', 'ls-tree', '-rlz', commit, '--', 'bfs', 'bfs_paper'], cwd=ROOT)
    tracked = []
    for record in tree.split(b'\0'):
        if record:
            header, path = record.split(b'\t', 1)
            mode, kind, blob, size = header.split()
            assert kind == b'blob' and mode in (b'100644', b'100755'), record
            tracked.append((path.decode(), blob.decode(), int(size)))
    findings, archive_rows, committed_lean = [], [], []
    # One sequential Git process. No historical ZIP is materialized on disk.
    with subprocess.Popen(['git', 'cat-file', '--batch'], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as git:
        def read_blob(blob, size):
            git.stdin.write((blob + '\n').encode())
            git.stdin.flush()
            header = git.stdout.readline().decode().split()
            assert header == [blob, 'blob', str(size)], header
            data = git.stdout.read(size)
            assert len(data) == size and git.stdout.read(1) == b'\n'
            return data

        def inspect_archive(data, label):
            stream = io.BytesIO(data)
            if zipfile.is_zipfile(stream):
                with zipfile.ZipFile(stream) as archive:
                    members = [(i.filename, lambda i=i: archive.read(i))
                               for i in archive.infolist() if not i.is_dir()]
                    inspect_members(members, label)
            else:
                stream.seek(0)
                with tarfile.open(fileobj=stream, mode='r:*') as archive:
                    members = [(i.name, lambda i=i: archive.extractfile(i).read())
                               for i in archive if i.isfile()]
                    inspect_members(members, label)

        def inspect_members(members, label):
            lean, papers = [], []
            for name, read in members:
                suffix = PurePosixPath(name).suffix.lower()
                if suffix in PAPER_SUFFIXES or PurePosixPath(name).name in MANUSCRIPT_NAMES:
                    papers.append(name)
                    findings.append(label + '!' + name)
                if suffix == '.lean':
                    data = read()
                    lean.append(dict(path=label + '!' + name, lines=lines(data), sha256=sha(data)))
                elif suffix in {'.zip', '.tar', '.tgz'} or name.endswith('.tar.gz'):
                    inspect_archive(read(), label + '!' + name)
            archive_rows.append(dict(path=label, members=len(members),
                                     manuscript_members=papers, lean_sources=len(lean)))
            committed_lean.extend(lean)

        for path, blob, size in tracked:
            suffix = PurePosixPath(path).suffix.lower()
            if suffix in PAPER_SUFFIXES or PurePosixPath(path).name in MANUSCRIPT_NAMES:
                findings.append(path)
            if suffix == '.lean':
                data = read_blob(blob, size)
                committed_lean.append(dict(path=path, lines=lines(data), sha256=sha(data)))
            elif suffix in {'.zip', '.tar', '.tgz'} or path.endswith('.tar.gz'):
                inspect_archive(read_blob(blob, size), path)
        git.stdin.close()
        assert git.wait() == 0

    physical = []
    for path in (ROOT / 'bfs').rglob('*.lean'):
        if path.is_file():
            data = path.read_bytes()
            physical.append(dict(path=path.relative_to(ROOT).as_posix(),
                                 lines=lines(data), sha256=sha(data)))
    physical.sort(key=lambda r: r['path'])
    frozen_path = ROOT / 'bfs/formal/history/evidence_index.json'
    frozen = json.loads(frozen_path.read_text(encoding='utf-8'))
    original_receipt = json.loads((frozen_path.parent/'storage_verification.json').read_text(encoding='utf-8'))
    index_unchanged = sha(frozen_path.read_bytes()) == original_receipt['index_sha256']
    expected = {p: e for p, e in frozen['retained_worktree'].items() if p.endswith('.lean')}
    actual = {r['path']: r for r in physical}
    changed = [p for p, e in expected.items()
               if p not in actual or actual[p]['sha256'] != e['sha256']]
    added = sorted(set(actual) - set(expected))
    mismatches = [r['path'] for r in committed_lean if '!' not in r['path']
                  and (r['path'] not in actual or actual[r['path']]['sha256'] != r['sha256'])]
    all_lean = physical + committed_lean
    oversized = [r for r in all_lean if r['lines'] > 10000]
    # Importing the manifest does not run its CLI or create an artifact.
    import importlib.util
    spec = importlib.util.spec_from_file_location('bfs_artifact_manifest', ROOT/'bfs/make_bfs_artifact.py')
    packaging = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(packaging)
    packaging_papers = [p for p in packaging.MANIFEST
                        if p.startswith('bfs_paper/') or PurePosixPath(p).suffix.lower() in PAPER_SUFFIXES]
    inventory_digest = sha(json.dumps(physical, sort_keys=True, separators=(',', ':')).encode())
    return dict(
        status='passed' if index_unchanged and not (findings or oversized or changed or added or packaging_papers or mismatches) else 'failed',
        checked_commit=commit,
        committed_bfs_bytes=sum(size for p, _, size in tracked if p.startswith('bfs/')),
        committed_bfs_files=sum(p.startswith('bfs/') for p, _, _ in tracked),
        committed_bfs_paper_bytes=sum(size for p, _, size in tracked if p.startswith('bfs_paper/')),
        remaining_bfs_manuscript_findings=findings,
        archives=archive_rows,
        physical_lean_files=len(physical),
        committed_lean_files_and_archive_members=len(committed_lean),
        largest_lean=max(all_lean, key=lambda r: r['lines']),
        oversized_lean=oversized,
        lean_limit_physical_lines=10000,
        physical_lean_inventory_sha256=inventory_digest,
        frozen_index_sha256=sha(frozen_path.read_bytes()),
        frozen_index_matches_original_receipt=index_unchanged,
        frozen_lean_files=len(expected),
        changed_or_missing_frozen_lean=changed,
        added_lean_files=added,
        committed_vs_physical_lean_mismatches=mismatches,
        packaging_manuscript_findings=packaging_papers,
        kernel_replay_performed=False,
        changed_lean_dependency_closures=0 if not (changed or added) else None,
        old_receipts_relabelled=False,
        ignored_papers_inventoried=False,
        historical_git_archive_contents_checked=False,
        embedded_text_or_image_purpose_checked=False,
        whole_monorepo_ready=False,
        resource_limits=limits,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--revision', default='HEAD')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = inspect(args.revision)
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({k: result[k] for k in ['status', 'checked_commit', 'physical_lean_files',
          'committed_lean_files_and_archive_members', 'largest_lean', 'committed_bfs_bytes',
          'remaining_bfs_manuscript_findings']}))
    return int(result['status'] != 'passed')


if __name__ == '__main__':
    raise SystemExit(main())
