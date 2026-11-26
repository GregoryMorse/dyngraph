"""Read archived BFS evidence from exact, locally retained Git blobs.

This is a read-only storage adapter, not a verification exemption. Every fetched
blob is checked against its original size and SHA-256. Existing source pins,
receipts and their byte hashes are unchanged. Physical files take precedence.
No network, Lean process, checkpoint watcher or research job is started.
"""
from __future__ import annotations

import atexit
import builtins
import glob
import gzip
import hashlib
import importlib.abc
import importlib.util
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import threading
import zipfile

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / 'bfs/formal/history/evidence_index.json'
RETIRED_CHECKOUT = MANIFEST.with_name('retired_checkout.json.gz')
_original_open = builtins.open
_original_io_open = io.open
_original_open_code = io.open_code
_original_exists = Path.exists
_original_is_file = Path.is_file
_original_is_dir = Path.is_dir
_original_stat = Path.stat
_original_iterdir = Path.iterdir
_original_glob = Path.glob
_original_rglob = Path.rglob
_original_zip = zipfile.ZipFile
_active = None


def physical_file(path):
    try:
        return stat.S_ISREG(_original_stat(Path(path)).st_mode)
    except (FileNotFoundError, NotADirectoryError):
        return False


def physical_directory(path):
    try:
        return stat.S_ISDIR(_original_stat(Path(path)).st_mode)
    except (FileNotFoundError, NotADirectoryError):
        return False


def load_retired_checkout():
    if not physical_file(RETIRED_CHECKOUT):
        return {}
    with _original_io_open(RETIRED_CHECKOUT, 'rb') as raw:
        with gzip.GzipFile(fileobj=raw) as stream:
            archive = json.load(stream)
    if archive['schema_version'] != 1 or archive['repository_root'] != '.':
        raise ValueError('Unsupported retired BFS checkout index')
    return archive['files']


def read_checkout_evidence(path, retired):
    path = Path(path)
    if physical_file(path):
        with _original_io_open(path, 'rb') as stream:
            return stream.read()
    name = path.relative_to(ROOT).as_posix()
    if name not in retired:
        raise FileNotFoundError(path)
    entry = retired[name]
    raw = subprocess.check_output(['git', 'cat-file', 'blob', entry['git_blob']], cwd=ROOT)
    if len(raw) != entry['size'] or hashlib.sha256(raw).hexdigest() != entry['sha256']:
        raise OSError(f'Retired BFS evidence hash mismatch: {name}')
    return raw


class EvidenceStore:
    def __init__(self, manifest=MANIFEST, *, extra_indexes=None):
        self.manifest_path = Path(manifest)
        is_default = self.manifest_path.resolve() == MANIFEST.resolve()
        retired = load_retired_checkout() if is_default else {}
        self.manifest = json.loads(read_checkout_evidence(self.manifest_path, retired))
        assert self.manifest['schema_version'] == 1
        assert self.manifest['repository_root'] == '.'
        self.root = ROOT
        self.entries = dict(self.manifest['files'])
        if extra_indexes is None:
            directory = MANIFEST.parent / 'segments'
            extra_indexes = set()
            if is_default:
                if physical_directory(directory):
                    extra_indexes.update(_original_glob(directory, '*.index.json'))
                extra_indexes.update(ROOT / path for path in retired
                                     if (ROOT / path).parent == directory and path.endswith('.index.json'))
        for additional in extra_indexes:
            segment = json.loads(read_checkout_evidence(additional, retired))
            assert segment['schema_version']==1 and segment['repository_root']=='.'
            for name,entry in segment['files'].items():
                if name in self.entries and any(self.entries[name][key]!=entry[key] for key in ['git_blob','size','sha256']):
                    raise ValueError('A history segment cannot relabel an existing immutable evidence path')
                self.entries[name]=entry
        # An older index can name an earlier byte snapshot at a reused path.
        # Preserve its meaning. The retired checkout commit exposes its own
        # version explicitly through git show.
        for name, entry in retired.items():
            self.entries.setdefault(name, entry)
        self.paths = {}
        self.directories = set()
        self.display = {}
        for relative, entry in self.entries.items():
            p = Path(relative)
            assert p.parts[:1] == ('bfs',) and '..' not in p.parts and not p.is_absolute()
            assert len(entry['git_blob']) in (40, 64) and len(entry['sha256']) == 64
            actual = self.root / p
            key = self.key(actual)
            self.paths[key] = relative
            self.display[key] = actual
            parent = actual.parent
            while parent != self.root and self.key(parent).startswith(self.key(self.root / 'bfs')):
                self.directories.add(self.key(parent))
                self.display.setdefault(self.key(parent), parent)
                parent = parent.parent
        self.lock = threading.RLock()
        self.process = None
        self.error_stream = None

    @staticmethod
    def key(path):
        return os.path.normcase(os.path.abspath(os.fspath(path)))

    def entry(self, path):
        try:
            relative = self.paths.get(self.key(path))
        except (TypeError, ValueError):
            return None
        return self.entries[relative] if relative is not None else None

    def _start(self):
        if self.process is None:
            self.error_stream = tempfile.TemporaryFile('w+b')
            self.process = subprocess.Popen(
                ['git', '-c', 'gc.auto=0', 'cat-file', '--batch'], cwd=self.root,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.error_stream)

    def open_blob(self, entry):
        """Return a verified seekable stream; large blobs spill to a temp file."""
        target = tempfile.SpooledTemporaryFile(max_size=1024 * 1024, mode='w+b')
        try:
            with self.lock:
                self._start()
                self.process.stdin.write((entry['git_blob'] + '\n').encode('ascii'))
                self.process.stdin.flush()
                header = self.process.stdout.readline().decode('ascii').strip().split()
                if len(header) != 3 or header[0] != entry['git_blob'] or header[1] != 'blob':
                    raise OSError(f'Cannot read retained Git evidence: {header!r}')
                size = int(header[2])
                if size != entry['size']:
                    raise OSError('Archived evidence size differs from its immutable manifest')
                digest = hashlib.sha256()
                remaining = size
                while remaining:
                    chunk = self.process.stdout.read(min(1024 * 1024, remaining))
                    if not chunk:
                        raise OSError('Truncated Git evidence stream')
                    target.write(chunk)
                    digest.update(chunk)
                    remaining -= len(chunk)
                if self.process.stdout.read(1) != b'\n':
                    raise OSError('Invalid Git batch delimiter')
                if digest.hexdigest() != entry['sha256']:
                    raise OSError('Archived evidence SHA-256 differs from the original bytes')
            target.seek(0)
            return target
        except BaseException:
            target.close()
            raise

    def open_path(self, path, mode='r', buffering=-1, encoding=None, errors=None, newline=None, **kwargs):
        entry = self.entry(path)
        if entry is None or physical_file(path):
            return _original_io_open(path, mode, buffering, encoding, errors, newline, **kwargs)
        if mode not in ('r', 'rb', 'rt'):
            raise PermissionError('Archived BFS evidence is immutable; restore a separate copy to edit it')
        stream = self.open_blob(entry)
        if 'b' in mode:
            return stream
        return io.TextIOWrapper(stream, encoding=encoding or 'utf-8', errors=errors, newline=newline)

    def virtual_matches(self, parent, pattern, recursive=False, case_sensitive=None):
        base = self.key(parent)
        prefix = base + os.sep
        expression = '**/' + pattern if recursive else pattern
        insensitive = os.name == 'nt' if case_sensitive is None else not case_sensitive
        matcher = __import__('re').compile(glob.translate(expression.replace('\\', '/'), recursive=True,
            include_hidden=True, seps='/'), __import__('re').IGNORECASE if insensitive else 0)
        for key in self.paths.keys() | self.directories:
            if key.startswith(prefix):
                relative = '/'.join(self.display[key].parts[len(Path(parent).absolute().parts):])
                if matcher.fullmatch(relative):
                    yield self.display[key]

    def close(self):
        with self.lock:
            if self.process is not None:
                self.process.stdin.close()
                try:
                    self.process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    self.process.terminate()
                    self.process.wait(timeout=5)
                self.process.stdout.close()
                self.error_stream.close()
                self.process = None


class _HistoricalLoader(importlib.abc.Loader):
    def __init__(self, store, filename, package=False):
        self.store, self.filename, self.package = store, filename, package

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        with self.store.open_path(self.filename, 'rb') as stream:
            code = compile(stream.read(), str(self.filename), 'exec')
        module.__file__ = str(self.filename)
        if self.package:
            module.__path__ = [str(self.filename.parent)]
        exec(code, module.__dict__)


class _HistoricalFinder(importlib.abc.MetaPathFinder):
    def __init__(self, store):
        self.store = store

    def find_spec(self, fullname, path=None, target=None):
        for directory in path if path is not None else sys.path:
            base = Path(directory or os.curdir) / fullname.rsplit('.', 1)[-1]
            for candidate, package in [(base.with_suffix('.py'), False), (base / '__init__.py', True)]:
                if self.store.entry(candidate) is not None and not physical_file(candidate):
                    return importlib.util.spec_from_loader(fullname,
                        _HistoricalLoader(self.store, candidate, package), is_package=package)
        return None


def release_history_reader():
    """Close the idle Git reader before a quota-limited SSH/SCP subprocess."""
    if _active is not None:
        _active.close()


def activate_history(manifest=MANIFEST):
    """Opt one Python verification process into the documented BFS history view.

    Only missing paths listed in the manifest are virtual. Original validators
    still hash/read every byte; this never substitutes a stored expected hash.
    """
    global _active
    if _active is not None:
        return _active
    if not physical_file(manifest):
        return None
    store = EvidenceStore(manifest)

    def open_file(file, mode='r', buffering=-1, encoding=None, errors=None, newline=None, closefd=True, opener=None):
        if isinstance(file, (str, bytes, os.PathLike)) and not isinstance(file, bytes) and store.entry(file):
            return store.open_path(file, mode, buffering, encoding, errors, newline, closefd=closefd, opener=opener)
        return _original_io_open(file, mode, buffering, encoding, errors, newline, closefd=closefd, opener=opener)

    def open_code(path):
        if store.entry(path) and not physical_file(path):
            return store.open_path(path, 'rb')
        return _original_open_code(path)

    def exists(path, *, follow_symlinks=True):
        return (_original_exists(path, follow_symlinks=follow_symlinks) or store.entry(path) is not None
            or store.key(path) in store.directories)

    def is_file(path, *, follow_symlinks=True):
        return _original_is_file(path, follow_symlinks=follow_symlinks) or store.entry(path) is not None

    def is_dir(path, *, follow_symlinks=True):
        return _original_is_dir(path, follow_symlinks=follow_symlinks) or store.key(path) in store.directories

    def path_stat(path, *, follow_symlinks=True):
        try:
            return _original_stat(path, follow_symlinks=follow_symlinks)
        except FileNotFoundError:
            entry = store.entry(path)
            inode=int(hashlib.sha256(store.key(path).encode('utf-8',errors='surrogatepass')).hexdigest()[:15],16)
            if entry:
                return os.stat_result((stat.S_IFREG | 0o444, inode, 0, 1, 0, 0, entry['size'], 0, 0, 0))
            if store.key(path) in store.directories:
                return os.stat_result((stat.S_IFDIR | 0o555, inode, 0, 1, 0, 0, 0, 0, 0, 0))
            raise

    def path_glob(path, pattern, *, case_sensitive=None, recurse_symlinks=False):
        seen = set()
        if physical_directory(path):
            for item in _original_glob(path, pattern, case_sensitive=case_sensitive, recurse_symlinks=recurse_symlinks):
                seen.add(store.key(item))
                yield item
        for item in store.virtual_matches(path, str(pattern), case_sensitive=case_sensitive):
            if store.key(item) not in seen:
                yield item

    def path_rglob(path, pattern, *, case_sensitive=None, recurse_symlinks=False):
        yield from path_glob(path, '**/' + str(pattern), case_sensitive=case_sensitive, recurse_symlinks=recurse_symlinks)

    def iterdir(path):
        yield from path_glob(path, '*')

    class HistoricalZipFile(_original_zip):
        def __init__(self, file, mode='r', *args, **kwargs):
            self._history_stream = None
            if isinstance(file, (str, os.PathLike)) and store.entry(file) and not physical_file(file):
                if mode != 'r':
                    raise PermissionError('Historical ZIP evidence is read-only')
                self._history_stream = store.open_path(file, 'rb')
                file = self._history_stream
            try:
                super().__init__(file, mode, *args, **kwargs)
                if self._history_stream is not None:
                    # Use ZipFile's own reference counting, including members
                    # that remain open after the archive context is closed.
                    self._filePassed = 0
            except BaseException:
                if self._history_stream is not None:
                    self._history_stream.close()
                raise

    # The adapter is confined to this process and the manifest's exact BFS paths.
    # It does not patch os.stat/scandir or reinterpret existing on-disk files.
    builtins.open = open_file
    io.open = open_file
    io.open_code = open_code
    Path.exists, Path.is_file, Path.is_dir, Path.stat = exists, is_file, is_dir, path_stat
    Path.glob, Path.rglob, Path.iterdir = path_glob, path_rglob, iterdir
    zipfile.ZipFile = HistoricalZipFile
    sys.meta_path.insert(0, _HistoricalFinder(store))
    _active = store
    atexit.register(store.close)
    return store
