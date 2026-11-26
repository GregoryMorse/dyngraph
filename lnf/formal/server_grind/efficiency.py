"""Reuse exact immutable kernel-audit evidence; keep the original checker intact.

Only the controller's immutable verification workspace may reuse audit output.
The original source/admission/root/axiom/inventory checks still execute. Any
source, dependency output, compiler or checker change invalidates the cache.
Focused agent builds retain the existing compiled-module cache and terse output.
"""
from datetime import datetime, timezone
from pathlib import Path
import builtins
import hashlib
import json
import re

PIN = 'leanprover/lean4:v4.35.0-rc3'
COMMIT = '470d5ce1400764999581fd26d5d72b00d990b0f4'

def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        while True:
            b = f.read(1024 * 1024)
            if not b:
                break
            h.update(b)
    return h.hexdigest()

def read(path):
    return json.loads(Path(path).read_text(encoding='utf-8'))

def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + '.tmp')
    temp.write_text(json.dumps(value, indent=2)+'\n', encoding='utf-8')
    temp.replace(path)

class Quiet:
    def __init__(self):
        self.cached = 0
        self.compiled = 0

    def __call__(self, *args, **kwargs):
        text = ' '.join(map(str, args))
        if re.match(r'^\[\d+/\d+\] Cached ', text):
            self.cached += 1
            return
        if re.match(r'^\[\d+/\d+\] Compile ', text):
            self.compiled += 1
        lines = [line for line in text.splitlines() if line.strip()]
        roots = text.count(' depends on axioms:') + text.count(' does not depend on any axioms')
        if roots > 10 and 'error:' not in text and 'warning:' not in text:
            builtins.print('Kernel root/axiom output retained in axiom_audit.log; %d roots.' % roots, flush=True)
            return
        if text.startswith('Sequential build passed'):
            builtins.print('Build: %d compiled, %d exact cache hits.' % (self.compiled, self.cached), flush=True)
            return
        builtins.print(*args, **kwargs)

class AuditCache:
    def __init__(self, formal, quiet):
        self.formal = Path(formal).resolve()
        self.state = self.formal/'.lake/lean435_remote'
        self.seal = self.state/'axiom_cache.json'
        self.output = self.state/'axiom_cache.log'
        self.quiet = quiet
        self.check = None
        self.pending = None
        self.reused = False
        self.enabled = (self.formal.parent.parent.name == 'verify' and
                        (self.formal.parent.parent/'.lnf-materialized.json').is_file())

    def identity(self):
        check = self.check
        assert (self.formal/'lean-toolchain').read_text().strip() == PIN
        compiled = read(self.state/'compiled.json')
        assert '4.35.0-rc3' in compiled['version'] and COMMIT in compiled['version']
        sources = {p.relative_to(check.REPO).as_posix(): digest(p) for p in check.dependency_sources()}
        outputs = {}
        for relative, sha in sources.items():
            path = check.REPO/relative
            if path == self.formal/'LNF/Audit.lean':
                continue
            package = self.formal if path.is_relative_to(self.formal) else check.ENUM
            name = '.'.join(path.relative_to(package).with_suffix('').parts)
            entry = compiled['modules'][name]
            assert entry['context']['source_sha256'] == sha
            assert entry['context']['compiler_commit'] == COMMIT
            actual = {out: digest(out) for out in entry['outputs']}
            assert actual == entry['outputs'], 'Changed compiled output: '+name
            outputs[name] = {'context': entry['context'], 'outputs': actual}
        compiler = Path(check.lake_executable()).with_name('lean')
        library = compiler.resolve().parent.parent/'lib/lean'
        assert library.is_dir(), 'Pinned compiler library not found'
        library_hashes = {p.relative_to(library).as_posix(): digest(p)
                          for p in library.rglob('*.olean*') if p.is_file()}
        assert library_hashes, 'Pinned compiler library is empty'
        return {'sources': sources, 'compiled_modules': outputs,
                'compiler_sha256': digest(compiler), 'compiler_version': compiled['version'],
                'compiler_library_sha256': library_hashes,
                'toolchain': PIN, 'checker_sha256': digest(self.formal/'check.py'),
                'serial_sha256': digest(self.formal/'tools/verify_serial.py'),
                'remote_sha256': digest(self.formal/'tools/verify_remote.py')}

    def install_check(self, check):
        self.check = check
        check.print = self.quiet
        if not self.enabled:
            return
        original = check.run
        expected = [str(Path(check.lake_executable()).with_name('lean')),
                    '-M', '4096', '-j1', 'LNF/Audit.lean']

        def run(command):
            if command != expected:
                return original(command)
            identity = self.identity()
            if self.seal.is_file() and self.output.is_file():
                prior = read(self.seal)
                if (prior['identity'] == identity and
                        prior['output_sha256'] == digest(self.output)):
                    output = self.output.read_text(encoding='utf-8')
                    self.pending = (identity, output)
                    self.reused = True
                    builtins.print('Reused exact immutable kernel/axiom audit; original admission, root and inventory checks still run.', flush=True)
                    return output
            output = original(command)
            self.pending = (identity, output)
            return output
        check.run = run

    def finish(self):
        if not self.pending:
            return
        identity, output = self.pending
        assert self.identity() == identity, 'Proof inputs changed during audit'
        report = read(self.formal/'verification_report.json')
        assert report['source_sha256'] == identity['sources']
        assert report['toolchain'] == PIN
        assert report['ledger_tools_sha256']['check.py'] == identity['checker_sha256']
        # Called only after the entire unchanged checker and adapter succeeded.
        temp = self.output.with_name(self.output.name+'.tmp')
        temp.write_text(output, encoding='utf-8')
        temp.replace(self.output)
        write(self.seal, {'identity': identity, 'output_sha256': digest(self.output),
                         'full_checker_passed_at_utc': report['checked_at_utc']})
        write(self.state/'efficiency_route.json', {
            'checked_at_utc': datetime.now(timezone.utc).isoformat(),
            'kernel_audit_reused': self.reused,
            'immutable_controller_workspace_only': True,
            'all_original_checker_constraints_run': True,
            'compiled_this_run': self.quiet.compiled,
            'exact_module_cache_hits': self.quiet.cached,
            'axiom_cache_output_sha256': digest(self.output)})

def install(namespace, formal):
    quiet = Quiet()
    namespace['print'] = quiet
    cache = AuditCache(formal, quiet)
    original = namespace['load_module']

    def load(name, path):
        module = original(name, path)
        if name == 'lnf_original_check':
            cache.install_check(module)
        return module
    namespace['load_module'] = load
    return cache
