"""Complete ordered axiom-audit chunks; no root may disappear during splitting."""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib
import json
from pathlib import Path
import re

from lnf_formal_layout import formal_root
HERE = formal_root()
def audit_paths() -> list[str]:
    receipt=json.loads((HERE/'LNF/AUDIT_SPLIT.json').read_text(encoding='utf-8'))
    assert receipt['schema']=='complete_axiom_audit_split_v1'
    assert receipt['original_path']=='lnf/formal/LNF/Audit.lean'
    wrapper=(HERE/'LNF/Audit.lean').read_bytes()
    assert hashlib.sha256(wrapper).hexdigest()==receipt['wrapper_sha256']
    aliases=receipt['alias_module']
    assert aliases['path']=='LNF/AuditAliases.lean'
    data=(HERE/aliases['path']).read_bytes()
    assert hashlib.sha256(data).hexdigest()==aliases['sha256']
    assert len(data.splitlines())<=10000
    declarations=re.findall(r'^abbrev .+$',data.decode('utf-8'),re.M)
    assert len(declarations)==receipt['aliases_count']
    assert hashlib.sha256(('\n'.join(declarations)+'\n').encode()).hexdigest()==receipt['unchanged_aliases_sha256']
    paths=[]
    roots=[]
    for index,row in enumerate(receipt['parts'],1):
        assert row['path']==f'LNF/AuditPart{index:02d}.lean'
        content=(HERE/row['path']).read_bytes()
        assert hashlib.sha256(content).hexdigest()==row['sha256'],row['path']
        # Module header after the LNF module migration (AUDIT_SPLIT.json `module_migration`): the
        # executed part only imports the aliases; every selector line is unchanged.
        assert len(content.splitlines())<=10000 and content.startswith(b'module\n\nimport LNF.AuditAliases\n\n#print axioms ')
        roots+=re.findall(r'^#print axioms (\S+)$',content.decode('utf-8'),re.M)
        paths.append(row['path'])
    assert len(roots)==len(set(roots))==receipt['selector_count']
    assert hashlib.sha256(('\n'.join(roots)+'\n').encode()).hexdigest()==receipt['ordered_selectors_sha256']
    assert paths
    return paths

def audit_roots() -> list[str]:
    return [name for path in audit_paths() for name in re.findall(
        r'^#print axioms (\S+)$',(HERE/path).read_text(encoding='utf-8'),re.M)]

# Frozen evidence that is not part of the active library closure (W1, 2026-11-13): the
# baseline witness keeps its historical module-header split byte for byte; it is checked
# against its own receipt and for root-name preservation (`frozen_witness_roots`), never
# compiled as part of the active legacy build.
FROZEN_WITNESSES=('witnesses/baseline_20261018',)

def is_frozen(path) -> bool:
    rel=Path(path).resolve().relative_to(Path(str(HERE)).resolve()).as_posix()
    return any(rel==f or rel.startswith(f+'/') for f in FROZEN_WITNESSES)

def frozen_witness_roots() -> list[str]:
    """Verify each frozen witness against its receipt; return its ordered selectors."""
    roots=[]
    for folder in FROZEN_WITNESSES:
        base=Path(str(HERE))/folder
        receipt=json.loads((base/'AUDIT_SPLIT.json').read_text(encoding='utf-8'))
        assert hashlib.sha256((base/'Audit.lean').read_bytes()).hexdigest()==receipt['wrapper_sha256']
        own=[]
        for row in receipt['parts']:
            data=(Path(str(HERE))/row['path']).read_bytes()
            assert hashlib.sha256(data).hexdigest()==row['sha256'],row['path']
            own+=re.findall(r'^#print axioms (\S+)$',data.decode('utf-8'),re.M)
        assert len(own)==receipt['selector_count']
        assert hashlib.sha256(('\n'.join(own)+'\n').encode()).hexdigest()==receipt['ordered_selectors_sha256']
        roots+=own
    return roots

_PRINT=re.compile(r'^#print\s+axioms\b(.*)$',re.M)
_ATOM=r"[A-Za-z_À-\U0010ffff][\w'!?₀-ₜÀ-\U0010ffff]*"
_NAME=re.compile(r'^'+_ATOM+r'(?:\.'+_ATOM+r')*$')

def valid_root(name: str) -> bool:
    """One Lean name token (dot-separated atoms): a qualified declaration or a frozen
    compatibility alias of `LNF/AuditAliases.lean`.  Space-separated lists are rejected."""
    return bool(_NAME.match(name))

def alias_targets() -> dict[str, str]:
    """`abbrev X := @_root_.Y` aliases of the audit: selector `X` audits declaration `Y`."""
    text=(Path(str(HERE))/'LNF/AuditAliases.lean').read_text(encoding='utf-8')
    return dict(re.findall(r'^abbrev (\S+) := @_root_\.(\S+)$',text,re.M))

def malformed_selectors(text: str) -> list[str]:
    """`#print axioms` lines that are not exactly one valid qualified name."""
    bad=[]
    for m in _PRINT.finditer(text):
        args=m.group(1).split()
        if len(args)!=1 or not valid_root(args[0]):
            bad.append(m.group(0))
    return bad

_SCOPE=re.compile(r'^(?:(?:public|private|noncomputable)\s+)*(namespace|section|mutual)\b(?:\s+(\S+))?')
_END=re.compile(r'^end(?:\s+\S+)?\s*$')
_THEOREM=re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:protected\s+)?theorem\s+([^\s(:{\[⦃]+)')

def theorem_names(code: str) -> list[str]:
    """Lean-qualified names of the non-private `theorem` declarations of a comment-free source.

    `namespace N` opens `N`; `section`, `noncomputable section` and `mutual` open an unnamed
    scope; every `end` closes exactly the innermost scope (a section end no longer pops a
    namespace).  `_root_.` names are taken literally."""
    scopes, names = [], []
    for line in code.splitlines():
        scope=_SCOPE.match(line)
        if scope:
            scopes.append(scope.group(2) if scope.group(1)=='namespace' else None)
            continue
        if _END.match(line):
            if scopes:
                scopes.pop()
            continue
        theorem=_THEOREM.match(line)
        if theorem:
            name=theorem.group(1)
            if name.startswith('_root_.'):
                names.append(name[len('_root_.'):])
            else:
                names.append('.'.join([s for s in scopes if s]+[name]))
    return names

def parse_axiom_audit(output: str, roots: list[str], allowed: set[str]) -> dict:
    if len(roots)!=len(set(roots)):
        raise ValueError('Duplicate audit roots')
    observed={}
    for root in roots:
        escaped=re.escape(root)
        none=re.findall(r"^'"+escaped+r"' does not depend on any axioms",output,re.M)
        used=re.findall(r"^'"+escaped+r"' depends on axioms:\s*\[([^\]]*)\]",output,re.M)
        if len(none)+len(used)!=1:
            raise ValueError(f'Missing or ambiguous audit output for {root}')
        axioms=set() if none else {name.strip() for name in used[0].split(',') if name.strip()}
        if axioms-allowed:
            raise ValueError(f'Disallowed axioms for {root}: {sorted(axioms-allowed)}')
        observed[root]=sorted(axioms)
    return observed
