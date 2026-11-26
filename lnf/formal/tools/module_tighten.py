"""Tightening plans for the LNF module migration (MODULE_MIGRATION_PLAN.md, rules 1-3, 5).

Usage (from lnf/formal):

    python tools/module_tighten.py plan --usage USAGE.json.gz --fingerprint FP.json.gz \
        --out PLAN.json [--exposure all|referenced] [--force-expose NAMES.txt] \
        [--imports public|tight] [--keep-public EDGES.txt] [--manual MANUAL.json]

A plan names, for every LNF module, the kind of each import (``public`` /
``private`` / ``all``), extra imports, whether the public section carries a blanket
``@[expose]``, and the legacy source lines whose definitions get ``@[expose]`` or
``@[no_expose]``.  ``tools/module_migrate.py render`` turns a plan plus the legacy
sources of the baseline commit into module files; nothing else in a file changes.

Exposure (rule 3).  ``referenced`` exposes exactly the user-written ``def``s that
importers can reach: every definition mentioned (in a type, body or proof) by a
constant of another module, closed under the definitions that an exposed body
mentions in its own module.  A definition outside that set cannot be unfolded by
any importer, so leaving it unexposed cannot break one; ``--force-expose`` adds
definitions that the importer builds show are unfolded (the closure is reapplied).
Abbreviations and non-``Prop`` instances are exposed by Lean by default.

Imports (rule 1).  ``tight`` keeps an import ``public`` only where required:
(a) the module's public interface (types of its public constants and bodies of its
exposed definitions) mentions a constant of that module or of a module reached only
through it, or (b) some importer of this module uses (anywhere) a constant that it
would otherwise no longer see.  Visibility is the module system's: a file sees its
direct imports and, transitively, their ``public`` imports.  Elaboration-only uses
(notation, macros, simp sets, instances that leave no term) are invisible to the
usage data and are restored with ``--keep-public`` from importer-build failures.
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))

import argparse
import collections
import gzip
import json
import re
import subprocess
import sys
from pathlib import Path

from lnf_formal_layout import formal_root

HERE = formal_root()
REPO = HERE.parent.parent
BASELINE_REV = '56f84426d6a58c782bfaa7dae4c0610f2b6535cf'
IMPORT = re.compile(r'^\s*import\s+(.+?)\s*$')
DECL = re.compile(r'\b(def|abbrev|instance|opaque)\s+(\S+)')


def load_gz(path):
    with gzip.open(path, 'rt', encoding='utf-8') as f:
        return json.load(f)


def legacy_sources(modules, rev=BASELINE_REV):
    """Bytes of each module's source at the baseline commit (via one git cat-file batch)."""
    paths = {m: 'lnf/formal/' + m.replace('.', '/') + '.lean' for m in modules}
    req = ''.join(f'{rev}:{p}\n' for p in paths.values()).encode()
    out = subprocess.run(['git', 'cat-file', '--batch'], input=req, cwd=REPO, capture_output=True, check=True).stdout
    res, pos = {}, 0
    for m in modules:
        nl = out.index(b'\n', pos)
        header = out[pos:nl].split()
        if header[1] == b'missing':
            raise RuntimeError('missing at baseline: ' + paths[m])
        size = int(header[2])
        res[m] = out[nl + 1:nl + 1 + size]
        pos = nl + 1 + size + 1
    return res


def code_imports(text: str):
    mods = []
    depth = 0
    for line in text.splitlines():
        s = line.strip()
        if depth:
            depth += s.count('/-') - s.count('-/')
            continue
        if not s or s.startswith('--'):
            continue
        if s.startswith('/-'):
            depth = s.count('/-') - s.count('-/')
            continue
        m = IMPORT.match(line)
        if m:
            mods += m.group(1).split()
            continue
        break
    return mods


def plan(a) -> int:
    usage = load_gz(a.usage)['entries']
    fp = load_gz(a.fingerprint)['entries']
    manual = json.loads(Path(a.manual).read_text(encoding='utf-8')) if a.manual else {}
    modules = sorted({r['m'] for r in usage.values()} | set(manual.get('modules', {})))
    # Modules without constants (e.g. pure re-export files) still need a row.
    for p in [HERE / 'LNF.lean'] + sorted((HERE / 'LNF').rglob('*.lean')):
        name = '.'.join(p.relative_to(HERE).with_suffix('').parts)
        if name not in modules and name != 'LNF.Audit':
            modules.append(name)
    modules = sorted(set(modules))
    src = legacy_sources(modules)
    text = {m: src[m].decode('utf-8') for m in modules}
    lines = {m: text[m].replace('\r\n', '\n').split('\n') for m in modules}
    imports = {m: code_imports(text[m]) for m in modules}
    local = set(modules)

    # --- exposure -------------------------------------------------------------------------
    defs = {n for n, r in usage.items() if r['k'] == 'def'}
    referenced = {d for r in usage.values() for d in r['xd'] if d in defs}
    forced = set(Path(a.force_expose).read_text(encoding='utf-8').split()) if a.force_expose else set()
    # Build-driven additions (see the module docstring): a module whose own public statements
    # need its own bodies (decoupled pass A failure) exposes the definitions its public types
    # mention; a module that fails against its imports' interfaces (pass B) gets every
    # definition it mentions from other modules exposed.
    own_types = set(Path(a.own_types).read_text(encoding='utf-8').split()) if a.own_types else set()
    used_by = set(Path(a.used_by).read_text(encoding='utf-8').split()) if a.used_by else set()
    for n, r in usage.items():
        if r['m'] in own_types and not fp[n]['priv']:
            forced |= {x for x in r.get('lt', [])}
        if r['m'] in used_by:
            forced |= {x for x in r['xd']}
    # An importer applying a lemma may have to unfold the definitions in that lemma's
    # statement although they never occur in the importer's own terms.
    ext_consts = {c for r in usage.values() for c in r.get('xc', [])}
    in_used_types = {x for c in ext_consts if c in usage for x in usage[c].get('lt', []) if x in defs}
    roots = referenced | in_used_types | (forced & defs)
    closure = set(roots)
    stack = list(roots)
    while stack:
        d = stack.pop()
        for x in usage[d]['ld']:
            if x in defs and x not in closure:
                closure.add(x)
                stack.append(x)

    def decl_line(n):
        """Legacy line (1-based) of the `def` keyword declaring n, or of its parent declaration."""
        r = usage.get(n)
        cur = n
        while r is not None:
            if r.get('line'):
                lo, sel = r['line']
                L = lines[r['m']]
                m = DECL.search(L[sel - 1]) if sel - 1 < len(L) else None
                if m and (m.group(2).strip('«»') == cur.split('.')[-1].strip('«»') or
                          m.group(2).endswith('.' + cur.split('.')[-1])):
                    return r['m'], sel, m.group(1)
            parent = cur.rsplit('.', 1)[0] if '.' in cur else None
            if parent is None or parent not in usage or usage[parent]['m'] != r['m']:
                return None
            cur, r = parent, usage[parent]
        return None

    blanket = set(Path(a.blanket).read_text(encoding='utf-8').split()) if a.blanket else set()
    # Files with `deriving` clauses keep the exposed section: generated helpers such as the
    # `decEq` of a derived `DecidableEq` cannot carry their own attribute, and importers
    # evaluate them with `decide`.
    for m in modules:
        if re.search(r'(^|\s)deriving\s+\w', text[m], re.M):
            blanket.add(m)
    rows = {m: {'imports': {i: 'public' for i in imports[m]}, 'extra_imports': [],
                'section': 'plain' if a.exposure == 'referenced' and m not in blanket else 'expose',
                'attrs': {}, 'names': {}} for m in modules}
    unplaced = []
    if a.exposure == 'referenced':
        for n in sorted(closure):
            if fp[n]['priv'] or fp[n]['internal'] and not decl_line(n):
                continue
            loc = decl_line(n)
            if loc is None:
                unplaced.append(n)
                continue
            m, line, kw = loc
            if kw != 'def' or rows[m]['section'] == 'expose':
                continue  # abbrev / instance / opaque: Lean's default; blanket files: redundant
            rows[m]['attrs'].setdefault(str(line), ['expose'])
            rows[m]['names'].setdefault(str(line), n)
    for m, extra in manual.get('modules', {}).items():
        row = rows[m]
        row['extra_imports'] += extra.get('extra_imports', [])
        if 'section' in extra:
            row['section'] = extra['section']
        for line, attr in extra.get('attrs', {}).items():
            row['attrs'][line] = attr
            row['names'][line] = extra.get('names', {}).get(line, '')

    # --- imports --------------------------------------------------------------------------
    if a.imports == 'tight':
        exposed_consts = set()
        for m, row in rows.items():
            for line, attr in row['attrs'].items():
                if 'expose' in attr:
                    exposed_consts.add(row['names'][line])
        enum_root = HERE.parent.parent / 'rfg_enum/formal'
        # Module graph: local LNF modules (kinds decided here), rfg_enum modules (fixed module
        # headers), other packages (Std; fixed, re-exporting nothing we rely on).
        ext_public, ext_all = {}, {}
        for p in enum_root.rglob('*.lean'):
            if '.lake' in p.parts:
                continue
            name = '.'.join(p.relative_to(enum_root).with_suffix('').parts)
            body = p.read_text(encoding='utf-8')
            ext_public[name] = re.findall(r'^public\s+(?:meta\s+)?import\s+(?:all\s+)?(\S+)', body, re.M)
            ext_all[name] = re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', body, re.M)
        nodes = sorted(set(modules) | set(ext_public) |
                       {i for m in modules for i in imports[m]} | {i for v in ext_public.values() for i in v})
        idx = {n: k for k, n in enumerate(nodes)}

        def core(x):
            return x == 'Init' or x.startswith('Init.')  # the prelude makes all of Init visible

        def bits(names):
            v = 0
            for x in names:
                if x in idx and not core(x):
                    v |= 1 << idx[x]
            return v

        # Legacy import closure (all imports, transitively).  A constant attributed to a module
        # outside a file's legacy closure is a reserved name (e.g. an equation lemma) that the
        # merged usage environment credits to another realizing module; the file realized its
        # own copy, so such a use imposes no import requirement.
        legacy_closure = {}

        def lclosure(x):
            if x in legacy_closure:
                return legacy_closure[x]
            res = {x}
            for i in (imports[x] if x in local else ext_all.get(x, [])):
                res |= lclosure(i)
            legacy_closure[x] = res
            return res

        iface = collections.defaultdict(set)
        uses = collections.defaultdict(set)
        for n, r in usage.items():
            m = r['m']
            within = lclosure(m)
            uses[m] |= (set(r['tm']) | set(r['vm'])) & within
            if not fp[n]['priv']:
                iface[m] |= set(r['tm']) & within
                if n in exposed_consts or fp[n]['red'] == 'reducible' or fp[n]['inst']:
                    iface[m] |= set(r['vm']) & within
        # The executed audit parts must see every selector; the library root and the alias
        # module re-export the whole library (that is what `import LNF` means downstream).
        for part in sorted((HERE / 'LNF').glob('AuditPart*.lean')):
            sel = re.findall(r'^#print axioms (\S+)$', part.read_text(encoding='utf-8'), re.M)
            uses['.'.join(part.relative_to(HERE).with_suffix('').parts)] |= {usage[s]['m'] for s in sel if s in usage}
        keep = set()
        if a.keep_public:
            for line in Path(a.keep_public).read_text(encoding='utf-8').splitlines():
                if line.strip() and not line.startswith('#'):
                    x, y = line.split()[:2]
                    keep.add((x, y))
        fixed_public = {'LNF', 'LNF.AuditAliases'}
        kinds = {m: {i: 'public' for i in imports[m]} for m in modules}
        topo = []
        seen = set()

        def visit(x):
            if x in seen:
                return
            seen.add(x)
            for i in (imports[x] if x in kinds else ext_public.get(x, [])):
                visit(i)
            topo.append(x)

        for x in nodes:
            visit(x)
        U = {m: bits(uses[m] - {m}) for m in modules}
        I = {m: bits(iface[m] - {m}) for m in modules}

        def closures():
            pc = {}
            for x in topo:
                v = 1 << idx[x] if not core(x) else 0
                deps = ([i for i, k in kinds[x].items() if k == 'public'] if x in kinds
                        else ext_public.get(x, []))
                for i in deps:
                    v |= pc.get(i, 0)
                pc[x] = v
            return pc

        def violations(pc):
            bad = []
            for m in modules:
                vis = 1 << idx[m]
                for i in imports[m]:
                    vis |= pc.get(i, 0)
                if U[m] & ~vis:
                    bad.append(('uses', m))
                if I[m] & ~pc[m]:
                    bad.append(('interface', m))
            return bad

        base = violations(closures())
        if base:
            raise RuntimeError('all-public import graph already violates requirements: ' + repr(base[:5]))
        depth = {}
        for x in topo:
            depth[x] = 1 + max((depth.get(i, 0) for i in (imports[x] if x in kinds else [])), default=0)
        candidates = sorted(((m, i) for m in modules for i in imports[m]
                             if m not in fixed_public and (m, i) not in keep and i in idx and not core(i)),
                            key=lambda e: (-depth[e[0]], e))
        demoted = 0
        for m, i in candidates:
            kinds[m][i] = 'private'
            if violations(closures()):
                kinds[m][i] = 'public'
            else:
                demoted += 1
        for m in modules:
            rows[m]['imports'] = kinds[m]
        print(f'import tightening: {demoted} of {len(candidates)} candidate imports demoted to private')

    if a.imports == 'rule1':
        # Rule 1 of MODULE_MIGRATION_PLAN.md: a file re-exports (`public import`) exactly what its
        # public statements and exposed bodies mention; everything else it needs is a plain
        # import.  Legacy import lines are never removed (they may carry notation, simp sets or
        # instances that leave no term); a file that relied on transitive visibility gets an
        # explicit import, recorded in `added_imports`.  Bottom-up, so every import's public
        # closure is final when a file is decided.
        exposed_consts = set()
        for m, row in rows.items():
            for line, attr in row['attrs'].items():
                if 'expose' in attr:
                    exposed_consts.add(row['names'][line])
        enum_root = HERE.parent.parent / 'rfg_enum/formal'
        ext_public, ext_all = {}, {}
        for p in enum_root.rglob('*.lean'):
            if '.lake' in p.parts:
                continue
            name = '.'.join(p.relative_to(enum_root).with_suffix('').parts)
            body = p.read_text(encoding='utf-8')
            ext_public[name] = re.findall(r'^public\s+(?:meta\s+)?import\s+(?:all\s+)?(\S+)', body, re.M)
            ext_all[name] = re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', body, re.M)

        def core(x):
            return x == 'Init' or x.startswith('Init.')

        legacy_closure = {}

        def lclosure(x):
            if x not in legacy_closure:
                res = {x}
                for i in (imports[x] if x in local else ext_all.get(x, [])):
                    res |= lclosure(i)
                legacy_closure[x] = res
            return legacy_closure[x]

        iface = collections.defaultdict(set)
        uses = collections.defaultdict(set)
        for n, r in usage.items():
            m = r['m']
            within = lclosure(m) - {m}
            uses[m] |= (set(r['tm']) | set(r['vm'])) & within
            if not fp[n]['priv']:
                iface[m] |= set(r['tm']) & within
                if n in exposed_consts or fp[n]['red'] == 'reducible' or fp[n]['inst'] \
                        or rows[m]['section'] == 'expose' and r['k'] == 'def':
                    iface[m] |= set(r['vm']) & within
        for part in sorted((HERE / 'LNF').glob('AuditPart*.lean')):
            sel = re.findall(r'^#print axioms (\S+)$', part.read_text(encoding='utf-8'), re.M)
            pm = '.'.join(part.relative_to(HERE).with_suffix('').parts)
            uses[pm] |= {usage[s]['m'] for s in sel if s in usage}
        keep = set()
        if a.keep_public:
            for line in Path(a.keep_public).read_text(encoding='utf-8').splitlines():
                if line.strip() and not line.startswith('#'):
                    x, y = line.split()[:2]
                    keep.add((x, y))
        reexport_all = {'LNF', 'LNF.AuditAliases'}
        pclos = {}

        def ext_pclos(x):
            if x not in pclos:
                res = {x}
                for i in ext_public.get(x, []):
                    res |= ext_pclos(i)
                pclos[x] = res
            return pclos[x]

        order = []
        seen = set()

        def visit(x):
            if x in seen:
                return
            seen.add(x)
            for i in imports[x]:
                if i in local:
                    visit(i)
            order.append(x)

        for m in modules:
            visit(m)
        kinds, added = {}, {}
        for m in order:
            direct = [i for i in imports[m] if not core(i)]
            k = {i: 'private' for i in direct}
            if m in reexport_all:
                k = {i: 'public' for i in direct}
            for (x, y) in keep:
                if x == m and y in k:
                    k[y] = 'public'
            extra = {}

            def clos(i):
                return pclos[i] if i in local else ext_pclos(i)

            def pub_cover():
                res = {m}
                for i, kind in list(k.items()) + list(extra.items()):
                    if kind == 'public':
                        res |= clos(i)
                return res

            need_pub = {y for y in iface[m] if not core(y)}
            missing = need_pub - pub_cover()
            while missing:
                best = max(((len(clos(i) & missing), i) for i in direct if k[i] != 'public'), default=(0, None))
                if best[0] > 0:
                    k[best[1]] = 'public'
                else:
                    y = sorted(missing)[0]
                    extra[y] = 'public'
                missing = need_pub - pub_cover()
            vis = {m}
            for i in list(k) + list(extra):
                vis |= clos(i)
            for y in sorted({y for y in uses[m] if not core(y)} - vis):
                if y not in extra:
                    extra[y] = 'private'
                vis |= clos(y)
            pclos[m] = pub_cover()
            kinds[m] = {i: k.get(i, 'public') for i in imports[m]}
            added[m] = extra
        for m in modules:
            rows[m]['imports'] = kinds[m]
            if added[m]:
                rows[m]['added_imports'] = added[m]
                rows[m]['extra_imports'] = rows[m]['extra_imports'] + [
                    ('public import ' if kd == 'public' else 'import ') + y for y, kd in sorted(added[m].items())]
        n_pub = sum(v == 'public' for r in kinds.values() for v in r.values())
        n_all = sum(len(r) for r in kinds.values())
        n_add = sum(len(v) for v in added.values())
        print(f'rule-1 imports: {n_all - n_pub} of {n_all} legacy imports plain, {n_add} explicit imports added')

    out = {'schema': 'lnf_module_plan_v1', 'baseline_rev': BASELINE_REV,
           'exposure': a.exposure, 'imports': a.imports,
           'referenced_defs': len(referenced), 'exposure_closure': len(closure),
           'blanket_exposed_modules': sorted(m for m in rows if rows[m]['section'] == 'expose'),
           'unplaced_exposures': unplaced, 'modules': rows}
    Path(a.out).write_text(json.dumps(out, indent=1, sort_keys=True) + '\n', encoding='utf-8')
    n_exp = sum(1 for r in rows.values() for v in r['attrs'].values() if 'expose' in v)
    n_priv = sum(1 for r in rows.values() for v in r['imports'].values() if v != 'public')
    print(json.dumps({'modules': len(rows), 'expose_attributes': n_exp, 'unplaced': len(unplaced),
                      'non_public_imports': n_priv}))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('plan')
    p.add_argument('--usage', required=True)
    p.add_argument('--fingerprint', required=True)
    p.add_argument('--out', required=True)
    p.add_argument('--exposure', choices=('all', 'referenced'), default='referenced')
    p.add_argument('--force-expose')
    p.add_argument('--own-types', help='modules whose public types need their own bodies')
    p.add_argument('--used-by', help='modules that need the bodies of the definitions they mention')
    p.add_argument('--blanket', help='modules that keep the blanket @[expose] public section')
    p.add_argument('--imports', choices=('public', 'tight', 'rule1'), default='public')
    p.add_argument('--keep-public')
    p.add_argument('--manual')
    a = ap.parse_args()
    return plan(a)


if __name__ == '__main__':
    sys.exit(main())
