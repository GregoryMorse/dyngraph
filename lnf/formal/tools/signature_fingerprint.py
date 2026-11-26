"""Statement/signature fingerprints of every LNF declaration (module migration step M0).

Usage (from lnf/formal):

    python tools/signature_fingerprint.py --out FILE.json.gz [--lean LEAN] [--lean-path DIR ...]
                                          [--work DIR] [--module M ...]

Read-only with respect to the Lean sources and their build outputs.  It writes
one throwaway legacy Lean driver into ``--work`` (default ``.lake/fingerprint``,
outside the checked source closure), imports every LNF module of the unchanged
``check.dependency_sources()`` closure except the executed audit scripts (or only
the ``--module`` list, for a smoke test), and records for every constant whose
defining module is ``LNF`` or ``LNF.*``:

* name, defining module, kind, universe parameters, protected/instance flags and
  reducibility status;
* ``t``: a structural 64-bit key of the type that includes binder names, binder
  kinds (explicit / implicit / strict / instance), universe levels, constants and
  literals, after replacing every proof subterm by ``proofOf P`` for its proposition
  ``P`` (with local definitions substituted, normalized the same way, and binder
  names inside ``P`` erased, since a proposition is compared up to alpha-equivalence);
  binder names of the statement itself are kept; metadata nodes are ignored.  Proofs are
  irrelevant to a statement: the module system abstracts a proof written inside a
  public statement into an auxiliary ``_proof_i`` lemma (whose type has the enclosing
  ``have`` values substituted) where the legacy build kept it inline, and this normalization compares the propositions instead;
* ``traw``: the same key without proof normalization (informational);
* ``tpub``: the normalized key after replacing every module-private constant
  ``_private.M.0.x`` by its user name ``x`` (absent from the first baselines).  A
  definition whose body is not exposed has private compiler auxiliaries (e.g. its
  ``match_1``), so its on-demand equation lemma ``f.eq_def`` (realized by a proof in
  the defining module) is private and mentions them;  ``compare`` accepts it only if
  this key equals the baseline statement and each such auxiliary (listed in ``pc``,
  the private constants of the normalized type) is itself the private form of a
  baseline constant of the same kind, universes, shape and statement;
* inductive/constructor shape (parameters, indices, constructors, fields);
* ``v``: Lean's cached structural hash of the value (definitions and theorems),
  recorded for information only: the migration may legitimately change how
  values are exported, never a statement.

The JSON summary also lists every executed audit selector and every alias and
fails if one of them is not a recorded constant.  ``compare`` mode checks a new
fingerprint against a baseline: every public, non-internal baseline declaration
must be present with the identical signature record.

    python tools/signature_fingerprint.py compare BASE.json.gz NEW.json.gz [--report FILE.json]

Launch Lean only through the guarded runners (``tools/memory_exec.py`` locally,
the cgroup launcher on an authorized server).
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))

import argparse
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

from lnf_formal_layout import formal_root

HERE = formal_root()
SCHEMA = 'lnf_signature_fingerprint_v2'

DRIVER = r'''
open Lean Meta Elab Command

namespace LNFFingerprint

def mix (a b : UInt64) : UInt64 := mixHash a b

def biKey : BinderInfo → UInt64
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

partial def lvlKey : Level → UInt64
  | .zero => 101
  | .succ l => mix 102 (lvlKey l)
  | .max a b => mix 103 (mix (lvlKey a) (lvlKey b))
  | .imax a b => mix 104 (mix (lvlKey a) (lvlKey b))
  | .param n => mix 105 (hash n.toString)
  | .mvar _ => 106

partial def exprKey (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let h ← match e with
    | .bvar i => pure (mix 1 (hash i))
    | .fvar _ => pure 2
    | .mvar _ => pure 3
    | .sort u => pure (mix 4 (lvlKey u))
    | .const n us => pure (mix 5 (us.foldl (fun a l => mix a (lvlKey l)) (hash n.toString)))
    | .app f a => return mix 6 (mix (← exprKey f) (← exprKey a))
    | .lam n t b bi => return mix 7 (mix (mix (hash n.toString) (biKey bi)) (mix (← exprKey t) (← exprKey b)))
    | .forallE n t b bi => return mix 8 (mix (mix (hash n.toString) (biKey bi)) (mix (← exprKey t) (← exprKey b)))
    | .letE n t v b nd => return mix 9 (mix (mix (hash n.toString) (if nd then 1 else 0))
                                  (mix (← exprKey t) (mix (← exprKey v) (← exprKey b))))
    | .lit (.natVal k) => pure (mix 10 (hash k))
    | .lit (.strVal s) => pure (mix 11 (hash s))
    | .mdata _ b => exprKey b
    | .proj s i b => return mix 12 (mix (hash s.toString) (mix (hash i) (← exprKey b)))
  modify (·.insert e h)
  return h

/-- Marker for a normalized proof subterm. -/
def proofOf (P : Prop) : Prop := P

/-- Substitute the value of every local definition, including non-dependent `have`s. -/
partial def zetaAll (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if !e.hasFVar then return e
  Meta.transform e (pre := fun x => do
    if let .fvar id := x then
      if let some d ← id.findDecl? then
        if let some v := d.value? (allowNondep := true) then
          return .visit v
    return .continue)

/-- Binder names inside a proof's proposition are irrelevant (alpha-equivalence). -/
partial def eraseBinderNames : Expr → Expr
  | .forallE _ t b bi => .forallE `_ (eraseBinderNames t) (eraseBinderNames b) bi
  | .lam _ t b bi => .lam `_ (eraseBinderNames t) (eraseBinderNames b) bi
  | .letE _ t v b nd => .letE `_ (eraseBinderNames t) (eraseBinderNames v) (eraseBinderNames b) nd
  | .app f a => .app (eraseBinderNames f) (eraseBinderNames a)
  | .mdata _ b => eraseBinderNames b
  | .proj s i b => .proj s i (eraseBinderNames b)
  | e => e

partial def normProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun x => do
    if let .mdata _ y := x then return .visit y  -- metadata is ignored by the key anyway
    if x.isSort || x.isConst && !(← Meta.isProof x) then return .continue
    let isPf ← try Meta.isProof x catch _ => pure false
    if isPf then
      let ty ← Meta.inferType x
      return .done (mkApp (mkConst ``proofOf) (eraseBinderNames (← normProofs (← zetaAll ty))))
    return .continue)

/-- Every module-private constant `_private.M.0.x` replaced by its user name `x`. -/
def unpriv (e : Expr) : Expr :=
  e.replace fun
    | .const n us => if isPrivateName n then some (.const ((privateToUserName? n).getD n) us) else none
    | _ => none

/-- Diagnostic serialization with exactly the information of `exprKey` (no sharing). -/
partial def exprStr : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar _ => "FVAR" | .mvar _ => "MVAR"
  | .sort u => s!"(S {lvlKey u})"
  | .const n us => s!"(C {n} {us.map lvlKey})"
  | .app f a => s!"(A {exprStr f} {exprStr a})"
  | .lam n t b bi => s!"(L {n} {biKey bi} {exprStr t} {exprStr b})"
  | .forallE n t b bi => s!"(P {n} {biKey bi} {exprStr t} {exprStr b})"
  | .letE n t v b nd => s!"(Z {n} {nd} {exprStr t} {exprStr v} {exprStr b})"
  | .lit (.natVal k) => s!"(N {k})" | .lit (.strVal x) => s!"(T {x})"
  | .mdata _ b => exprStr b
  | .proj s i b => s!"(J {s} {i} {exprStr b})"

def hex (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "".pushn '0' (16 - s.length) ++ s

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def redKey : ReducibilityStatus → String
  | .reducible => "reducible" | .semireducible => "semireducible" | .irreducible => "irreducible"
  | .implicitReducible => "implicitReducible" | .instanceReducible => "instanceReducible"

def shape : ConstantInfo → Json
  | .inductInfo v => Json.mkObj [("np", v.numParams), ("ni", v.numIndices),
      ("ctors", toJson (v.ctors.map Name.toString)), ("rec", v.isRec), ("nested", v.numNested)]
  | .ctorInfo v => Json.mkObj [("ind", v.induct.toString), ("idx", v.cidx), ("np", v.numParams),
      ("nf", v.numFields)]
  | _ => Json.null

def valueHash : ConstantInfo → Option UInt64
  | .defnInfo v => some v.value.hash
  | .thmInfo v => some v.value.hash
  | .opaqueInfo v => some v.value.hash
  | _ => none

def run (out : System.FilePath) : CommandElabM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let h ← IO.FS.Handle.mk out .write
  let mut count := 0
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := mods[idx.toNat]? | continue
    unless mod == `LNF || (`LNF).isPrefixOf mod do continue
    let (traw, _) := (exprKey ci.type).run {}
    let (norm, nf) ← liftTermElabM (do
      try pure ((← normProofs ci.type), false) catch _ => pure (ci.type, true))
    let (t, _) := (exprKey norm).run {}
    let (tpub, _) := (exprKey (unpriv norm)).run {}
    let mut fields : List (String × Json) :=
      [("n", n.toString), ("m", mod.toString), ("k", kind ci),
       ("u", toJson (ci.levelParams.map Name.toString)), ("t", Json.str (hex t)),
       ("traw", Json.str (hex traw)), ("tpub", Json.str (hex tpub)), ("nf", nf),
       ("prot", isProtected env n), ("inst", isInstanceCore env n),
       ("red", redKey (getReducibilityStatusCore env n)),
       ("priv", isPrivateName n), ("internal", n.isInternalDetail)]
    let pc := norm.getUsedConstants.filter isPrivateName
    unless pc.isEmpty do fields := fields ++ [("pc", toJson (pc.map Name.toString))]
    if let some v := valueHash ci then fields := fields ++ [("v", Json.str (hex v))]
    let s := shape ci
    unless s.isNull do fields := fields ++ [("shape", s)]
    h.putStrLn (Json.mkObj fields).compress
    count := count + 1
  h.flush
  logInfo m!"fingerprinted {count} constants"

end LNFFingerprint

run_cmd do
  if let some names ← IO.getEnv "LNF_FINGERPRINT_SHOW" then
    -- Diagnostic: print the normalized type of the named constants instead of fingerprinting.
    for s in names.splitOn "," do
      let n := s.toName
      let some ci := (← getEnv).find? n | IO.println s!"== {s} MISSING"
      let e ← liftTermElabM (LNFFingerprint.normProofs ci.type)
      let (k, _) := (LNFFingerprint.exprKey e).run {}
      IO.println s!"== {s} key {LNFFingerprint.hex k}
{LNFFingerprint.exprStr e}"
    return
  let some out ← IO.getEnv "LNF_FINGERPRINT_OUT" | throwError "LNF_FINGERPRINT_OUT unset"
  LNFFingerprint.run out
'''


def sha(path) -> str:
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def closure_modules(root: Path = HERE):
    """Every LNF library module (the LNF part of check.dependency_sources(), which excludes the
    frozen witnesses), minus the executed audit scripts.  Found by path so that the same rule
    applies to legacy and migrated trees."""
    names, hashes = [], {}
    for path in [root / 'LNF.lean'] + sorted((root / 'LNF').rglob('*.lean')):
        rel = path.relative_to(root).as_posix()
        hashes[rel] = sha(path)
        if re.fullmatch(r'LNF/AuditPart\d+\.lean|LNF/Audit\.lean', rel):
            continue
        names.append('.'.join(path.relative_to(root).with_suffix('').parts))
    return sorted(names), hashes


def selectors(root: Path = HERE):
    """Executed audit selectors and alias pairs, read from the audit part texts (any header)."""
    roots = []
    for part in sorted((root / 'LNF').glob('AuditPart*.lean')):
        roots += re.findall(r'^#print axioms (\S+)$', part.read_text(encoding='utf-8'), re.M)
    text = (root / 'LNF/AuditAliases.lean').read_text(encoding='utf-8')
    aliases = re.findall(r'^abbrev (\S+) := @_root_\.(\S+)$', text, re.M)
    return roots, aliases


def generate(args) -> int:
    sys.path.insert(0, str(HERE))
    work = Path(args.work).resolve()
    work.mkdir(parents=True, exist_ok=True)
    root = Path(args.root).resolve()
    modules, source_hashes = closure_modules(root)
    if args.module:
        modules = args.module
    driver = work / 'LNFFingerprint.lean'
    driver.write_bytes(('import Lean\n' + ''.join(f'import {m}\n' for m in modules) + DRIVER).encode('utf-8'))
    raw = work / 'fingerprint.jsonl'
    if raw.exists():
        raw.unlink()
    env = dict(os.environ, LNF_FINGERPRINT_OUT=str(raw))
    if args.show:
        env['LNF_FINGERPRINT_SHOW'] = ','.join(args.show)
    if args.lean_path:
        env['LEAN_PATH'] = os.pathsep.join(args.lean_path)
    lean = args.lean
    version = subprocess.run([lean, '--version'], capture_output=True, text=True, check=True).stdout.strip()
    result = subprocess.run([lean, '-j1', str(driver)], env=env, capture_output=True, text=True,
                            encoding='utf-8')
    if not args.show:
        print(result.stdout[-4000:], result.stderr[-4000:], flush=True)
    if args.show:
        print(result.stdout)
        return result.returncode
    if result.returncode or not raw.is_file():
        print('fingerprint driver failed', result.returncode, file=sys.stderr)
        return 1
    entries = {}
    with raw.open(encoding='utf-8') as f:
        for line in f:
            row = json.loads(line)
            name = row.pop('n')
            if name in entries:
                raise RuntimeError('duplicate constant ' + name)
            entries[name] = row
    roots, aliases = selectors(root)
    missing_roots = [] if args.module else [r for r in roots if r not in entries]
    missing_aliases = [] if args.module else [a for a, t in aliases if a not in entries or t not in entries]
    summary = {
        'schema': SCHEMA, 'created_utc': datetime.now(timezone.utc).isoformat(), 'lean_version': version,
        'modules_imported': modules, 'source_sha256': source_hashes,
        'source_digest': hashlib.sha256(json.dumps(source_hashes, sort_keys=True).encode()).hexdigest(),
        'constants': len(entries),
        'public_non_internal': sum(not r['priv'] and not r['internal'] for r in entries.values()),
        'proof_normalization_failed': sum(bool(r.get('nf')) for r in entries.values()),
        'audit_selectors': len(roots), 'aliases': len(aliases),
        'audit_selector_names': roots, 'alias_pairs': aliases,
        'missing_audit_selectors': missing_roots, 'missing_aliases': missing_aliases,
        'raw_jsonl_sha256': sha(raw), 'entries': dict(sorted(entries.items())),
    }
    with gzip.open(args.out, 'wt', encoding='utf-8') as f:
        json.dump(summary, f, indent=0, sort_keys=False)
    print(json.dumps({k: v for k, v in summary.items() if k not in ('entries', 'source_sha256', 'modules_imported')},
                     indent=1))
    return 0 if not missing_roots and not missing_aliases else 2


SIGNATURE_FIELDS = ('k', 'u', 't', 'prot', 'inst', 'red', 'shape')


def load(path):
    with gzip.open(path, 'rt', encoding='utf-8') as f:
        return json.load(f)


def compare(args) -> int:
    base, new = load(args.base), load(args.new)
    b, n = base['entries'], new['entries']
    public = [x for x, r in b.items() if not r['priv'] and not r['internal']]
    missing = sorted(x for x in public if x not in n)
    changed = sorted(x for x in public if x in n and
                     any(b[x].get(f) != n[x].get(f) for f in SIGNATURE_FIELDS))
    moved = sorted(x for x in public if x in n and b[x]['m'] != n[x]['m'])
    added = sorted(x for x, r in n.items() if x not in b and not r['priv'] and not r['internal'])
    # Allowed disappearances, each reported: (1) a public name that is now the module-private
    # form of the same declaration with the identical signature (the module system makes the
    # `where` helpers of theorem proofs private); (2) reserved equation lemmas realized on demand
    # for a definition outside LNF (e.g. `List.mergeSort.eq_def`), which belong to that definition.
    # (3) a reserved equation lemma (`eq_def`, `eq_<i>`, `eq_unfold`) of an LNF definition whose body
    # is no longer exposed: it is now module-private in the same module and its statement differs
    # only by naming the private forms of compiler auxiliaries (`pc`); it must equal the baseline
    # after mapping private names to user names, and each auxiliary it names must be the private
    # form of a baseline constant with the same kind, universes, shape and statement.
    privatized, realized, private_aux, aux_bad = [], [], [], []
    rest = [f for f in SIGNATURE_FIELDS if f != 't']
    aux_fields = ('k', 'u', 'shape')

    def unpriv(c):
        m = re.fullmatch(r'_private\.(.+?)\.0\.(.+)', c)
        return m.group(2) if m and m.group(2) in b and b[m.group(2)]['m'] == m.group(1) else None

    for x in list(missing):
        mod = b[x]['m']
        pv = '_private.' + mod + '.0.' + x
        if pv in n and all(b[x].get(f) == n[pv].get(f) for f in SIGNATURE_FIELDS):
            privatized.append(x)
        elif not x.startswith('LNF') and re.fullmatch(r'eq_def|eq_\d+|eq_unfold', x.rsplit('.', 1)[-1]):
            realized.append(x)
        elif (pv in n and re.fullmatch(r'eq_def|eq_\d+|eq_unfold', x.rsplit('.', 1)[-1])
              and x.rsplit('.', 1)[0] in b and x.rsplit('.', 1)[0] in n
              and all(b[x].get(f) == n[pv].get(f) for f in rest) and n[pv].get('tpub') == b[x]['t']):
            for c in n[pv].get('pc', []):
                u = unpriv(c)
                if u is None or c not in n or n[c].get('tpub') != b[u]['t'] \
                        or any(b[u].get(f) != n[c].get(f) for f in aux_fields):
                    aux_bad.append((x, c))
            private_aux.append(x)
    missing = [x for x in missing if x not in privatized and x not in realized and x not in private_aux]
    # Informational: baseline constants (mostly compiler auxiliaries of non-exposed bodies) that are
    # now present only in private form, and those whose record differs (reducibility attributes of
    # private matchers, abstracted proof auxiliaries of private bodies).
    became_private = sorted(x for x, r in b.items() if not r['priv'] and x not in n
                            and '_private.' + r['m'] + '.0.' + x in n)
    became_private_differs = sorted(
        x for x in became_private
        if any(b[x].get(f) != n['_private.' + b[x]['m'] + '.0.' + x].get(f) for f in rest)
        or n['_private.' + b[x]['m'] + '.0.' + x].get('tpub') != b[x]['t'])
    vanished_internal = sorted(x for x, r in b.items() if not r['priv'] and r['internal'] and x not in n
                               and '_private.' + r['m'] + '.0.' + x not in n)
    norm_fail = sorted(x for x in public if b[x].get('nf') or (x in n and n[x].get('nf')))
    value_changed = sorted(x for x in public if x in n and b[x].get('v') != n[x].get('v'))
    roots = set(base.get('missing_audit_selectors', []))
    if 'audit_selector_names' in base:
        sel = base['audit_selector_names']
    else:  # the first baseline predates the stored list; its selectors are the committed parts'
        sel = selectors()[0]
    sel_bad = sorted(x for x in sel if x not in n or any(b[x].get(f) != n[x].get(f) for f in SIGNATURE_FIELDS))
    new_sel = new.get('audit_selector_names')
    sel_order_same = new_sel is None or new_sel == sel
    report = {'base': str(args.base), 'new': str(args.new), 'public_compared': len(public),
              'missing': missing, 'now_module_private_same_signature': privatized,
              'realized_equation_lemmas_of_non_LNF_definitions': realized,
              'now_module_private_equation_lemmas_modulo_private_auxiliaries': private_aux,
              'private_auxiliaries_of_equation_lemmas_mismatched': aux_bad,
              'baseline_constants_now_private_informational': len(became_private),
              'baseline_constants_now_private_sample': became_private[:50],
              'baseline_constants_now_private_record_differs_informational': len(became_private_differs),
              'baseline_constants_now_private_record_differs_sample': became_private_differs[:50],
              'baseline_internal_constants_absent_informational': len(vanished_internal),
              'baseline_internal_constants_absent_sample': vanished_internal[:50],
              'signature_changed': changed, 'module_changed': moved,
              'proof_normalization_failed': norm_fail,
              'new_public': added, 'value_hash_changed_informational': len(value_changed),
              'value_hash_changed_sample': value_changed[:50],
              'new_missing_audit_selectors': new.get('missing_audit_selectors'),
              'audit_selectors_compared': len(sel), 'audit_selectors_changed_or_missing': sel_bad,
              'audit_selector_order_identical': sel_order_same,
              'ok': not missing and not changed and not moved and not new.get('missing_audit_selectors')
                    and not roots and not sel_bad and sel_order_same and not aux_bad}
    if args.report:
        Path(args.report).write_text(json.dumps(report, indent=1) + '\n', encoding='utf-8')
    print(json.dumps({k: (v if not isinstance(v, list) else v[:20]) for k, v in report.items()}, indent=1))
    return 0 if report['ok'] else 1


def main() -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, 'reconfigure'):
            stream.reconfigure(encoding='utf-8')
    if len(sys.argv) > 1 and sys.argv[1] == 'compare':
        ap = argparse.ArgumentParser()
        ap.add_argument('mode')
        ap.add_argument('base')
        ap.add_argument('new')
        ap.add_argument('--report')
        return compare(ap.parse_args())
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', required=True)
    ap.add_argument('--lean', default='lean')
    ap.add_argument('--lean-path', action='append', default=[])
    ap.add_argument('--work', default=str(HERE / '.lake/fingerprint'))
    ap.add_argument('--module', action='append', default=[])
    ap.add_argument('--root', default=str(HERE), help='lnf/formal tree whose sources are fingerprinted')
    ap.add_argument('--show', action='append', default=[], help='diagnostic: print normalized types')
    return generate(ap.parse_args())


if __name__ == '__main__':
    sys.exit(main())
