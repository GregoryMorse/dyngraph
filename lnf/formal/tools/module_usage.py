"""Cross-module constant usage of the LNF closure (module migration tightening input).

Usage (from lnf/formal; launch Lean only under the guarded runners):

    python tools/module_usage.py --out FILE.json.gz --lean LEAN --lean-path DIR ... [--work DIR]

Read-only.  Imports the same module set as ``signature_fingerprint.py`` and, for every
constant defined in an ``LNF`` module, records the constants its type and its value
(definition body or proof) mention, reduced to:

* ``tm`` / ``vm``: the other modules owning constants mentioned in the type / value;
* ``xd``: cross-module definitions mentioned anywhere (name list);
* ``ld``: same-module definitions mentioned in a definition body (exposure closure);
* ``lt``: same-module definitions mentioned in the type (public statements elaborate
  in the exported view, where only exposed bodies unfold);
* ``xc``: every constant of another LNF module mentioned anywhere (an importer may have
  to unfold the definitions in the statement of a lemma it applies).
* ``pt`` / ``pv``: private constants mentioned in the type / same-module private
  constants mentioned in the value (a public body naming them cannot be exposed).

The tightening plan (``tools/module_tighten.py``) derives from this which imports
must stay ``public`` (modules mentioned by public signatures or exposed bodies, or
needed by an importer that no longer sees them otherwise) and which definition
bodies importers reference.  Elaboration-only dependencies (notation, macros,
simp sets, instances that leave no term) are invisible here and are caught by the
importer builds.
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
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

from lnf_formal_layout import formal_root

HERE = formal_root()
sys.path.insert(0, str(HERE / 'tools'))

DRIVER = r'''
open Lean Meta Elab Command

namespace LNFUsage

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def value? : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def run (out : System.FilePath) : CommandElabM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | some i => mods[i.toNat]?.getD .anonymous
    | none => .anonymous
  let h ← IO.FS.Handle.mk out .write
  let mut count : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    let m := modOf n
    unless m == `LNF || (`LNF).isPrefixOf m do continue
    let tcs := ci.type.getUsedConstants
    let vcs := (value? ci).map (·.getUsedConstants) |>.getD #[]
    let mut tm : Std.HashSet Name := {}
    let mut vm : Std.HashSet Name := {}
    let mut xd : Std.HashSet Name := {}
    let mut xc : Std.HashSet Name := {}
    let mut ld : Std.HashSet Name := {}
    let mut pt : Std.HashSet Name := {}
    let mut lt : Std.HashSet Name := {}
    let mut pv : Std.HashSet Name := {}
    for c in tcs ++ vcs do
      let cm := modOf c
      if cm != m && (cm == `LNF || (`LNF).isPrefixOf cm) then xc := xc.insert c
    for c in tcs do
      let cm := modOf c
      if isPrivateName c && c != n then pt := pt.insert c
      if cm == m && c != n then
        if let some (.defnInfo _) := env.find? c then lt := lt.insert c
      if cm != m then
        tm := tm.insert cm
        if let some (.defnInfo _) := env.find? c then xd := xd.insert c
    for c in vcs do
      let cm := modOf c
      if isPrivateName c && cm == m then pv := pv.insert c
      if cm != m then
        vm := vm.insert cm
        if let some (.defnInfo _) := env.find? c then xd := xd.insert c
      else if ci.isDefinition then
        if let some (.defnInfo _) := env.find? c then ld := ld.insert c
    let names (s : Std.HashSet Name) : Json := toJson (s.toList.map Name.toString)
    let line : Json ← match (← liftCoreM (findDeclarationRanges? n)) with
      | some r => pure (toJson [r.range.pos.line, r.selectionRange.pos.line])
      | none => pure Json.null
    h.putStrLn (Json.mkObj [("n", n.toString), ("m", m.toString), ("k", kind ci),
      ("priv", isPrivateName n), ("tm", names tm), ("vm", names vm), ("xd", names xd),
      ("ld", names ld), ("pt", names pt), ("pv", names pv), ("lt", names lt), ("xc", names xc), ("line", line)]).compress
    count := count + 1
  h.flush
  logInfo m!"usage of {count} constants"

end LNFUsage

run_cmd do
  let some out ← IO.getEnv "LNF_USAGE_OUT" | throwError "LNF_USAGE_OUT unset"
  LNFUsage.run out
'''


def main() -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, 'reconfigure'):
            stream.reconfigure(encoding='utf-8')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', required=True)
    ap.add_argument('--lean', default='lean')
    ap.add_argument('--lean-path', action='append', default=[])
    ap.add_argument('--work', default=str(HERE / '.lake/usage'))
    a = ap.parse_args()
    sys.path.insert(0, str(HERE))
    from signature_fingerprint import closure_modules  # noqa: E402
    work = Path(a.work).resolve()
    work.mkdir(parents=True, exist_ok=True)
    modules, source_hashes = closure_modules()
    driver = work / 'LNFUsage.lean'
    driver.write_bytes(('import Lean\n' + ''.join(f'import {m}\n' for m in modules) + DRIVER).encode('utf-8'))
    raw = work / 'usage.jsonl'
    if raw.exists():
        raw.unlink()
    env = dict(os.environ, LNF_USAGE_OUT=str(raw))
    if a.lean_path:
        env['LEAN_PATH'] = os.pathsep.join(a.lean_path)
    r = subprocess.run([a.lean, '-j1', str(driver)], env=env, capture_output=True, text=True, encoding='utf-8')
    print(r.stdout[-3000:], r.stderr[-3000:], flush=True)
    if r.returncode or not raw.is_file():
        return 1
    entries = {}
    for line in raw.read_text(encoding='utf-8').splitlines():
        row = json.loads(line)
        entries[row.pop('n')] = row
    out = {'schema': 'lnf_module_usage_v1', 'created_utc': datetime.now(timezone.utc).isoformat(),
           'source_digest': hashlib.sha256(json.dumps(source_hashes, sort_keys=True).encode()).hexdigest(),
           'source_sha256': source_hashes, 'constants': len(entries), 'entries': entries}
    with gzip.open(a.out, 'wt', encoding='utf-8') as f:
        json.dump(out, f)
    print('constants', len(entries))
    return 0


if __name__ == '__main__':
    sys.exit(main())
