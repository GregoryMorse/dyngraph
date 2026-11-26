#!/bin/bash
# X18: clean-clone build, Audit and lake comparator (bundled kernels) of the exported repository, isolated folder on .78.
set -u
export PATH=$HOME/dyngraph_enum_formal_20261006/toolchain/bin:$PATH
W=$HOME/codex-sccreach-20261013/x19
cd $W || exit 1
rm -rf repo && mkdir repo && tar -xzf export.tgz -C repo --strip-components=1
(cd repo && sha256sum -c MANIFEST.sha256 > ../x19_manifest_check.log 2>&1; echo "manifest exit $?")
cd repo || exit 1
prefix=$(lean --print-prefix)
python3 - comparator.json /tmp/x19_cmp.json "$prefix" <<'PY'
import json, pathlib, sys
src, dst, prefix = sys.argv[1:]
c = json.loads(pathlib.Path(src).read_text())
c.pop("enable_nanoda", None)
c["external_kernels"] = {"nanoda": [prefix + "/bin/nanoda_bin"], "con-ron": [prefix + "/bin/con-ron"]}
pathlib.Path(dst).write_text(json.dumps(c, indent=2) + "\n")
PY
echo "== toolchain"; cat lean-toolchain; lean --version
echo "== build"; date
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- lake build SccReach Challenge Solution Audit > ../x19_build.log 2>&1
echo "build exit $?"; date
echo "== comparator"
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- lake comparator --config /tmp/x19_cmp.json > ../x19_comparator.log 2>&1
echo "comparator exit $?"; date
echo "== defmatch"
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- lake env lean --run tools/DefMatch.lean > ../x19_defmatch.log 2>&1
echo "defmatch exit $?"; cat ../x19_defmatch.log
