"""Keep search defaults within the existing 64-task budget on a 128-core host."""
import json
from pathlib import Path
import shlex
import shutil
import subprocess

job = Path("/home/morse/codex-lnf-formal-20261006-source-repair-trace")
target = job / "toolchain/lean-4.35.0-rc3-linux/bin/rg"
assert not target.exists(), "Refusing to replace an existing tool"
original = shutil.which("rg")
assert original and Path(original).resolve() != target
target.write_text('#!/bin/sh\nexec ' + shlex.quote(original) + ' --threads=2 "$@"\n')
target.chmod(0o755)
result = subprocess.run([str(target), "--version"], capture_output=True, text=True, check=True)
print(json.dumps({"search_wrapper": str(target), "original_rg": original, "default_search_threads": 2,
                  "rg_version": result.stdout.splitlines()[0], "lean_binary_unchanged": True}))
