#!/bin/bash
# Independent axiom traversal of the legacy (U3) and migrated (trial2) builds, sequentially.
set -uo pipefail
W=/home/morse/lnf-mig-20261114
U3=/home/morse/lnf-u3-20261114-56f84426d6
BIN=/home/morse/codex-lnf-formal-20261006-source-repair-trace/toolchain/lean-4.35.0-rc3-linux/bin
G=/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)
echo "memory.max=$(cat $G/memory.max) swap.max=$(cat $G/memory.swap.max) pids.max=$(cat $G/pids.max)"
test "$(cat $G/memory.swap.max)" = 0 || exit 3
test "$(cat $G/memory.max)" != max || exit 3
cd $W/trace
sha256sum AxiomTrace.lean
for T in legacy migrated; do
  if [ $T = legacy ]; then L=$U3/repo/lnf/formal/.lake/build/lib/lean; else L=$W/trial2/lnf/formal/.lake/build/lib/lean; fi
  echo "== $T ($L)"
  LEAN_PATH=$U3/repo/rfg_enum/formal/.lake/build/lib/lean:$L timeout 3h $BIN/lean -M 4096 AxiomTrace.lean > out_$T.txt 2> err_$T.txt
  echo "rc=$? memory.peak=$(cat $G/memory.peak 2>/dev/null)"
done
echo "events=$(tr '\n' ' ' < $G/memory.events)"
