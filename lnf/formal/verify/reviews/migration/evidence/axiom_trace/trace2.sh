set -u
W=/home/morse/lnf-mig-20261114; U3=/home/morse/lnf-u3-20261114-56f84426d6
BIN=/home/morse/codex-lnf-formal-20261006-source-repair-trace/toolchain/lean-4.35.0-rc3-linux/bin
G=/sys/fs/cgroup$(sed -n "s/^0:://p" /proc/self/cgroup); test "$(cat $G/memory.swap.max)" = 0 || exit 3
for T in legacy migrated; do
  if [ $T = legacy ]; then L=$U3/repo/lnf/formal/.lake/build/lib/lean; else L=$W/trial2/lnf/formal/.lake/build/lib/lean; fi
  echo "== $T"; LEAN_PATH=$U3/repo/rfg_enum/formal/.lake/build/lib/lean:$L timeout 1h $BIN/lean -M 4096 AxiomTrace2.lean 2>&1; echo "rc=$?"
done
