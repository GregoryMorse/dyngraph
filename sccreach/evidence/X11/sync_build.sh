#!/bin/bash
# usage: sync_build.sh TAG TARGETS...   (ships formal/ to .78, builds there with a 6 GB cgroup, fetches the log)
TAG=$1; shift
T=${@:-SccReach Audit}
SRV=157.181.172.78
D=codex-sccreach-20261013/dev
cd "$(dirname "$0")/../.." || exit 1
tar --exclude=.lake --exclude='*.olean' -czf /tmp/formal_dev.tgz -C formal .
ssh $SRV "mkdir -p $D && cd $D && mkdir -p formal"
scp -q /tmp/formal_dev.tgz $SRV:$D/formal_dev.tgz
ssh $SRV "export PATH=\$HOME/dyngraph_enum_formal_20261006/toolchain/bin:\$PATH; cd $D/formal && tar -xzf ../formal_dev.tgz && systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- lake build $T > ../build_$TAG.log 2>&1; echo exit \$?"
scp -q $SRV:$D/build_$TAG.log evidence/X11/build_$TAG.log
grep -n -A12 "^error" evidence/X11/build_$TAG.log | head -${LINES_MAX:-80}
tail -2 evidence/X11/build_$TAG.log
