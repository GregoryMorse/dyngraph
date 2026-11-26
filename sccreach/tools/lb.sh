#!/bin/bash
# usage: tools/lb.sh ROUND [targets...]   (default target: SccReach Audit); log in evidence/ROUND/build.log
R=$1; shift
T=${@:-SccReach Audit}
cd "$(dirname "$0")/../formal" || exit 1
mkdir -p ../evidence/$R
python ../../lnf/formal/tools/memory_exec.py --stats ../evidence/$R/build_memory.json -- lake build $T > ../evidence/$R/build.log 2>&1
grep -v "^trace\|^memory\|^⚠\|^✔\|^ℹ\|^Note\|^Hint\|^\s*\[apply\]\|linter" ../evidence/$R/build.log | grep -v "^$" | head -${LINES_MAX:-60}
grep -c "error" ../evidence/$R/build.log | sed 's/^/error lines: /'
