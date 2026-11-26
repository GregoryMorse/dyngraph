#!/bin/sh
# Resource scheduling only: one compiler, at most four workers; preserve exits.
set -eu
: "${RFG_REAL_LEAN:?Missing pinned Lean executable}"
: "${RFG_LEAN_LOCK:?Missing enum compiler lock}"
exec flock --no-fork "$RFG_LEAN_LOCK" "$RFG_REAL_LEAN" -j 4 "$@"
