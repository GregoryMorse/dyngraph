#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../.."

moments=("$@")
if (( ${#moments[@]} == 0 )); then
    moments=(3 4 5 6)
fi

for s in "${moments[@]}"; do
    /usr/bin/time -v python3 -u -B rfg_enum/probes/vhd11_moment.py --s "$s" \
        --checkpoint "vhd11_s${s}.checkpoint.json" \
        > "vhd11_s${s}.log" 2>&1
done
